# frozen_string_literal: true
require "json"
require "rbconfig"

# Not timed in the parent: a fresh process per pass keeps one pass's heap out of the next.
if ARGV.first == "--once"
  _, native_file, dir = ARGV
  file = ->(w) { File.join(dir, *w["fn"].split(".").first(2).map { _1.sub(/\A./, &:downcase) }) + ".rb" }
  # Not every workload: a BASE built before a workload was added lacks its file.
  workloads = JSON.parse(File.read(native_file, encoding: "UTF-8")).reject { _1["bench"].zero? }.select { File.exist?(file.(_1)) }
  abort "no program files in #{dir}" if workloads.empty?
  workloads.map(&file).uniq.each { require _1 }
  times = workloads.to_h do |w|
    mod = Object.const_get(w["fn"].split(".").first(2).join("::"))
    t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    mod.public_send(mod::ENTRYPOINTS.fetch(w["fn"]), w["bench"])
    [w["fn"], (Process.clock_gettime(Process::CLOCK_MONOTONIC) - t) * 1000]
  end
  puts JSON.generate(times)
  exit
end

native_file, out_dir, base_dir = ARGV.map { File.expand_path(_1) }
runs = Integer(ENV.fetch("RUNS", "3"))
abort "RUNS must be at least 1" unless runs.positive?
workloads = JSON.parse(File.read(native_file, encoding: "UTF-8")).reject { _1["bench"].zero? }

def pass(native_file, dir)
  out = IO.popen([RbConfig.ruby, __FILE__, "--once", native_file, dir], &:read)
  raise "bench pass failed for #{dir}" unless $?.success?

  JSON.parse(out)
end

def median(xs) = xs.sort.then { |s| (s[(s.size - 1) / 2] + s[s.size / 2]) / 2.0 }

# Not one side after the other: machine load drifts, and alternating spreads it over both.
dirs = [base_dir, out_dir].compact
samples = dirs.to_h { [_1, Hash.new { |h, k| h[k] = [] }] }
runs.times do
  dirs.each { |d| pass(native_file, d).each { |fn, ms| samples[d][fn] << ms } }
end
now = samples[out_dir].transform_values { median(_1) }

last_file = File.join(out_dir, "bench-last.json")
ref = base_dir ? samples[base_dir].transform_values { median(_1) } : (File.exist?(last_file) ? JSON.parse(File.read(last_file)) : {})
spread = ->(xs) { (xs.max - xs.min) / median(xs) * 100 }

puts "#{runs} runs, median#{base_dir ? ", vs #{base_dir}" : ""}"
puts format("%-28s %8s %9s %7s %9s %7s %9s", "workload", "size", "ruby ms", "spread", "lean ms", "x lean", base_dir ? "vs base" : "vs last")
workloads.each do |w|
  fn = w["fn"]
  ms = now[fn]
  lean = w["native_us"] / 1000.0
  ratio = lean.positive? ? format("%.1f", ms / lean) : "-"
  diff = ref[fn]&.positive? ? format("%+.0f%%", (ms.fdiv(ref[fn]) - 1) * 100) : "-"
  puts format("%-28s %8d %9.0f %6.0f%% %9.1f %7s %9s", fn.delete_prefix("Programs."), w["bench"], ms, spread.(samples[out_dir][fn]), lean, ratio, diff)
end
total = now.values.sum
common = now.keys & ref.keys
ref_total = ref.values_at(*common).sum
diff = ref_total.positive? ? format("%+.0f%%", (now.values_at(*common).sum / ref_total - 1) * 100) : "-"
puts format("%-28s %8s %9.0f %7s %9s %7s %9s", "total", "", total, "", "", "", diff)
File.write(last_file, JSON.generate(now)) unless base_dir
