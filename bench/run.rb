# frozen_string_literal: true
require "json"

native_file, out_dir = ARGV.map { File.expand_path(_1) }
workloads = JSON.parse(File.read(native_file)).reject { _1["bench"].zero? }
last_file = File.join(out_dir, "bench-last.json")
last = File.exist?(last_file) ? JSON.parse(File.read(last_file)) : {}

workloads.map { _1["fn"].split(".").first(2) }.uniq.each do |parts|
  require File.join(out_dir, *parts.map { _1.sub(/\A./, &:downcase) }) + ".rb"
end

now = {}
puts format("%-28s %8s %9s %9s %7s %9s", "workload", "size", "ruby ms", "lean ms", "x lean", "vs last")
workloads.each do |w|
  mod = Object.const_get(w["fn"].split(".").first(2).join("::"))
  t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  mod.public_send(mod::ENTRYPOINTS.fetch(w["fn"]), w["bench"])
  ms = (Process.clock_gettime(Process::CLOCK_MONOTONIC) - t) * 1000
  now[w["fn"]] = ms
  lean = w["native_us"] / 1000.0
  ratio = lean.positive? ? format("%.1f", ms / lean) : "-"
  diff = last[w["fn"]]&.positive? ? format("%+.0f%%", (ms.fdiv(last[w["fn"]]) - 1) * 100) : "-"
  puts format("%-28s %8d %9.0f %9.1f %7s %9s", w["fn"].delete_prefix("Programs."), w["bench"], ms, lean, ratio, diff)
end
puts format("%-28s %8s %9.0f", "total", "", now.values.sum)
File.write(last_file, JSON.generate(now))
