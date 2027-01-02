# frozen_string_literal: true

require "json"
require "rake/testtask"
require "rbconfig"

FIXTURE_DIR = File.expand_path("test/lean", __dir__)
LYDITE = File.expand_path(".lake/build/bin/lydite", __dir__)
OUT_DIR = File.expand_path("tmp", __dir__)

desc "Build the Lean fixture, record native results, and compile it to Ruby"
task :fixture do
  mkdir_p OUT_DIR
  sh "lake build"
  Dir.chdir(FIXTURE_DIR) do
    sh "lake build"
    # Not the locale encoding: the cases hold UTF-8 text, and CI runs under a POSIX locale.
    cases = `lake exe cases`.force_encoding(Encoding::UTF_8)
    raise "lake exe cases failed" unless $?.success?

    File.write(File.join(OUT_DIR, "cases.json"), cases)
    sh LYDITE, "compile", "Fixture", *JSON.parse(cases).fetch("roots"), "-o", OUT_DIR

    programs = `lake exe programs`.force_encoding(Encoding::UTF_8)
    raise "lake exe programs failed" unless $?.success?

    File.write(File.join(OUT_DIR, "programs.json"), programs)
    program_modules(programs).each { |m| sh LYDITE, "compile", m, "--strict", "-o", OUT_DIR }
  end
end

def program_modules(json) = JSON.parse(json).map { _1["fn"].split(".").first(2).join(".") }.uniq

desc "Time each program in Ruby against native Lean (RUBYOPT=--yjit, RUNS=n, BASE=old tmp dir); compares with the last run or BASE"
task bench: :fixture do
  native = Dir.chdir(FIXTURE_DIR) { `lake exe programs --bench` }
  raise "lake exe programs --bench failed" unless $?.success?

  File.write(File.join(OUT_DIR, "native-bench.json"), native)
  ruby "bench/run.rb", File.join(OUT_DIR, "native-bench.json"), OUT_DIR, *ENV["BASE"]
end

desc "Pack the compiler and its licenses into tmp/package for a release"
task :package do
  # Not Lake's default: it marks the binary as built for macOS 99.
  ENV["MACOSX_DEPLOYMENT_TARGET"] ||= "14.0"
  sh "lake build"
  version = `#{LYDITE} --version`[/\Alydite (\S+)/, 1] or raise "lydite --version failed"
  mac = RbConfig::CONFIG["host_os"].start_with?("darwin")
  # Not host_cpu alone: a Mac says arm64 where Linux says aarch64.
  cpu = RbConfig::CONFIG["host_cpu"].sub("aarch64", "arm64")
  name = "lydite-#{version}-#{mac ? "macos" : "linux"}-#{cpu}"
  dir = File.join(OUT_DIR, "package")
  rm_rf dir
  mkdir_p File.join(dir, name)
  cp LYDITE, File.join(dir, name)
  Dir.chdir(File.join(dir, name)) do
    # Not a full strip on macOS: it refuses symbols the binary looks up at run time.
    sh "strip", *("-x" if mac), "lydite"
    # Not the linker's signature: strip breaks it, and an Apple silicon Mac kills a binary without a valid one.
    sh "codesign", "--force", "--sign", "-", "lydite" if mac
  end
  cp "LICENSE.txt", File.join(dir, name)
  # Not Lean's own files alone: they leave out some libraries it links in.
  cp_r "licenses", File.join(dir, name)
  lean = `lean --print-prefix`.chomp
  cp File.join(lean, "LICENSE"), File.join(dir, name, "licenses/lean.txt")
  cp File.join(lean, "LICENSES"), File.join(dir, name, "licenses/lean-libraries.txt")
  # Not gzip: the archive would be 57 MB instead of 36.
  sh "tar", "-cJf", "#{name}.tar.xz", name, chdir: dir
end

Rake::TestTask.new(:test) do |t|
  t.libs << "test"
  # Not `Encoding.default_external=` in the tests: Ruby warns about setting it at run time.
  t.ruby_opts << "-EUTF-8"
  t.test_files = FileList["test/*_test.rb"]
end
task test: :fixture

task default: :test
