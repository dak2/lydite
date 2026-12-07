# frozen_string_literal: true

require "json"
require "rake/testtask"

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
  end
end

Rake::TestTask.new(:test) do |t|
  t.libs << "test"
  # Not `Encoding.default_external=` in the tests: Ruby warns about setting it at run time.
  t.ruby_opts << "-EUTF-8"
  t.test_files = FileList["test/*_test.rb"]
end
task test: :fixture

task default: :test
