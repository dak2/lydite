# frozen_string_literal: true

require "json"
require "rake/testtask"

FIXTURE_DIR = File.expand_path("test/lean", __dir__)
TMP_DIR = File.expand_path("tmp", __dir__)

desc "Build the Lean fixture, record native results, and generate Ruby from it"
task :fixture do
  mkdir_p TMP_DIR
  Dir.chdir(FIXTURE_DIR) do
    sh "lake build"
    cases = `lake exe cases`
    raise "lake exe cases failed" unless $?.success?

    File.write(File.join(TMP_DIR, "cases.json"), cases)
    roots = JSON.parse(cases).fetch("roots")
    sh "lake", "exe", "lydite-gen", "Fixture", "Fixture", *roots, "-o", File.join(TMP_DIR, "fixture.rb")
  end
end

Rake::TestTask.new(:test) do |t|
  t.libs << "test"
  t.test_files = FileList["test/**/*_test.rb"]
end
task test: :fixture

task default: :test
