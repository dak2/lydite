# frozen_string_literal: true

require "test_helper"
require "rbconfig"
require "json"
require "tmpdir"
require "fileutils"

class ExamplesTest < Minitest::Test
  def test_shop_example_prints_its_expected_output = check_example("Shop")

  def test_booking_example_prints_its_expected_output = check_example("Booking")

  def check_example(mod)
    dir = File.expand_path("../examples/#{mod.downcase}", __dir__)
    out, status = Open3.capture2e(LYDITE, "compile", mod, "-o", "out", "--strict", chdir: dir)
    assert status.success?, out
    out, err, status = Open3.capture3(RbConfig.ruby, "app.rb", chdir: dir)
    assert status.success?, err
    assert_empty err
    assert_equal File.read(File.join(dir, "expected.txt")), out.force_encoding(Encoding::UTF_8)
  end

  # Not a copy of the README: the guide's own blocks are run, so it cannot drift from what Lydite does.
  def test_readme_getting_started_runs_as_written
    guide = File.read(File.expand_path("../README.md", __dir__), encoding: "UTF-8")[/## Getting started.*?(?=\n## )/m]
    blocks = guide.scan(/^ *```(\w+)\n(.*?)^ *```/m).map { |lang, body| [lang, body.gsub(/^   /, "")] }
    lakefile = blocks.filter_map { |lang, body| body[/<<'EOF'\n(.*?)^EOF/m, 1] if lang == "sh" }.first
    lean = blocks.find { |lang, _| lang == "lean" }[1]
    ruby = blocks.find { |lang, _| lang == "ruby" }[1]
    assert lakefile && lean && ruby, "README getting started lost a block"
    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "lakefile.toml"), lakefile)
      FileUtils.cp(File.join(FIXTURE_DIR, "lean-toolchain"), dir)
      File.write(File.join(dir, "Shop.lean"), lean)
      command = blocks.filter_map { |lang, body| body[/^lydite compile .*$/] if lang == "sh" }.first
      out, status = Open3.capture2e(LYDITE, *command.split.drop(1), chdir: dir)
      assert status.success?, out
      setup, checks = ruby.lines.partition { |l| !l.include?("# ") }
      refute_empty checks
      script = "require \"json\"\n" + setup.join + checks.map do |line|
        code, expected = line.split(/\s+# /, 2)
        "begin; r = (#{code.strip}).inspect; rescue => e; r = \"\#{e.class}: \#{e.message}\"; end; " \
          "puts JSON.generate([r, #{expected.strip.delete_prefix("=> ").dump}])\n"
      end.join
      File.write(File.join(dir, "guide.rb"), script)
      out, status = Open3.capture2e(RbConfig.ruby, "guide.rb", chdir: dir)
      assert status.success?, out
      results = out.lines.map { JSON.parse(it) }
      assert_equal checks.size, results.size, out
      results.each { |got, want| assert_equal want, got }
    end
  end
end
