# frozen_string_literal: true

require "test_helper"
require "rbconfig"

class ExamplesTest < Minitest::Test
  def test_shop_example_prints_its_expected_output
    dir = File.expand_path("../examples/shop", __dir__)
    out, status = Open3.capture2e(LYDITE, "compile", "Shop", "-o", "out", "--strict", chdir: dir)
    assert status.success?, out
    out, err, status = Open3.capture3(RbConfig.ruby, "app.rb", chdir: dir)
    assert status.success?, err
    assert_empty err
    assert_equal File.read(File.join(dir, "expected.txt")), out.force_encoding(Encoding::UTF_8)
  end
end
