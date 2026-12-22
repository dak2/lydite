# frozen_string_literal: true

require "test_helper"
require File.join(OUT_DIR, "fixture.rb")

# Not a second copy of the public tests: this keeps the exception table in docs/supported.md true.
class ContractTest < Minitest::Test
  L = Fixture::Lydite
  TWICE = {}.compare_by_identity.tap { |h| h[+"a"] = 1; h[+"a"] = 2 }.freeze
  TWICE_SET = Set.new.compare_by_identity.tap { |t| t << +"x" << +"x" }.freeze

  # One entry per table row, in order: the exception and calls whose messages the row must describe.
  ROWS = [
    ["ArgumentError", [-> { Fixture.hashes_total([1]) }]],
    ["ArgumentError", [-> { Fixture.proofs_pred(0) }, -> { Fixture::Staff::Bounded.new(n: 6, cap: 5) }, -> { Fixture.fins_at_(%w[a b], 2) }]],
    ["ArgumentError", [-> { Fixture.hashes_total(TWICE) }, -> { Fixture.sets_add(TWICE_SET, "y") }]],
    ["IndexError", [-> { Fixture.arrays_get_bang([1], 5) }, -> { Fixture.bytes_byte_at([5, 6], 2) }, -> { Fixture.floats_packed_at([1.0], 2) }]],
    ["L::Panic", [-> { Fixture.strings_checked(4) }]],
    ["L::Error", [-> { Fixture.errors_parse("4x") }]],
    ["IOError", [-> { Fixture.effects_checked(0) }]],
    ["RangeError", [-> { Fixture.hashes_zeros(1) }]],
    ["L::StackOverflow", [-> { Fixture.ackermann(1, 1_000_000) }]]
  ].freeze

  def table
    doc = File.read(File.expand_path("../docs/supported.md", __dir__), encoding: "UTF-8")
    doc[/\*\*Exceptions\.\*\*.*?\n\n(\|.*?)\n\n/m, 1].lines.drop(2).map do |row|
      name, _, message = row.split(/ \| /, 3).map(&:strip)
      # Not literal text: `<...>` stands for any value.
      templates = message.scan(/``\s?(.+?)\s?``|`([^`]+)`/).map { |a, b| a || b }.map do |t|
        Regexp.new("\\A#{Regexp.escape(t).gsub(/<[^>]*>/, ".*")}\\z", Regexp::MULTILINE)
      end
      [name.delete_prefix("| ").delete("`"), templates]
    end
  end

  def test_documented_exceptions_are_raised_as_described
    rows = table
    assert_equal ROWS.map(&:first), rows.map(&:first)
    ROWS.zip(rows).each do |(name, calls), (_, templates)|
      klass = name.start_with?("L::") ? L.const_get(name.delete_prefix("L::")) : Object.const_get(name)
      assert_operator klass, :<, StandardError
      calls.each do |call|
        message = assert_raises(klass, name, &call).message
        assert templates.any? { it.match?(message) }, "#{name}: #{message.inspect} matches no documented message"
      end
    end
  end
end
