# frozen_string_literal: true

require "test_helper"
require "rbs"
require File.join(OUT_DIR, "fixture.rb")

class PublicTest < Minitest::Test
  def test_nat_and_bool_round_trip
    assert_equal 5, Fixture.add(2, 3)
    assert_equal 2**200, Fixture.pow(2, 200)
    assert_equal true, Fixture.lt(2, 3)
    assert_equal false, Fixture.both(true, false)
    assert_equal 2, Fixture.choose(false, 1, 2)
  end

  def test_names_are_snake_case
    assert_equal 13, Fixture.sum_squares(2, 3)
    assert_equal true, Fixture.is_even(4)
  end

  def test_constant_is_a_method_without_arguments
    assert_equal (2**128) + 7, Fixture.big
  end

  def test_rejects_values_outside_the_lean_type
    error = assert_raises(ArgumentError) { Fixture.add(-1, 2) }
    assert_match "a must be a non-negative Integer (Nat), got -1", error.message
    assert_raises(ArgumentError) { Fixture.add("1", 2) }
    assert_raises(ArgumentError) { Fixture.both(1, true) }
  end

  def test_functions_over_other_types_get_no_public_method
    refute_respond_to Fixture, :point_add
  end

  def test_rbs_declares_public_methods
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    _, _, decls = RBS::Parser.parse_signature(rbs)
    methods = decls.first.members.to_h { [_1.name, _1.overloads.first.method_type.to_s] }
    assert_equal "(Integer a, Integer b) -> Integer", methods[:add]
    assert_equal "(bool a, bool b) -> bool", methods[:both]
    assert_nil methods[:point_add]
  end
end
