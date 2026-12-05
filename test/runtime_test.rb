# frozen_string_literal: true

require "test_helper"

class RuntimeTest < Minitest::Test
  R = Lydite::Runtime

  def test_nat_sub_saturates
    assert_equal 0, R.lean_nat_sub(3, 5)
  end

  def test_nat_div_and_mod_by_zero
    assert_equal 0, R.lean_nat_div(7, 0)
    assert_equal 7, R.lean_nat_mod(7, 0)
  end

  def test_nat_log2
    assert_equal 0, R.lean_nat_log2(0)
    assert_equal 0, R.lean_nat_log2(1)
    assert_equal 100, R.lean_nat_log2(1 << 100)
  end

  def test_nat_dec_returns_0_or_1
    assert_equal [1, 0, 1], [R.lean_nat_dec_eq(2, 2), R.lean_nat_dec_lt(2, 2), R.lean_nat_dec_le(2, 2)]
  end

  def test_tag
    assert_equal 2, R.tag(2)
    assert_equal 1, R.tag(R::Ctor.new(1, []))
  end

  def test_apply_under_exact_and_over
    add3 = R::Closure.new(->(a, b, c) { a + b + c }, 3, [])
    partial = R.apply(add3, 1)
    assert_instance_of R::Closure, partial
    assert_equal 6, R.apply(partial, 2, 3)

    curried = R::Closure.new(->(a) { R::Closure.new(->(b) { a * b }, 1, []) }, 1, [])
    assert_equal 12, R.apply(curried, 3, 4)
  end

  def test_list_round_trip
    assert_equal [1, 2, 3], R.list_to_a(R.list_of([1, 2, 3]))
    assert_equal R::NIL, R.list_of([])
  end

  def test_require_externs_names_missing
    error = assert_raises(R::MissingExtern) { R.require_externs!(:lean_nat_add, :lean_nope) }
    assert_match "lean_nope", error.message
  end
end
