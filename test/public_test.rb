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

  def test_int_round_trip
    assert_equal(-4, Fixture.int_ops_ediv(-7, 2))
    assert_equal 1, Fixture.int_ops_emod(-7, 2)
    assert_equal(-(2**101), Fixture.int_ops_pow(-2, 101))
    assert_equal true, Fixture.int_ops_lt(-1, 0)
    assert_equal(-42, Fixture.int_ops_minus_forty_two)
    error = assert_raises(ArgumentError) { Fixture.int_ops_abs(1.0) }
    assert_match "a must be an Integer (Int), got 1.0", error.message
  end

  def test_int_field_round_trip
    account = Fixture::Account.new(owner: 1, balance: 5)
    assert_equal Fixture::Account.new(owner: 1, balance: -2**70), Fixture.account_charge(account, 2**70 + 5)
    error = assert_raises(ArgumentError) { Fixture::Account.new(owner: 1, balance: 1.5) }
    assert_match "balance must be an Integer (Int), got 1.5", error.message
  end

  def test_fixed_width_integers_are_range_checked
    assert_equal 84, Fixture.uint_ops_arith8(200, 60)
    assert_equal (2**64) - 1, Fixture.uint_ops_of_nat64((2**64) - 1)
    error = assert_raises(ArgumentError) { Fixture.uint_ops_arith8(256, 0) }
    assert_match "a must be an Integer in 0...2**8 (UInt8), got 256", error.message
    assert_raises(ArgumentError) { Fixture.uint_ops_arith64(-1, 0) }
    assert_raises(ArgumentError) { Fixture.uint_ops_arith_size(2**64, 0) }
  end

  def test_structure_with_fixed_width_fields
    p = Fixture::Pixel.new(r: 1, g: 2, wide: (2**64) - 1, id: 7, half: 65_535, n: 9)
    assert_equal Fixture::Pixel.new(r: 2, g: 1, wide: 0, id: 8, half: 0, n: 9), Fixture.pixel_swap(p)
    assert_raises(ArgumentError) { Fixture::Pixel.new(r: 256, g: 2, wide: 0, id: 7, half: 0, n: 9) }
  end

  def test_default_arguments_can_be_omitted
    assert_equal 6, Fixture.defaults_nat(1)
    assert_equal 3, Fixture.defaults_nat(1, 2)
    assert_equal 8, Fixture.defaults_computed(1)
    assert_equal(-11, Fixture.defaults_int(1))
    assert_equal 9, Fixture.defaults_int(1, 2)
    assert_equal 0, Fixture.defaults_bool(7)
    assert_equal 7, Fixture.defaults_bool(7, false)
    assert_equal 45, Fixture.defaults_wrapped(1)
    assert_equal 6, Fixture.defaults_succ(1)
    assert_raises(ArgumentError) { Fixture.defaults_nat(1, -1) }
  end

  def test_only_trailing_literal_defaults_are_optional
    assert_equal 13, Fixture.defaults_middle(1, 10)
    assert_raises(ArgumentError) { Fixture.defaults_middle(10) }
    assert_equal 3, Fixture.defaults_dependent(1, 2)
    assert_raises(ArgumentError) { Fixture.defaults_dependent(1) }
  end

  def test_structure_in_a_nested_namespace
    a = Fixture::Shop::Account.new(owner: 1, balance: -5)
    assert_equal Fixture::Shop::Account.new(owner: 1, balance: 2), Fixture.shop_account_deposit(a, 7)
    assert_equal Fixture::Shop::Inner::Tag.new(id: 2), Fixture.shop_inner_tag_next(Fixture::Shop::Inner::Tag.new(id: 1))
    assert_kind_of Module, Fixture::Shop
  end

  def test_structure_nested_in_another_structure
    order = Fixture::Order.new(first: Fixture::Order::Line.new(qty: 3), count: 4)
    assert_equal 12, Fixture.order_total(order)
    assert_operator Fixture::Order, :<, Data
  end

  def test_string_round_trip
    assert_equal "Hello, 日本語!", Fixture.strings_greet("日本語")
    assert_equal 3, Fixture.strings_len("日本語")
    assert_equal 9, Fixture.strings_bytes("日本語")
    assert_equal Encoding::UTF_8, Fixture.strings_greet("ascii".encode(Encoding::US_ASCII)).encoding
    assert_equal "say \"hi\" \#{not interpolated} \\ \n 日本語 🎉", Fixture.strings_quoted
  end

  def test_string_literal_keeps_control_characters
    assert_equal "tab\there\r\u0000\u0001\u007f\u0085 'single' end", Fixture.strings_controls
    assert_equal Encoding::UTF_8, Fixture.strings_controls.encoding
    assert_equal Encoding::UTF_8, Fixture.l_Fixture_Strings_ofChars(0).encoding
  end

  def test_string_must_be_valid_utf8
    error = assert_raises(ArgumentError) { Fixture.strings_len("\xff") }
    assert_match "s must be a valid UTF-8 String", error.message
    assert_raises(ArgumentError) { Fixture.strings_len("日本語".encode(Encoding::Shift_JIS)) }
    assert_raises(ArgumentError) { Fixture.strings_len(:sym) }
  end

  def test_string_argument_is_not_changed
    name = +"ab"
    Fixture.strings_exclaim(name, "c")
    assert_equal "ab", name
  end

  def test_char_is_a_one_character_string
    assert_equal "A", Fixture.strings_initial("a")
    assert_equal "語", Fixture.strings_initial("語")
    assert_equal 0x8a9e, Fixture.strings_code_of("語")
    assert_equal "ab🎉!", Fixture.strings_exclaim("ab", "🎉")
    error = assert_raises(ArgumentError) { Fixture.strings_initial("ab") }
    assert_match "c must be a one-character UTF-8 String (Char)", error.message
    assert_raises(ArgumentError) { Fixture.strings_initial("") }
  end

  def test_structure_with_string_and_char_fields
    p = Fixture::Strings::Person.new(name: "Ada", initial: "A", age: 36)
    assert_equal Fixture::Strings::Person.new(name: "Bob!", initial: "A", age: 36), Fixture.strings_person_rename(p, "Bob")
    assert_raises(ArgumentError) { Fixture::Strings::Person.new(name: 1, initial: "A", age: 36) }
  end

  def test_to_string_and_interpolation
    assert_equal (2**100).to_s, Fixture.strings_show_nat(2**100)
    assert_equal "-7", Fixture.strings_show_int(-7)
    assert_equal "日本: 3 (true)", Fixture.strings_describe("日本", 3, true)
  end

  def test_panic_raises_with_lean_message
    assert_equal 3, Fixture.strings_checked(3)
    error = assert_raises(Fixture::Lydite::Panic) { Fixture.strings_checked(4) }
    assert_match(/\APANIC at Fixture\.Strings\.checked Fixture:\d+:\d+: too big\z/, error.message)
    assert_kind_of StandardError, error
    assert_raises(Fixture::Lydite::Panic) { Fixture.l_Fixture_Strings_firstOf(0) }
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

  def test_structures_are_data
    p = Fixture::Point.new(x: 1, y: 2)
    assert_equal Fixture::Point.new(4, 6), Fixture.point_add(p, Fixture::Point.new(x: 3, y: 4))
    assert_equal({x: 1, y: 2}, p.to_h)
    assert p.frozen?
  end

  def test_structures_with_bool_and_nested_fields
    assert_equal Fixture::Flagged.new(n: 3, on: false), Fixture.flagged_toggle(Fixture::Flagged.new(n: 3, on: true))
    seg = Fixture.segment_of_points(Fixture::Point.new(1, 0), Fixture::Point.new(5, 0))
    assert_equal false, seg.closed
    assert_equal true, Fixture.segment_close(seg).closed
    assert_equal 4, Fixture.segment_width(seg)
  end

  def test_single_field_structure
    assert_equal Fixture::Meters.new(val: 10), Fixture.meters_double(Fixture::Meters.new(val: 5))
  end

  def test_data_works_with_pattern_matching
    case Fixture.segment_of_points(Fixture::Point.new(1, 2), Fixture::Point.new(3, 4))
    in {start: {x:}, closed: false}
      assert_equal 1, x
    end
  end

  def test_data_checks_fields_when_built
    error = assert_raises(ArgumentError) { Fixture::Point.new(x: -1, y: 0) }
    assert_match "x must be a non-negative Integer (Nat), got -1", error.message
    error = assert_raises(ArgumentError) { Fixture::Segment.new(start: 1, stop: Fixture::Point.new(0, 0), closed: true) }
    assert_match "start must be a Fixture::Point, got 1", error.message
    assert_raises(ArgumentError) { Fixture.point_add({x: 1, y: 2}, Fixture::Point.new(0, 0)) }
  end

  def test_functions_over_other_types_get_no_public_method
    refute_respond_to Fixture, :shape_area
    refute_respond_to Fixture, :pos_get
    refute Fixture.const_defined?(:Pos)
  end

  def test_internal_conversions_are_private
    refute_respond_to Fixture, :encode_Point
  end

  def test_rbs_declares_public_methods
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    _, _, decls = RBS::Parser.parse_signature(rbs)
    members = decls.first.members
    methods = members.grep(RBS::AST::Members::MethodDefinition).to_h { [_1.name, _1.overloads.first.method_type.to_s] }
    assert_equal "(Integer a, Integer b) -> Integer", methods[:add]
    assert_equal "(bool a, bool b) -> bool", methods[:both]
    assert_equal "(Point p, Point q) -> Point", methods[:point_add]
    assert_nil methods[:shape_area]
  end

  def test_rbs_marks_default_arguments_optional
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_includes rbs, "def self.defaults_int: (Integer a, ?Integer b, ?Integer c) -> Integer"
    assert_includes rbs, "def self.defaults_middle: (Integer a, Integer b, ?Integer c) -> Integer"
    assert_includes rbs, "def self.defaults_dependent: (Integer a, Integer b) -> Integer"
  end

  def test_rbs_declares_data_classes
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    _, _, decls = RBS::Parser.parse_signature(rbs)
    seg = decls.first.members.grep(RBS::AST::Declarations::Class).find { _1.name.name == :Segment }
    assert_equal :Data, seg.super_class.name.name
    attrs = seg.members.grep(RBS::AST::Members::AttrReader).to_h { [_1.name, _1.type.to_s] }
    assert_equal({start: "Point", stop: "Point", closed: "bool"}, attrs)
    new = seg.members.grep(RBS::AST::Members::MethodDefinition).find { _1.name == :new }
    assert_equal ["(Point start, Point stop, bool closed) -> instance", "(start: Point, stop: Point, closed: bool) -> instance"],
      new.overloads.map { _1.method_type.to_s }
  end

  def test_rbs_validates
    out, status = Open3.capture2e("rbs", "-I", OUT_DIR, "validate")
    assert status.success?, out
  end
end
