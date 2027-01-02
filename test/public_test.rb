# frozen_string_literal: true

require "test_helper"
require "rbs"
require "timeout"
require "delegate"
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
    assert_equal "a, b.", Fixture.defaults_text(%w[a b])
    assert_equal "a-b.", Fixture.defaults_text(%w[a b], "-")
    assert_equal "a-b!", Fixture.defaults_text(%w[a b], "-", "!")
    assert_equal "s\"\#{x}\"\n語語\u0000", Fixture.defaults_tricky("s")
    assert_equal "a, b.", Fixture.defaults_text(%w[a b])
  end

  def test_structure_fields_with_literal_defaults_can_be_omitted
    stock = Fixture::Defaults::Stock.new(name: "tea", price: 3, total: 9)
    assert_equal [1, nil, "new", [], []], [stock.qty, stock.note, stock.tag, stock.labels, stock.sizes]
    assert_equal [3, 5], [Fixture.defaults_extra(3), Fixture.defaults_extra(3, [1], [2])]
    assert_equal 6, Fixture.defaults_stock_cost(stock.with(qty: 2))
    assert_equal "old", Fixture::Defaults::Stock.new("tea", 3, 2, 6, nil, "old", ["a"]).tag
    assert_equal "x", Fixture::Defaults::Stock.new("tea", 3, 2, 6, "x").note
    assert_match "missing keyword: :total", assert_raises(ArgumentError) { Fixture::Defaults::Stock.new(name: "tea", price: 3) }.message
    assert_raises(ArgumentError) { Fixture::Defaults::Stock.new(name: "tea", price: 3, total: 9, qty: -1) }
    cart = Fixture::Defaults::Cart.new(total: 200)
    assert_equal [Fixture::Defaults::Discount::None.new, Fixture::Defaults::Marker.new], [cart.discount, cart.marker]
    half = Fixture::Defaults::Discount::Percent.new(p: 50)
    assert_equal [200, 100, 50], [Fixture.defaults_cart_pay(cart), Fixture.defaults_cart_pay(cart, half), Fixture.defaults_cart_pay(cart.with(discount: half), half)]
    none = Fixture::Defaults::Discount::None.new
    assert_equal [cart, none], [Fixture::Defaults::Cart.new(200), cart.promo]
    assert_equal [50, 100], [Fixture.defaults_cart_bump(cart, half), Fixture.defaults_cart_bump(cart, none)]
    assert_equal 90, Fixture.defaults_cart_bump(cart)
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_includes rbs, "def self.new: (String name, Integer price, Integer qty, Integer total, ?String? note, ?String tag, ?Array[String] labels, ?Array[Integer] sizes) -> instance"
    assert_includes rbs, "| (name: String, price: Integer, ?qty: Integer, total: Integer, ?note: String?, ?tag: String, ?labels: Array[String], ?sizes: Array[Integer]) -> instance"
    assert_includes rbs, "| (total: Integer, ?discount: Defaults::Discount, ?marker: Defaults::Marker, ?promo: Defaults::Discount) -> instance"
    assert_includes rbs, "def self.defaults_cart_bump: (Defaults::Cart c, ?Defaults::Discount d, ?Defaults::Discount e) -> Integer"
  end

  def test_tree_set_is_a_ruby_set_in_order
    f = Fixture
    a = f::Sets::Labels.new(names: Set["b", "a"])
    assert_equal [%w[b a], %w[a b c]], [a.names.to_a, f.sets_labels_join(a, f::Sets::Labels.new(names: Set["c"])).names.to_a]
    assert_equal a.names, f.sets_labels_join(a, f::Sets::Labels.new).names
    assert_equal [[-5, 2, 30], [2, 30]], [f.sets_sorted(Set[30, 2], Set[-5]).to_a, f.sets_sorted(Set[30, 2]).to_a]
    s = Set[1]
    3.times { |n| assert_equal [1, *10..10 + n], f.sets_sorted(s << 10 + n).to_a }
    assert_equal "abc", f.sets_longest(Set["a", "abc"])
    assert_match "distinct in Ruby but equal in Lean", assert_raises(ArgumentError) { f.sets_longest(Set["a", "b"]) }.message
    assert_equal "s must be a Set, got [1]", assert_raises(ArgumentError) { f.sets_sorted([1]) }.message
  end

  def test_a_default_that_is_a_whole_structure_can_be_omitted
    f = Fixture
    assert_equal '1 all true none (some 5) 2 20 90, a#{b} true none (some 5) 1 20 100', f.defaults_search(1)
    assert_equal f.defaults_search_by_lean(1), f.defaults_search(1)
    s = f::Defaults::Search.new(name: "x")
    assert_equal [f::Defaults::Span.new, f::Defaults::Span.new(max: 5), f::Defaults::Paging.new(page: 2)], [s.price, s.weight, s.paging]
    assert Ractor.shareable?(s)
    assert_raises(ArgumentError) { f::Defaults::Search.new(price: f::Defaults::Span.new(min: -1)) }
    assert_equal 7, f.defaults_short
    # Not optional: Ruby could not load a literal this deep or this long.
    assert_equal [1, 1], [f.instance_method(:defaults_deep).arity, f.instance_method(:defaults_bushy).arity]
    # Not the second parameter's default: a list with elements has no literal.
    e = assert_raises(ArgumentError) { f.defaults_rule_size }
    assert_match "wrong number of arguments", e.message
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
    [7, 2**70].each { |n| assert_equal Encoding::UTF_8, Fixture.strings_show_nat(n).encoding }
    [7, -7, -2**70].each { |i| assert_equal Encoding::UTF_8, Fixture.strings_show_int(i).encoding }
    assert_equal Encoding::UTF_8, Fixture.strings_show_u8(7).encoding
    assert_equal Encoding::UTF_8, Fixture.layout_items(2).encoding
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
    names = [+"a", +"b"]
    assert_equal "aaa", Fixture.strings_repeated(name.clear << "a", 3)
    assert_equal ["a!", "b!"], Fixture.containers_shout(names)
    refute_predicate name, :frozen?
    refute names.any?(&:frozen?)
    refute_predicate Fixture.strings_pick(true), :frozen?
    refute Fixture.containers_shout(names).any?(&:frozen?)
  end

  def test_strings_are_not_shared_with_the_caller
    given = +"ab"
    assert_equal "abxaby" + "ab", Fixture.owned_fork(given)
    assert_equal "ab", given
    refute_predicate given, :frozen?
    assert_equal "ab!", Fixture.strings_exclaim("a".freeze, "b")
    stock = Fixture.owned_stock_from(0)
    stock[0] << "changed"
    assert_equal ["ab!", "cd!"], Fixture.owned_stock_from(0)
    assert_equal "ab!xab!", Fixture.owned_stock_grown("x")
    rows = [+"ab", +"c"]
    assert_equal "abxabab!", Fixture.owned_element(rows)
    assert_equal ["ab", "c"], rows
  end

  def test_rat_is_a_ruby_rational
    f = Fixture
    assert_equal [1999 * 11 / 10, 1999 * 108 / 100], [f.ratios_tax(1999), f.ratios_tax(1999, 8/100r)]
    assert_equal [5/2r, 4r], [f.ratios_shift, f.ratios_shift(9/2r)]
    assert_equal [3/2r, -3/2r, 0r], [f.ratios_reduced(6, 4), f.ratios_reduced(-6, 4), f.ratios_reduced(1, 0)]
    assert_instance_of Rational, f.ratios_shift(1r, 1r)
    assert_equal [1/2r, nil], [f.ratios_twice(1/4r), f.ratios_twice(nil)]
    assert_equal 5/6r, f.ratios_total([1/2r, 1/3r])
    assert_equal({ 1/2r => 2, 1r => 1 }, f.ratios_tally([1/2r, 1r, 2/4r]))
    assert_equal 110r, f.ratios_item_total(f::Ratios::Item.new(price: 100))
    assert_equal [f::Rational.new(whole: 3), 5/2r], f.rational_add(f::Rational.new(whole: 2), 1/2r)
    assert_equal "a must satisfy 0 < r, got (-1/1)", assert_raises(ArgumentError) { f.ratios_positive(-1r) }.message
    [1, 0.5, "1/2", nil].each { |x| assert_equal "a must be a Rational (Rat), got #{x.inspect}", assert_raises(ArgumentError) { f.ratios_parts(x) }.message }
    assert_raises(ArgumentError) { f::Ratios::Item.new(price: 100, rate: 1) }
    # Not optional: these defaults are too large or too slow to work out.
    assert_equal [2, 1], [f.instance_method(:ratios_huge).arity, f.instance_method(:ratios_slow).arity]
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_match "def self.ratios_tax: (Integer yen, ?::Rational rate) -> Integer", rbs
  end

  def test_plain_date_is_a_ruby_date
    f = Fixture
    d = Date.new(2026, 1, 31)
    assert_equal [Date.new(2026, 2, 7), 7], [f.dates_shift(d, 7), f.dates_between(d, d + 7)]
    assert_equal [Date.new(2026, 1, 5), nil], [f.dates_latest([Date.new(2025, 12, 31), Date.new(2026, 1, 5)]), f.dates_latest([])]
    assert_equal [[d, 1], [d + 1, 2]], f.dates_tally([d + 1, d, d + 1]).to_a
    assert_equal d, f.dates_parse("2026-01-31")
    assert_raises(f::Lydite::Error) { f.dates_parse("2026-02-30") }
    assert_match(/\Ad must satisfy /, assert_raises(ArgumentError) { f.dates_weekday(Date.new(2026, 2, 1)) }.message)
    [nil, "2026-01-31", Time.at(0), DateTime.new(2026, 1, 31), d + 0.5r].each do |x|
      assert_equal "a must be a Date without a time of day (PlainDate), got #{x.inspect}", assert_raises(ArgumentError) { f.dates_between(x, d) }.message
    end
  end

  def test_date_arithmetic_matches_ruby
    r = Random.new(1)
    500.times do
      d = Date.new(1970, 1, 1, Date::GREGORIAN) + r.rand(-900_000..900_000)
      n = r.rand(-5000..5000)
      assert_equal d + n, Fixture.dates_shift(d, n)
      assert_equal [d.strftime("%Y-%m-%d"), d.cwday, d.yday, d.jd - 2_440_588], Fixture.dates_facts(d) if d.year.between?(0, 9999)
      plan = Fixture::Dates::Plan.new(name: "a", started_on: d)
      assert_equal d >> n % 100, Fixture.dates_plan_renew(plan, n % 100).started_on
    end
  end

  # Not the Julian date Ruby shows by default before 1582: the day is the same, and Lean's calendar is Gregorian.
  def test_an_old_date_stays_the_same_day
    d = Date.new(1500, 3, 1)
    assert_equal "1500-03-11", Fixture.dates_facts(d).first
    assert_equal d, Fixture.dates_shift(d, 0)
    assert_equal "1500-03-11", Fixture::Dates::Plan.new(name: "a", started_on: d).started_on.to_s
  end

  def test_timestamp_is_a_ruby_time
    f = Fixture
    [0, 1, -1, -1_000_000_001, 999_999_999, 1_767_225_600_123_456_789].each do |n|
      t = Time.at(0, n, :nsec, in: "+09:00")
      assert_equal [n, t], [f.dates_nanos(t), f.dates_of_nanos(n)]
      assert_predicate f.dates_of_nanos(n), :utc?
    end
    t = Time.new(2026, 1, 1, 8, 59, 59, in: "+09:00")
    assert_equal Date.new(2025, 12, 31), f.dates_day(t)
    s = f::Dates::Session.new(user: 1, seen_at: t)
    assert_equal [false, true], [f.dates_session_expired(s, t + 60, 60), f.dates_session_expired(s, t + 61, 60)]
    assert_in_delta Time.now, f.dates_now, 5
    assert_equal t + 5, f.dates_session_touch(s, t + 5).seen_at
    assert_equal "t must be a Time (Timestamp), got 5", assert_raises(ArgumentError) { f.dates_nanos(5) }.message
  end

  def test_an_empty_map_or_set_default_can_be_left_out
    f = Fixture
    blank = f::Hashes::Blank.new(id: 1, filled: Set[1, 2])
    assert_equal [Set[], {}, {}], [blank.tags, blank.stock, blank.order]
    assert_equal [2, 4], [f.hashes_blank_size(blank), f.hashes_blank_size(blank, { 1 => 1 }, Set[3])]
    assert_match "missing keyword: :filled", assert_raises(ArgumentError) { f::Hashes::Blank.new(id: 1) }.message
    # Not optional: `{}` would lose the capacity, and with it Lean's order.
    assert_equal 2, f.instance_method(:hashes_spread).arity
    assert_match "def self.hashes_blank_size: (Hashes::Blank x, ?Hash[Integer, Integer] extra, ?::Set[Integer] more) -> Integer", File.read(File.join(OUT_DIR, "fixture.rbs"))
  end

  def test_a_data_keeps_its_own_dates
    t = Time.at(5, 1.5r, :nsec, in: "+09:00")
    s = Fixture::Dates::Session.new(user: 1, seen_at: t)
    t.utc
    assert_equal [Time.at(5, 1, :nsec), 0, true], [s.seen_at, s.seen_at.utc_offset, Ractor.shareable?(s)]
    plan = Fixture::Dates::Plan.new(name: "a", started_on: Date.new(2026, 1, 1), canceled_on: Date.new(2026, 2, 1))
    assert_same plan, Fixture.dates_plan_same(plan)
    assert Ractor.shareable?(Fixture.dates_plan_renew(plan, 1))
    assert_raises(ArgumentError) { plan.with(started_on: Date.new(2026, 1, 1) + 0.5r) }
  end

  def test_rat_arithmetic_matches_ruby
    r = Random.new(1)
    pick = -> { Rational(r.rand(-40..40), r.rand(1..12)) }
    500.times do
      a, b = pick.(), pick.()
      inv = ->(x) { x.zero? ? 0r : 1 / x }
      assert_equal [a + b, a - b, a * b, a * inv.(b), -a, inv.(a), a**3, inv.(a)**2, a.abs, [a, b].min, [a, b].max], Fixture.ratios_arith(a, b)
      assert_equal [a < b, a <= b, a == b], Fixture.ratios_compare(a, b)
      assert_equal [a.numerator, a.denominator, a.floor, a.ceil], Fixture.ratios_parts(a)
    end
  end

  def test_float_array_is_an_array_of_floats
    assert_equal [0.0, 1.0, 2.0], Fixture.floats_packed_of(3)
    assert_equal 4.5, Fixture.floats_packed_sum([1.5, 3.0])
    assert_raises(ArgumentError) { Fixture.floats_packed_sum([1]) }
    assert_raises(IndexError) { Fixture.floats_packed_at([1.0], 2**70) }
    assert_equal 200_000, Timeout.timeout(10) { Fixture.floats_packed_grow(200_000) }
  end

  def test_returned_arrays_carry_no_internal_state
    Fixture.owned_sorted_both([3, 1, 2]).each { |xs| assert_empty xs.instance_variables }
  end

  def test_string_map_is_linear
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    assert_equal "B" * 200_000, Fixture.owned_mapped("b" * 200_000)
    assert_equal "É" * 200_000, Fixture.owned_mapped("é" * 200_000)
    assert_operator Process.clock_gettime(Process::CLOCK_MONOTONIC) - started, :<, 5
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

  def test_backtrace_names_lean_declarations
    error = assert_raises(Fixture::Lydite::Panic) { Fixture.strings_checked(4) }
    trace = Fixture::Lydite.backtrace(error)
    assert_includes trace.map { it[/in '(.*)'/, 1] }, "Fixture.Strings.checked"
    assert_equal error.backtrace.size, trace.size
    assert_equal error.backtrace.last, trace.last
    assert_equal [], Fixture::Lydite.backtrace(IndexError.new)
    error.set_backtrace(["custom"])
    assert_equal ["custom"], Fixture::Lydite.backtrace(error)
    assert_equal "Fixture.Text.replaced", Fixture::LEAN_NAMES["l_Fixture_Text_replaced"]
    assert_equal "Fixture.Strings.spec_price", Fixture::LEAN_NAMES["l_Fixture_Strings_spec__price"]
    assert_equal "Fixture.Strings.spec_1", Fixture::LEAN_NAMES["l_Fixture_Strings_spec__1"]
    assert_includes Fixture::LEAN_NAMES.values, "List.foldl, specialized for Fixture.Strings.spec_1"
    assert_equal "Fixture.Strings._boxed", Fixture::LEAN_NAMES["l_Fixture_Strings___boxed"]
    assert_equal "Fixture.Strings._lam_1", Fixture::LEAN_NAMES["l_Fixture_Strings___lam__1"]
    assert_equal "Fixture.Strings._at_.limit (constant)", Fixture::LEAN_NAMES["l_Fixture_Strings___at___00limit___closed__0"]
    assert_equal "Fixture.Strings.«a.b»", Fixture::LEAN_NAMES["l_Fixture_Strings_a_x2eb"]
    assert_includes Fixture::LEAN_NAMES.values, "List.foldl, specialized for Fixture.Strings._at_.spec_1"
    assert_includes Fixture::LEAN_NAMES.values, "Fixture.Strings._at_.Nat.add.spec_1"
    assert_equal "Lean.Name.str", Fixture::LEAN_NAMES["l_Lean_Name_str___override"]
    assert_equal "Fixture.Strings._at_.twice, specialized for Fixture.Strings.useTwice", Fixture::LEAN_NAMES["l_Fixture_Strings___at___00twice___at___00Fixture_Strings_useTwice_spec__0"]
    elsewhere = Module.new { def self.l_Fixture_Strings_checked = raise("not Lean") }
    error = assert_raises(RuntimeError) { elsewhere.l_Fixture_Strings_checked }
    assert_equal error.backtrace.first, Fixture::Lydite.backtrace(error).first
    assert(Fixture::LEAN_NAMES.values.any? { it.include?(", specialized for Fixture.") })
    refute(Fixture::LEAN_NAMES.values.map { it.sub(/Strings\.(spec_1|_boxed|_lam_1|_at_\.\w+.*)\z/, "") }.any? { it.match?(/_private|_redArg|_boxed|_at_|_lam_|_closed_|_hyg|spec_\d/) })
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_match "def self.backtrace: (::Exception e) -> ::Array[::String]", rbs
    assert_match "class StackOverflow < ::StandardError", rbs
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
    refute_respond_to Fixture, :proofs_opaque_get
    refute Fixture::Proofs.const_defined?(:Opaque)
  end

  def test_internal_conversions_are_private
    refute_respond_to Fixture, :encode_Point
  end

  def test_string_functions_walk_by_character
    assert_equal "HéLLO", Fixture.text_upper("héllo")
    assert_equal %w[日本 語], Fixture.text_words("日本 語")
    assert_equal 42, Fixture.text_parse_nat("42")
    assert_nil Fixture.text_parse_nat("4x")
    assert_equal %w[é 🎉], Fixture.text_chars("é🎉")
    assert_equal "é", Fixture.text_first_n("é🎉", 1)
    assert_equal Encoding::UTF_8, Fixture.text_reversed("é🎉").encoding
    input = "héllo"
    Fixture.text_upper(input)
    assert_equal "héllo", input
  end

  def test_hash_map_backed_functions
    assert_equal 3, Fixture.maps_distinct([1, 2, 2, 3])
    assert_equal 9, Fixture.maps_lookup([1, 2, 3], 3)
    assert_nil Fixture.maps_lookup([1, 2, 3], 4)
    assert_equal true, Fixture.maps_member(%w[日本 語], "語")
    assert_equal [1, 3], Fixture.maps_without([1, 2, 3], 2).sort
  end

  def test_fieldless_inductive_is_a_symbol
    assert_equal :green, Fixture.color_next(:red)
    assert_equal :mid_high, Fixture.enums_level_raise(:low)
    assert_equal :top, Fixture.enums_level_raise(:top)
    assert_equal 2, Fixture.enums_rank(:top)
    assert_equal 1, Fixture.enums_rank
    assert_equal :lt, Fixture.enums_order(1, 2)
    assert_equal :gt, Fixture.enums_flip(:lt)
    assert_equal %i[top top], Fixture.enums_tops(%i[low top mid_high top])
    assert_equal :mid_high, Fixture.enums_maybe(:low)
    assert_nil Fixture.enums_maybe(nil)
    assert_equal :class, Fixture.enums_odd_id(:class)
    assert_equal :one, Fixture.enums_only_same(:one)
    assert_equal :low, Fixture.enums_only_pick(:one)
    assert_equal :top, Fixture.enums_only_pick(:one, :top)
    error = assert_raises(ArgumentError) { Fixture.enums_level_raise(:high) }
    assert_match "arg0 must be one of :low, :mid_high, :top (Fixture.Enums.Level), got :high", error.message
    assert_raises(ArgumentError) { Fixture.enums_level_raise("low") }
  end

  def test_symbol_field_in_data
    task = Fixture::Enums::Task.new(title: "t", level: :low, done: false)
    assert_equal Fixture::Enums::Task.new(title: "t", level: :mid_high, done: false), Fixture.enums_task_escalate(task)
    assert_raises(ArgumentError) { Fixture::Enums::Task.new(title: "t", level: :nope, done: false) }
  end

  def test_tuple_is_a_flat_array
    assert_equal ["a", 1], Fixture.tuples_swap([1, "a"])
    assert_equal [true, "x", 1], Fixture.tuples_rotate([1, true, "x"])
    assert_equal [3, 1, 2], Fixture.tuples_left_nested([[1, 2], 3])
    assert_equal [1, 9], Fixture.tuples_min_max([4, 9, 1])
    assert_nil Fixture.tuples_min_max([])
    assert_equal 5, Fixture.tuples_total([["a", 2], ["b", 3]])
    assert_equal [[1, "a"], [2, "b"]], Fixture.tuples_zipped([1, 2], %w[a b])
    assert_equal [3, 9], Fixture.pair(3)
    assert_equal [["a", 2], ["b", 1]], Fixture.maps_freq(%w[a b a]).sort
    refute_predicate Fixture.tuples_swap([1, "a"]), :frozen?
  end

  def test_tuple_with_containers_inside
    assert_equal [[[1, false]], [1, "s"], true], Fixture.tuples_mixed([true, [1, "s"], [[1, false]]])
    assert_equal [[], nil, false], Fixture.tuples_mixed([false, nil, []])
    assert_equal 10, Fixture.tuples_middle([1, [2, 3], 4])
    error = assert_raises(ArgumentError) { Fixture.tuples_mixed([true, [1], []]) }
    assert_match "t[1] must be an Array of 2 elements or nil, got [1]", error.message
    error = assert_raises(ArgumentError) { Fixture.tuples_mixed([true, nil, [[1, 2]]]) }
    assert_match "t[2][0][1] must be true or false (Bool), got 2", error.message
    error = assert_raises(ArgumentError) { Fixture.tuples_middle([1, 2, 3, 4]) }
    assert_match "t must be an Array of 3 elements, got [1, 2, 3, 4]", error.message
  end

  def test_tuple_arguments_are_checked
    error = assert_raises(ArgumentError) { Fixture.tuples_swap([1]) }
    assert_match "p must be an Array of 2 elements, got [1]", error.message
    error = assert_raises(ArgumentError) { Fixture.tuples_rotate([1, true]) }
    assert_match "t must be an Array of 3 elements, got [1, true]", error.message
    error = assert_raises(ArgumentError) { Fixture.tuples_rotate([1, 2, "x"]) }
    assert_match "t[1] must be true or false (Bool), got 2", error.message
    error = assert_raises(ArgumentError) { Fixture.tuples_total([["a", 2], ["b", -1]]) }
    assert_match "ps[1][1] must be a non-negative Integer (Nat), got -1", error.message
    error = assert_raises(ArgumentError) { Fixture.tuples_left_nested([[1], 3]) }
    assert_match "t[0] must be an Array of 2 elements, got [1]", error.message
  end

  def test_tuple_field_in_data
    span = Fixture::Tuples::Span.new(range: [2, 5], label: ["x", 1])
    assert_equal 3, Fixture.tuples_span_width(span)
    assert_equal Fixture::Tuples::Span.new(range: [3, 6], label: ["x", 1]), Fixture.tuples_span_shift(span, 1)
    assert_predicate span.range, :frozen?
    assert_predicate span.label[0], :frozen?
    assert_equal 1, Fixture.tuples_span_width(Fixture::Tuples::Span.new(range: [0, 1], label: nil))
    error = assert_raises(ArgumentError) { Fixture::Tuples::Span.new(range: [0, 1], label: ["x"]) }
    assert_match 'label must be an Array of 2 elements or nil, got ["x"]', error.message
  end

  def test_inductive_with_fields_is_a_data_per_constructor
    shape = Fixture::Shape
    assert_equal 12, Fixture.shape_area(shape::Rect.new(w: 3, h: 4))
    assert_equal 0, Fixture.shape_area(shape::Dot.new)
    assert_equal shape::Circle.new(r: 2), Fixture.shape_grow(shape::Circle.new(r: 1))
    assert_equal shape::Circle.new(r: 1), Fixture.shape_grow(shape::Dot.new)
    assert_kind_of shape, shape::Dot.new
    error = assert_raises(ArgumentError) { Fixture.shape_area(:dot) }
    assert_match "arg0 must be a Fixture::Shape, got :dot", error.message
    error = assert_raises(ArgumentError) { shape::Circle.new(r: -1) }
    assert_match "r must be a non-negative Integer (Nat), got -1", error.message
    fake = Class.new { include Fixture::Shape }.new
    error = assert_raises(ArgumentError) { Fixture.shape_area(fake) }
    assert_match "is not a constructor of Shape", error.message
    case Fixture.shape_grow(shape::Rect.new(w: 1, h: 2))
    in Fixture::Shape::Rect(w:, h:) then assert_equal [2, 3], [w, h]
    end
  end

  def test_recursive_inductive_round_trips
    tree = Fixture::Tree
    leaf = tree::Leaf.new
    one = Fixture.tree_insert(leaf, 5)
    assert_equal tree::Node.new(l: leaf, v: 5, r: leaf), one
    assert_equal 9, Fixture.tree_sum(Fixture.tree_insert(Fixture.tree_insert(one, 1), 3))
    expr = Fixture::Variants::Expr
    e = expr::Add.new(arg0: expr::Num.new(arg0: 2), arg1: expr::Neg.new(e: expr::Num.new(arg0: 5)))
    assert_equal(-3, Fixture.variants_expr_eval(e))
    assert_equal expr::Add.new(arg0: e, arg1: e), Fixture.variants_expr_double(e)
    assert_equal 6, Fixture.variants_expr_eval(expr::Sum.new(terms: [expr::Num.new(arg0: 1), expr::Num.new(arg0: 5)]))
    error = assert_raises(ArgumentError) { expr::Neg.new(e: 1) }
    assert_match "e must be a Fixture::Variants::Expr, got 1", error.message
  end

  def test_extended_structure_takes_its_parent_fields
    staff = Fixture::Staff
    ann = staff::Employee.new(name: "ann", salary: 1000)
    assert_equal 7, ann.tag
    assert_equal ann.with(salary: 1150), Fixture.staff_employee_raise(ann, 15)
    boss = Fixture.staff_employee_promote(ann)
    assert_equal staff::Manager.new(name: "ann", tag: 7, salary: 1000, reports: ["ann"], level: 2), boss
    assert_equal ann, Fixture.staff_manager_demote(boss)
    assert_equal staff::Counted.new(n: 2, label: "c"), Fixture.staff_counted_bump(staff::Counted.new(n: 1, label: "c"))
    assert_includes assert_raises(ArgumentError) { staff::Counted.new(n: 0, label: "c") }.message, "Positive must satisfy n > 0"
    assert_includes assert_raises(ArgumentError) { staff::Employee.new(name: 1, salary: 1) }.message, "name must be a valid UTF-8 String"
    assert_equal 3, Fixture.staff_bounded_room(staff::Bounded.new(n: 2, cap: 5))
    assert_includes assert_raises(ArgumentError) { staff::Bounded.new(n: 6, cap: 5) }.message, "Bounded must satisfy n ≤ cap"
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_includes rbs, "| (name: String, ?tag: Integer, salary: Integer, ?reports: Array[String], level: Integer) -> instance"
  end

  def test_inductive_with_one_constructor_keeps_its_module
    rose = Fixture::Variants::Rose
    tree = rose::Node.new(label: "a", kids: [Fixture.variants_rose_leaf("b"), rose::Node.new(label: "c", kids: [])])
    assert_equal %w[a b c], Fixture.variants_rose_labels(tree)
    assert_kind_of rose, tree
    wrap = Fixture::Variants::Wrap
    assert_equal wrap::Mk.new(n: 5), Fixture.variants_wrap_bump(wrap::Mk.new(n: 4))
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_includes rbs, "def self.variants_rose_labels: (Variants::Rose arg0) -> Array[String]"
    assert_includes rbs, "attr_reader kids: Array[Variants::Rose]"
  end

  def test_inductive_with_scalar_and_optional_fields
    event = Fixture::Variants::Event
    assert_equal "key 65 false", Fixture.variants_event_describe(event::Key.new(code: 65, shift: false))
    assert_equal "text hi 0", Fixture.variants_event_describe(event::Text.new(s: "hi", at_: nil))
    assert_equal "quit", Fixture.variants_event_describe(event::Quit.new)
    assert_equal event::Key.new(code: 65, shift: true), Fixture.variants_event_upper(event::Key.new(code: 65, shift: false))
    assert_equal event::Text.new(s: "a", at_: 3), Fixture.variants_event_upper(event::Text.new(s: "a", at_: 3))
    assert_equal 1, Fixture.variants_first_quit([event::Key.new(code: 1, shift: true), event::Quit.new])
    log = Fixture::Variants::Log.new(last: event::Quit.new, shapes: [Fixture::Shape::Rect.new(w: 2, h: 2)])
    assert_equal 4, Fixture.variants_log_area(log)
  end

  def test_except_returns_the_value_or_raises
    assert_equal 42, Fixture.errors_parse("42")
    error = assert_raises(Fixture::Lydite::Error) { Fixture.errors_parse("4x") }
    assert_equal "not a number: 4x", error.message
    assert_equal "not a number: 4x", error.value
    assert_kind_of StandardError, error
    assert_equal 6, Fixture.errors_sum_all(%w[1 2 3])
    assert_raises(Fixture::Lydite::Error) { Fixture.errors_sum_all(%w[1 x 3]) }
  end

  def test_except_error_can_be_any_public_type
    problem = Fixture::Errors::Problem
    assert_equal "abc", Fixture.errors_checked("abc")
    assert_equal problem::Empty.new, assert_raises(Fixture::Lydite::Error) { Fixture.errors_checked("") }.value
    error = assert_raises(Fixture::Lydite::Error) { Fixture.errors_checked("abcd") }
    assert_equal problem::TooLong.new(max: 3), error.value
    assert_equal error.value.inspect, error.message
    assert_equal "abcd", Fixture.errors_checked("abcd", 4)
    assert_equal 3, Fixture.errors_half(6)
    assert_nil Fixture.errors_half(0)
    assert_equal 7, assert_raises(Fixture::Lydite::Error) { Fixture.errors_half(7) }.value
    assert_equal true, Fixture.errors_flag(true)
    assert_equal false, assert_raises(Fixture::Lydite::Error) { Fixture.errors_flag(false) }.value
  end

  def test_unit_is_nil
    assert_nil Fixture.errors_validate(3)
    error = assert_raises(Fixture::Lydite::Error) { Fixture.errors_validate(4) }
    assert_equal "too big: 4", error.value
    assert_nil Fixture.errors_nothing(nil)
    assert_equal [[nil, nil], 2], Fixture.errors_units(2)
    assert_equal [[nil], 1], Fixture.errors_units(1, nil)
    error = assert_raises(ArgumentError) { Fixture.errors_nothing(0) }
    assert_match "arg0 must be nil (Unit), got 0", error.message
    marked = Fixture::Errors::Marked
    assert_equal marked.new(n: 1, u: nil), Fixture.errors_marked_check(marked.new(n: 2, u: nil))
    assert_nil assert_raises(Fixture::Lydite::Error) { Fixture.errors_marked_check(marked.new(n: 0, u: nil)) }.value
    assert_nil Fixture.errors_must_be_small(3)
    assert_raises(Fixture::Lydite::Panic) { Fixture.errors_must_be_small(4) }
    refute_respond_to Fixture, :errors_maybe_unit
  end

  def test_abbreviations_are_seen_through
    assert_equal 8, Fixture.aliases_next(7)
    assert_equal "a, b", Fixture.aliases_join(%w[a b], ", ")
    assert_equal "b", Fixture.aliases_find([[1, "a"], [2, "b"]], 2)
    assert_nil Fixture.aliases_find([[1, "a"]], 3)
    assert_equal 42, Fixture.aliases_parse("42")
    assert_equal "not an id", assert_raises(Fixture::Lydite::Error) { Fixture.aliases_parse("x") }.value
    user = Fixture::Aliases::User.new(id: 1, names: ["a"])
    assert_equal user.with(names: %w[b a]), Fixture.aliases_rename(user, "b")
    assert_equal user, assert_raises(Fixture::Lydite::Error) { Fixture.aliases_rename(user, "") }.value
    assert_equal user, Fixture.aliases_build(1, ["a"])
    assert_equal "no names", assert_raises(Fixture::Lydite::Error) { Fixture.aliases_build(1, []) }.value
    refute_respond_to Fixture, :aliases_hidden
  end

  def test_float_is_a_ruby_float
    assert_equal 0.625, Fixture.floats_arith(1.5, 2.0)
    assert_equal "1.500000", Fixture.floats_show_(1.5)
    assert_predicate Fixture.floats_arith(0.0, 0.0), :nan?
    assert_equal Float::INFINITY, Fixture.floats_scale(1.0, 5000)
    assert_equal [0.5, 4], Fixture.floats_split(8.0)
    assert_equal 3.0, Fixture.floats_mean([1.5, 2.5, 5.0])
    assert_nil Fixture.floats_mean([])
    assert_equal 0.5, Fixture.floats_halve(1.0)
    assert_equal "nan", assert_raises(Fixture::Lydite::Error) { Fixture.floats_halve(Float::NAN) }.value
    error = assert_raises(ArgumentError) { Fixture.floats_arith(1, 2.0) }
    assert_match "a must be a Float, got 1", error.message
  end

  def test_bitvec_is_a_width_checked_integer
    assert_equal [0, 6, 4], [Fixture.bit_vecs_bump(251), Fixture.bit_vecs_bump(1), Fixture.bit_vecs_bump(2, 2)]
    assert_equal 2**127, Fixture.bit_vecs_wide(2**127)
    assert_equal 0, Fixture.bit_vecs_empty(0)
    { -> { Fixture.bit_vecs_bump(256) } => "x must be an Integer in 0...2**8 (BitVec 8), got 256",
      -> { Fixture.bit_vecs_bump(-1) } => "x must be an Integer in 0...2**8 (BitVec 8), got -1",
      -> { Fixture.bit_vecs_wide(2**128) } => "x must be an Integer in 0...2**128 (BitVec 128), got #{2**128}",
      -> { Fixture.bit_vecs_empty(1) } => "x must be an Integer in 0...2**0 (BitVec 0), got 1" }.each do |call, message|
      assert_equal message, assert_raises(ArgumentError, &call).message
    end
    assert_match "def self.bit_vecs_bump: (Integer x, ?Integer by_) -> Integer", File.read(File.join(OUT_DIR, "fixture.rbs"))
  end

  def test_parameter_names_stay_distinct_after_renaming
    assert_equal [123, 456], [Fixture.params_price(1, 2, 3), Fixture.params_kinds(4, 5, 6)]
    sig = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_includes sig, "def self.params_price: (Integer arg2, Integer user_id, Integer user_id_1) -> Integer"
    assert_includes sig, "def self.params_kinds: (Integer class_, Integer class__1, Integer class_1) -> Integer"
    assert_equal 1234, Fixture.params_numbered(1, 2, 3, 4)
    assert_includes sig, "def self.params_numbered: (Integer _1_, Integer _1__1, Integer _9_, Integer _10) -> Integer"
    assert_equal "user_id_1 must be a non-negative Integer (Nat), got -1", assert_raises(ArgumentError) { Fixture.params_price(1, 2, -1) }.message
  end

  def test_imported_types_nest_under_the_compiled_module
    money = Fixture::Shared::Money
    assert_equal money.new(cents: 5), Fixture.imports_add(money.new(cents: 2), money.new(cents: 3))
    assert_equal ["a", ""], [Fixture.imports_name(Fixture::Shared::Tag::Label.new(s: "a")), Fixture.imports_name(Fixture::Shared::Tag::Blank.new)]
    assert_equal [Fixture::Shared::Tag::Label.new(s: "x"), Fixture::Shared::Tag::Blank.new], Fixture.imports_tags(["x", ""])
    assert_equal 3, Fixture.imports_step(Fixture::Shared::Pos.new(n: 2)).n
    assert_raises(ArgumentError) { Fixture::Shared::Pos.new(n: 0) }
    assert_raises(ArgumentError) { Fixture.imports_add(1, money.new(cents: 3)) }
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_match "def self.imports_add: (Shared::Money a, Shared::Money b) -> Shared::Money", rbs
  end

  def test_string_slice_crosses_as_the_text_it_covers
    assert_equal "héllo", Fixture.slices_trimmed("  héllo \n")
    assert_equal ["a", "bé", "", "c"], Fixture.slices_parts("a bé  c")
    assert_equal 5, Fixture.slices_size("héllo")
    assert_equal ["llo", ""], [Fixture.slices_drop_two("héllo"), Fixture.slices_drop_two("é")]
    assert_equal ["c", nil], [Fixture.slices_after_prefix("abc", "ab"), Fixture.slices_after_prefix("abc", "b")]
    text = Fixture.slices_trimmed(" x ")
    assert_equal Encoding::UTF_8, text.encoding
    refute text.frozen?
    error = assert_raises(ArgumentError) { Fixture.slices_size(:x) }
    assert_match "s must be a valid UTF-8 String, got :x", error.message
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_match "def self.slices_trimmed: (String s) -> String", rbs
    assert_match "def self.slices_after_prefix: (String s, String p) -> String?", rbs
  end

  def test_hash_set_is_a_copied_set
    assert_equal 3, Fixture.sets_size(Set[1, 2, 3])
    names = Set["a"]
    assert_equal Set["a", "b"], Fixture.sets_add(names, "b")
    assert_equal Set["a"], names
    assert_equal Set[1, -2], Fixture.sets_of_list([1, -2, 1])
    assert_equal [false, true], [Fixture.sets_has(nil, 1), Fixture.sets_has(Set[1], 1)]
    word = +"x"
    tags = Fixture::Sets::Tags.new(names: Set[word])
    word << "y"
    assert_equal [Set["x"], true, 1], [tags.names, tags.names.frozen?, Fixture.sets_tags_count(tags)]
    assert_equal 3, Fixture.sets_nested([Set[1, 2], Set[3]])
    { -> { Fixture.sets_size([1]) } => "s must be a Set, got [1]",
      -> { Fixture.sets_size(Set[-1]) } => "s element must be a non-negative Integer (Nat), got -1",
      -> { Fixture.sets_nested([Set[1], [2]]) } => "ss[1] must be a Set, got [2]" }.each do |call, message|
      assert_equal message, assert_raises(ArgumentError, &call).message
    end
    twice = Set.new.compare_by_identity.tap { |t| t << +"x" << +"x" }
    set_dup = "Set has elements that are distinct in Ruby but equal in Lean"
    assert_equal set_dup, assert_raises(ArgumentError) { Fixture.sets_add(twice, "y") }.message
    assert_equal set_dup, assert_raises(ArgumentError) { Fixture::Sets::Tags.new(names: twice) }.message
    assert_match "def self.sets_add: (::Set[String] s, String x) -> ::Set[String]", File.read(File.join(OUT_DIR, "fixture.rbs"))
  end

  def test_fin_bound_by_a_parameter_is_checked_against_it
    assert_equal "b", Fixture.fins_at_(%w[a b], 1)
    assert_equal 6, Fixture.fins_item([5, 6], 1)
    assert_equal 5, Fixture.fins_window(3, 2, 3)
    { -> { Fixture.fins_at_(%w[a b], 2) } => "arguments must satisfy i < xs.size",
      -> { Fixture.fins_at_([], 0) } => "arguments must satisfy i < xs.size",
      -> { Fixture.fins_at_(%w[a], -1) } => "i must be a non-negative Integer (Nat), got -1",
      -> { Fixture.fins_item([5], 1) } => "arguments must satisfy i < xs.length",
      -> { Fixture.fins_window(3, 3, 0) } => "arguments must satisfy i < n",
      -> { Fixture.fins_window(3, 0, 4) } => "arguments must satisfy j < n + 1" }.each do |call, message|
      assert_equal message, assert_raises(ArgumentError, &call).message
    end
    refute_respond_to Fixture, :fins_positive
    assert_equal 1, Fixture.fins_same([4, 5], 1)
    assert_match "def self.fins_at_: (Array[String] xs, Integer i) -> String", File.read(File.join(OUT_DIR, "fixture.rbs"))
  end

  def test_vector_is_a_size_checked_array
    assert_equal 6, Fixture.vectors_sum([1, 2, 3])
    assert_equal [4, 5], Fixture.vectors_make(4)
    names = %w[a b]
    assert_equal %w[a b c], Fixture.vectors_push(names, "c")
    assert_equal %w[a b], names
    assert_equal [2, 1], Fixture.vectors_swap([1, 2])
    assert_equal 4, Fixture.vectors_seg_width(Fixture::Vectors::Seg.new(ends: [-1, 3]))
    assert_equal [7, 5], [Fixture.vectors_first(nil), Fixture.vectors_first([5])]
    assert_equal 14, Fixture.vectors_rows([[1, 2], [3, 4]])
    { -> { Fixture.vectors_sum([1, 2]) } => "v must be an Array of size 3 (Vector), got [1, 2]",
      -> { Fixture.vectors_sum([1, 2, -3]) } => "v[2] must be a non-negative Integer (Nat), got -3",
      -> { Fixture.vectors_first([1, 2]) } => "v must be an Array of size 1 (Vector) or nil, got [1, 2]",
      -> { Fixture.vectors_rows([[1]]) } => "vs[0] must be an Array of size 2 (Vector), got [1]",
      -> { Fixture::Vectors::Seg.new(ends: [1]) } => "ends must be an Array of size 2 (Vector), got [1]" }.each do |call, message|
      assert_equal message, assert_raises(ArgumentError, &call).message
    end
    assert_equal 2, Fixture.vectors_sized(2, [7, 8])
    names = %w[a b]
    assert_equal [%w[b a], %w[a b]], [Fixture.vectors_rev(2, names), names]
    assert_equal [4, 6], Fixture.vectors_zip(2, [1, 2], [3, 4])
    assert_equal [5, 0], Fixture.vectors_grow(1, [5])
    { -> { Fixture.vectors_sized(3, [1]) } => "arguments must satisfy v.size = n",
      -> { Fixture.vectors_zip(2, [1, 2], [3]) } => "arguments must satisfy b.size = n" }.each do |call, message|
      assert_equal message, assert_raises(ArgumentError, &call).message
    end
    assert_equal [0, 2, 0], [Fixture.vectors_maybe(2, nil), Fixture.vectors_maybe(2, [1, 2]), Fixture.vectors_maybe(0, [])]
    assert_equal [0, 3], [Fixture.vectors_maybe_row(2, nil), Fixture.vectors_maybe_row(2, [1, 2])]
    assert_equal [3, 2, 3], [Fixture.vectors_maybe_at(3, nil), Fixture.vectors_maybe_at(3, 2), Fixture.vectors_maybe_at(3)]
    { -> { Fixture.vectors_maybe(2, [1]) } => "arguments must satisfy ∀ (x : Array Nat), x ∈ v → x.size = n",
      -> { Fixture.vectors_maybe_row(1, [1, 2]) } => "arguments must satisfy ∀ (x : Array Nat), x ∈ v → x.size = n",
      -> { Fixture.vectors_maybe_at(3, 3) } => "arguments must satisfy ∀ (x : Nat), x ∈ i → x < n",
      -> { Fixture.vectors_maybe(2, "x") } => "v must be an Array or nil, got \"x\"" }.each do |call, message|
      assert_equal message, assert_raises(ArgumentError, &call).message
    end
    refute_respond_to Fixture, :vectors_all_rows
    assert_match "def self.vectors_maybe: (Integer n, Array[Integer]? v) -> Integer", File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_match "def self.vectors_maybe_at: (Integer n, ?Integer? i) -> Integer", File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_equal [0, 1, 2], Fixture.vectors_indexes(3)
    refute_respond_to Fixture, :vectors_reader
    assert_equal [2, 1], Fixture.vectors_flip(2, [1, 2])
    assert_equal [2, 1], Fixture.vectors_flip_some(2, [1, 2])
    assert_equal [nil, [1, 1]], [Fixture.vectors_ones(0), Fixture.vectors_ones(2)]
    assert_equal [2, 2], Fixture.vectors_twos(2)
    assert_includes assert_raises(ArgumentError) { Fixture.vectors_flip(2, [1]) }.message, "v.size = n"
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_match "def self.vectors_push: (Array[String] v, String s) -> Array[String]", rbs
  end

  def test_fin_is_a_range_checked_integer
    assert_equal 0, Fixture.fins_next(9)
    assert_equal "c", Fixture.fins_pick(%w[a b c], 2)
    assert_equal 0, Fixture.fins_later(23)
    assert_equal 4, Fixture.fins_later(5, 23)
    assert_equal 5, Fixture.fins_computed(5)
    assert_equal 6, Fixture.fins_all([3, 3, 0])
    assert_equal 4, Fixture.fins_last
    slot = Fixture.fins_slot_shift(Fixture::Fins::Slot.new(day: 6, hour: 5))
    assert_equal [0, 4], [slot.day, slot.hour]
    { -> { Fixture.fins_next(10) } => "i must be an Integer in 0...10 (Fin 10), got 10",
      -> { Fixture.fins_next(-1) } => "i must be an Integer in 0...10 (Fin 10), got -1",
      -> { Fixture.fins_next(1.0) } => "i must be an Integer in 0...10 (Fin 10), got 1.0",
      -> { Fixture.fins_later(0, 24) } => "by_ must be an Integer in 0...24 (Fin 24), got 24",
      -> { Fixture.fins_computed(6) } => "i must be an Integer in 0...6 (Fin 6), got 6",
      -> { Fixture.fins_all([0, 4]) } => "is[1] must be an Integer in 0...4 (Fin 4), got 4",
      -> { Fixture.fins_empty(0) } => "i must be an Integer in 0...0 (Fin 0), got 0",
      -> { Fixture::Fins::Slot.new(day: 7, hour: 0) } => "day must be an Integer in 0...7 (Fin 7), got 7" }.each do |call, message|
      assert_match message, assert_raises(ArgumentError, &call).message
    end
  end

  def test_proof_parameter_is_checked_and_left_out
    assert_equal 7, Fixture.proofs_at_idx([5, 6, 7], 2)
    assert_equal 4, Fixture.proofs_span(2, 5, 1)
    assert_equal 3, Fixture.proofs_ratio(7, 2)
    { -> { Fixture.proofs_at_idx([5], 1) } => "arguments must satisfy i < xs.size",
      -> { Fixture.proofs_span(5, 2, 0) } => "arguments must satisfy lo ≤ hi",
      -> { Fixture.proofs_ratio(1, 0) } => "arguments must satisfy b ≠ 0" }.each do |call, message|
      assert_includes assert_raises(ArgumentError, &call).message, message
    end
    assert_equal 0, Fixture.proofs_first_of(3)
    assert_includes assert_raises(ArgumentError) { Fixture.proofs_first_of(0) }.message, "arguments must satisfy n > 0"
    refute_respond_to Fixture, :proofs_no_check
  end

  def test_subtype_condition_is_checked_at_the_entry
    assert_equal 4, Fixture.proofs_pred(5)
    assert_equal "abc!", Fixture.proofs_name("abc")
    assert_equal 3, Fixture.proofs_sorted([1, 2, 9])
    assert_equal 1, Fixture.proofs_mk(0)
    assert_equal 6, Fixture.proofs_total([1, 2], 3)
    assert_equal 3, Fixture.proofs_total([1, 2], nil)
    assert_equal 5, Fixture.proofs_both(2, 3)
    { -> { Fixture.proofs_pred(0) } => "n must satisfy n > 0, got 0",
      -> { Fixture.proofs_pred(-1) } => "n must be a non-negative Integer (Nat), got -1",
      -> { Fixture.proofs_name("") } => 's must satisfy s.length ≤ 3 ∧ s ≠ "", got ""',
      -> { Fixture.proofs_name("abcd") } => "s must satisfy",
      -> { Fixture.proofs_sorted([1]) } => "xs must satisfy xs.size ≥ 2, got [1]",
      -> { Fixture.proofs_total([1, 0], nil) } => "ns[1] must satisfy n > 0, got 0",
      -> { Fixture.proofs_total([], 0) } => "extra must satisfy n > 0, got 0",
      -> { Fixture.proofs_both(1, 0) } => "b must satisfy n > 0, got 0" }.each do |call, message|
      assert_includes assert_raises(ArgumentError, &call).message, message
    end
    stock = Fixture.proofs_stock_take(Fixture::Proofs::Stock.new(item: "x", count: 1, sizes: [4, 0]))
    assert_equal ["x", 2, [0]], [stock.item, stock.count, stock.sizes]
    error = assert_raises(ArgumentError) { Fixture::Proofs::Stock.new(item: "x", count: 0, sizes: []) }
    assert_includes error.message, "count must satisfy n > 0, got 0"
    error = assert_raises(ArgumentError) { Fixture::Proofs::Stock.new(item: "x", count: 1, sizes: [1, 5]) }
    assert_includes error.message, "sizes[1] must satisfy n < 5, got 5"
    xs = [3, 4]
    Fixture.proofs_sorted(xs)
    refute_predicate xs, :frozen?
    refute_respond_to Fixture, :proofs_hidden
    refute_respond_to Fixture, :proofs_undecidable
    refute_respond_to Fixture, :proofs_noncomputable_check
    assert_equal 510510, Fixture.proofs_long(510510)
    error = assert_raises(ArgumentError) { Fixture.proofs_long(7) }
    assert_match(/n must satisfy n > 0 ∧ n < 1000000000000 ∧ .* ∧ n % 17 = 0, got 7\z/, error.message)
  end

  def test_proof_fields_are_conditions_on_new
    assert_equal 3, Fixture.pos_get(Fixture::Pos.new(n: 3))
    assert_equal [:n], Fixture::Pos.members
    assert_match "Pos must satisfy n > 0", assert_raises(ArgumentError) { Fixture::Pos.new(n: 0) }.message
    range = Fixture::Proofs::Range.new(lo: 2, hi: 9, label: "r")
    assert_equal 7, Fixture.proofs_range_width(range)
    assert_equal [4, 4, "r"], Fixture.proofs_range_unit(4).to_h.values
    assert_match "Proofs::Range must satisfy lo ≤ hi", assert_raises(ArgumentError) { range.with(lo: 10) }.message
    error = assert_raises(ArgumentError) { Fixture::Proofs::Range.new(lo: 0, hi: 100, label: "r") }
    assert_match "Proofs::Range must satisfy hi - lo < 100 ∧ label.length < 5", error.message
    assert_raises(ArgumentError) { Fixture::Proofs::Range.new(lo: 0, hi: 1, label: "label") }
    assert_match "lo must be a non-negative Integer", assert_raises(ArgumentError) { Fixture::Proofs::Range.new(lo: -1, hi: 1, label: "r") }.message
    assert_equal 2, Fixture.proofs_token_size(Fixture::Proofs::Token::Word.new(s: "ab"))
    assert_equal 7, Fixture.proofs_token_size(Fixture::Proofs::Token::Num.new(n: 7))
    error = assert_raises(ArgumentError) { Fixture::Proofs::Token::Word.new(s: "") }
    assert_match 'Proofs::Token::Word must satisfy s ≠ ""', error.message
  end

  def test_internal_string_helpers_follow_lean_whitespace
    assert_equal "a\u00a0", Fixture.internals_strings("\t a\u00a0\r\n", "")[4]
    assert_equal ["1.500000some 1.500000", "((some 3), ([], (some (some 1))))"], Fixture.internals_shown(1.5, 3, [])
  end

  def test_parameterized_structure_is_one_class_checked_at_the_entry
    box = Fixture::Generics::Box
    pair = Fixture::Generics::Pair
    assert_equal 4, Fixture.generics_box_get(box.new(val: 3))
    assert_equal box.new(val: "a!"), Fixture.generics_box_wrap("a")
    assert_predicate Fixture.generics_box_wrap("a").val, :frozen?
    assert_equal box.new(val: 5), Fixture.generics_box_map(box.new(val: "héllo"))
    assert_equal [box.new(val: false), box.new(val: 0), box.new(val: 3.0)],
                 Fixture.generics_box_flag(box.new(val: true), box.new(val: 255), box.new(val: 1.5))
    assert_equal box.new(val: box.new(val: 6)), Fixture.generics_box_nested(box.new(val: box.new(val: 3)))
    items = ["a"]
    assert_equal box.new(val: %w[a x]), Fixture.generics_box_items(box.new(val: items))
    assert_equal ["a"], items
    assert_equal pair.new(fst: "s", snd: 1, tags: %w[2 3]), Fixture.generics_pair_swap(pair.new(fst: 1, snd: "s", tags: [2, 3]))
    assert_equal 9, Fixture.generics_pair_all([pair.new(fst: 1, snd: true, tags: [0, 0]), pair.new(fst: 2, snd: false, tags: [])], box.new(val: 4))
    assert_equal 0, Fixture.generics_pair_all([], nil)
    crate = Fixture::Generics::Crate
    assert_equal [1, [], nil], crate.new(item: 3).then { [_1.count, _1.spares, _1.label] }
    assert_equal 3, Fixture.generics_crate_total(crate.new(item: 3))
    assert_equal 14, Fixture.generics_crate_total(crate.new(3, 2, [1], 7))
    tags = ["t"]
    shelf = Fixture::Generics::Shelf.new(name: "s", box: box.new(val: 1), tags: box.new(val: tags))
    tags << 1
    assert_equal ["t"], shelf.tags.val
    assert_predicate shelf.tags.val, :frozen?
    grown = Fixture.generics_shelf_grow(shelf)
    assert_equal [box.new(val: 2), box.new(val: %w[t s])], [grown.box, grown.tags]
    { -> { Fixture.generics_box_get(box.new(val: "x")) } => 'b.val must be a non-negative Integer (Nat), got "x"',
      -> { Fixture.generics_box_get(3) } => "b must be a Fixture::Generics::Box, got 3",
      -> { Fixture.generics_box_flag(box.new(val: true), box.new(val: 256), box.new(val: 1.5)) } => "c.val must be an Integer in 0...2**8 (UInt8), got 256",
      -> { Fixture.generics_box_nested(box.new(val: box.new(val: -1))) } => "b.val.val must be a non-negative Integer (Nat), got -1",
      -> { Fixture.generics_box_nested(box.new(val: 1)) } => "b.val must be a Fixture::Generics::Box, got 1",
      -> { Fixture.generics_pair_swap(pair.new(fst: 1, snd: "s", tags: [2, "3"])) } => 'p.tags[1] must be a non-negative Integer (Nat), got "3"',
      -> { Fixture.generics_pair_all([pair.new(fst: 1, snd: 1, tags: [])], nil) } => "ps[0].snd must be true or false (Bool), got 1",
      -> { Fixture.generics_pair_all([], box.new(val: nil)) } => "extra.val must be a non-negative Integer (Nat), got nil",
      -> { Fixture::Generics::Shelf.new(name: "s", box: box.new(val: "1"), tags: box.new(val: [])) } => 'box.val must be a non-negative Integer (Nat), got "1"' }.each do |call, message|
      assert_includes assert_raises(ArgumentError, &call).message, message
    end
  end

  def test_parameterized_inductive_is_one_module_checked_at_the_entry
    tree, leaf, node = Fixture::Generics::Tree, Fixture::Generics::Tree::Leaf.new, Fixture::Generics::Tree::Node
    built = Fixture.generics_tree_build([3, 1, 2])
    assert_kind_of tree, built
    assert_equal node.new(l: node.new(leaf, 1, node.new(leaf, 2, leaf)), v: 3, r: leaf), built
    assert_equal [1, 2, 3, 9], Fixture.generics_tree_items(Fixture.generics_tree_insert(built, 9))
    shouted = Fixture.generics_tree_shout(node.new(leaf, "a", leaf))
    assert_equal node.new(leaf, "a!", leaf), shouted
    assert_predicate shouted.v, :frozen?
    assert_equal 6, Fixture.generics_tree_nested(node.new(leaf, built, leaf))
    assert_equal [[255], [1.5], [true]], Fixture.generics_tree_bytes(node.new(leaf, 255, leaf), node.new(leaf, 1.5, leaf), node.new(leaf, true, leaf))
    rose = Fixture::Generics::Rose::Node
    assert_equal 10, Fixture.generics_rose_sum(rose.new(1, [rose.new(2, []), rose.new(3, [rose.new(4, [])])]))
    assert_equal rose.new("A", [rose.new("B", [])]), Fixture.generics_rose_upper(rose.new("a", [rose.new("b", [])]))
    outcome = Fixture::Generics::Outcome
    assert_equal [outcome::Good.new(2), outcome::Bad.new("5 is odd")], [Fixture.generics_half(4), Fixture.generics_half(5)]
    assert_equal [3, 7, 0], [outcome::Bad.new(built), outcome::Good.new(Fixture::Generics::Box.new(7)), outcome::Good.new(nil)].map { Fixture.generics_outcome_count(_1) }
    mixed = Fixture::Generics::Mixed
    assert_equal [mixed::Only.new(3), mixed::Full.new(3.0, 8, 1)], [mixed::Only.new(2), mixed::Full.new(1.5, 7, true)].map { Fixture.generics_mixed_next(_1) }
    assert_equal Fixture::Generics::Phantom::B.new, Fixture.generics_phantom_flip(Fixture::Generics::Phantom::A.new)
    assert_equal Fixture::Generics::Wrapped::Mk.new("3"), Fixture.generics_wrapped_show(Fixture::Generics::Wrapped::Mk.new(3))
    fake = Class.new { include tree }.new
    { -> { Fixture.generics_tree_items(3) } => "t must be a Fixture::Generics::Tree, got 3",
      -> { Fixture.generics_tree_items(fake) } => "t must be a Fixture::Generics::Tree, got #<",
      -> { Fixture.generics_tree_items(node.new(leaf, 1, nil)) } => "t.r must be a Fixture::Generics::Tree, got nil",
      -> { Fixture.generics_tree_items(node.new(leaf, 1, node.new(leaf, -1, leaf))) } => "t.r.v must be a non-negative Integer (Nat), got -1",
      -> { Fixture.generics_tree_insert(node.new(leaf, "a", leaf), 1) } => 't.v must be a non-negative Integer (Nat), got "a"',
      -> { Fixture.generics_tree_nested(node.new(leaf, node.new(leaf, "a", leaf), leaf)) } => 't.v.v must be a non-negative Integer (Nat), got "a"',
      -> { Fixture.generics_rose_sum(rose.new(1, [rose.new(2, []), rose.new("x", [])])) } => 'arg0.kids[1].v must be a non-negative Integer (Nat), got "x"' }.each do |call, message|
      assert_includes assert_raises(ArgumentError, &call).message, message
    end
  end

  def test_mutual_parameterized_inductives
    expr, arg = Fixture::Generics::Expr, Fixture::Generics::Arg
    call = expr::Call.new([arg::Named.new("ab", expr::Scale.new([3, expr::Lit.new(4)])), arg::Pos.new(expr::Opt.new(expr::Lit.new(1)))])
    assert_equal 15, Fixture.generics_expr_eval(call)
    assert_equal 17, Fixture.generics_arg_eval(arg::Named.new("xy", call))
    assert_equal arg::Named.new("s", expr::Call.new([arg::Pos.new(expr::Scale.new(["s", expr::Lit.new("x")])), arg::Pos.new(expr::Opt.new(nil))])),
                 Fixture.generics_arg_sample("s")
    error = assert_raises(ArgumentError) { Fixture.generics_expr_eval(expr::Call.new([arg::Named.new("a", expr::Scale.new([3, expr::Lit.new(-4)]))])) }
    assert_includes error.message, "arg0.args[0].e.p[1].a must be a non-negative Integer (Nat), got -4"
  end

  def test_checked_structure_keeps_frozen_copies_of_a_parameterized_inductive
    leaf, node = Fixture::Generics::Tree::Leaf.new, Fixture::Generics::Tree::Node
    name, bed = +"oak", [1]
    garden = Fixture::Generics::Garden.new(name: "g", tree: node.new(leaf, name, leaf), beds: node.new(leaf, bed, leaf))
    name << 0xff
    bed << -1
    assert_equal ["oak", [1]], [garden.tree.v, garden.beds.v]
    assert_predicate garden.tree.v, :frozen?
    assert_predicate garden.beds.v, :frozen?
    assert_equal node.new(garden.tree, "g", leaf), Fixture.generics_garden_grow(garden).tree
    error = assert_raises(ArgumentError) { Fixture::Generics::Garden.new(name: "g", tree: leaf, beds: node.new(leaf, [-1], leaf)) }
    assert_includes error.message, "beds.v[0] must be a non-negative Integer (Nat), got -1"
  end

  def test_deep_parameterized_inductive_keeps_its_error_label_short
    leaf, node = Fixture::Generics::Tree::Leaf.new, Fixture::Generics::Tree::Node
    chain = 500.times.inject(node.new(leaf, -1, leaf)) { |r, i| node.new(leaf, i, r) }
    message = assert_raises(ArgumentError) { Fixture.generics_tree_items(chain) }.message
    assert_match(/\At(\.r)+\.\.\..*\.v must be a non-negative Integer/, message)
    assert_operator message.size, :<, 200
  end

  def test_byte_array_is_a_binary_string
    bin = "\xFF\x00".b
    joined = Fixture.bytes_join(bin, "é")
    assert_equal "\xFF\x00\xC3\xA9\x00".b, joined
    assert_equal Encoding::BINARY, joined.encoding
    refute_predicate joined, :frozen?
    assert_equal "\xFF\x00".b, bin
    assert_equal 2, Fixture.bytes_size("é")
    assert_equal "h\xC3\xA9!".b, Fixture.bytes_utf8("hé", "!")
    assert_equal "a".b, Fixture.bytes_utf8("a", nil)
    assert_equal ["ab".b, "c".b], Fixture.bytes_chunks("abc")
    assert_equal ["abc".b, "".b], Fixture.bytes_chunks("abc", 5)
    body = +"ab"
    packet = Fixture::Bytes::Packet.new(id: 99, body: body)
    body << "z"
    assert_equal "ab".b, packet.body
    assert_predicate packet.body, :frozen?
    assert_equal "abc".b, Fixture.bytes_packet_grow(packet).body
    assert_equal 12, Fixture.bytes_byte_at([5, 6], 1)
    assert_equal "index 2 outside of byte array bounds: 2", assert_raises(IndexError) { Fixture.bytes_byte_at([5, 6], 2) }.message
    assert_raises(IndexError) { Fixture.bytes_byte_at([5, 6], 2**70) }
    assert_equal [[3], [], [3]], Fixture.bytes_slice([1, 2], [3], 2**70, 0, 1)
    assert_equal [[1, 2], [1, 2, 3], [3]], Fixture.bytes_slice([1, 2], [3], 0, 0, 2**70)
    assert_equal [[3, 2], [2, 3], [3]], Fixture.bytes_slice([1, 2], [3], 1, 2**70, 2**70)
    assert_includes assert_raises(ArgumentError) { Fixture.bytes_size(1) }.message, "a must be a String (ByteArray), got 1"
    assert_includes assert_raises(ArgumentError) { Fixture::Bytes::Packet.new(id: 1, body: nil) }.message, "body must be a String (ByteArray), got nil"
    assert_includes File.read(File.join(OUT_DIR, "fixture.rbs")), "def self.bytes_join: (String a, String b) -> String"
  end

  def test_initialize_declarations_run_on_first_use
    assert_equal 8, Fixture.init_use_counter(3)
    assert_equal [0, 2, 4, 6, 8], Fixture.init_table
    assert_equal [1, 2], [Fixture.init_bump, Fixture.init_bump].map { |n| n - 5 }
    assert_equal "ok3", Fixture.init_use_mode(3)
    script = "begin; Fixture.init_use_mode(1); rescue IOError => e; puts e.message; end; puts Fixture.init_use_counter(1)"
    out, = Open3.capture2e({ "LYDITE_FIXTURE_FAIL" => "1" }, RbConfig.ruby, "-r", File.join(OUT_DIR, "fixture.rb"), "-e", script)
    assert_equal "no config\n6\n", out
  end

  def test_interrupted_thunk_raises_again_instead_of_rerunning
    require "timeout"
    assert_raises(Timeout::Error) { Timeout.timeout(0.05) { Fixture.init_brittle(nil) } }
    assert_match "interrupted earlier by Timeout::ExitException", assert_raises(RuntimeError) { Fixture.init_brittle(nil) }.message
  end

  def test_initializer_runs_once_across_threads
    assert_equal [1] * 8, Array.new(8) { Thread.new { Fixture.init_use_slow(0) } }.map(&:value)
    assert_equal [[0, 1, 2, 3, 4, 1, 499999500000 % 7]] * 4, Array.new(4) { Thread.new { Fixture.init_forced(nil) } }.map(&:value)
    assert_equal [false, 0], Fixture.init_use_off(0)
    assert_equal [false, 0], Fixture.init_use_off(0)
    assert_equal 11, Fixture.init_run_count
  end

  def test_random_numbers
    rolls = Array.new(500) { Fixture.init_roll(3, 9) }
    assert_equal [3, 9], rolls.minmax
    assert_equal [25, 56, 82, 80, 77, 44, 38, 77], Fixture.init_seeded(42, 8)
  end

  def test_tasks_run_where_they_are_spawned
    assert_output("job 0\njob 1\njob 2\n") { assert_equal [0, 10, 20], Fixture.tasks_jobs(3) }
    assert_equal "error boom", Fixture.tasks_failing
    assert_equal 12, Fixture.tasks_mapped(4)
  end

  def test_maps_are_hashes
    assert_equal({ "a" => 1, "b" => 3, "c" => 1 }, Fixture.hashes_count(%w[b a b c b]))
    assert_equal 7, Fixture.hashes_total({ "a" => 2, "b" => 5 })
    given = { "a" => 1 }
    assert_equal [{ "a" => 2 }, { "a" => 1 }, { "z" => 1 }], [Fixture.hashes_bump(given, "a"), given, Fixture.hashes_bump({}, "z")]
    assert_equal [[-3, []], [0, ["zero"]], [5, ["five"]]], Fixture.hashes_sorted({ 5 => ["five"], -3 => [] }).to_a
    pt = Fixture::Hashes::Pt
    assert_equal({ pt.new(x: 1, y: 1) => true, pt.new(x: 1, y: 2) => false }, Fixture.hashes_grid([pt.new(x: 1, y: 1), pt.new(x: 1, y: 2)]))
    assert_equal [{ 1 => "one" }, nil], [Fixture.hashes_nested({ "a" => { 1 => "one" } }), Fixture.hashes_nested({})]
    stock = { "k" => 2 }
    inv = Fixture::Hashes::Inv.new(stock:, name: "n")
    stock["later"] = 1
    assert_equal({ "k" => 2, "q" => 1 }, Fixture.hashes_inv_add(inv, "q").stock)
    assert_predicate inv.stock, :frozen?
    assert_equal 4, Fixture.hashes_lookup(Fixture::Hashes::Index.new(entries: { "a" => 4 }), "a")
    assert_equal 'i.entries["a"] must be a non-negative Integer (Nat), got -1', assert_raises(ArgumentError) { Fixture.hashes_lookup(Fixture::Hashes::Index.new(entries: { "a" => -1 }), "a") }.message
    assert_raises(RangeError) { Fixture.hashes_zeros(1) }
    { [[1]] => "m must be a Hash, got [1]", [{ 1 => 2 }] => "m key must be a valid UTF-8 String, got 1",
      [{ "a" => -1 }] => 'm["a"] must be a non-negative Integer (Nat), got -1' }.each do |args, message|
      assert_equal message, assert_raises(ArgumentError) { Fixture.hashes_total(*args) }.message
    end
    assert_equal 'm["a"][1] must be a valid UTF-8 String, got 2', assert_raises(ArgumentError) { Fixture.hashes_nested({ "a" => { 1 => 2 } }) }.message
    assert_equal "stock key must be a valid UTF-8 String, got :a", assert_raises(ArgumentError) { Fixture::Hashes::Inv.new(stock: { a: 1 }, name: "") }.message
    twice = {}.compare_by_identity.tap { |h| h[+"tea"] = 2; h[+"tea"] = 5 }
    hash_dup = "Hash has keys that are distinct in Ruby but equal in Lean"
    assert_equal hash_dup, assert_raises(ArgumentError) { Fixture.hashes_total(twice) }.message
    assert_equal hash_dup, assert_raises(ArgumentError) { Fixture::Hashes::Inv.new(stock: twice, name: "x") }.message
    assert_equal hash_dup, assert_raises(ArgumentError) { Fixture.hashes_digits({ 3 => "a", 13 => "b" }) }.message
    assert_equal 2, Fixture.hashes_digits({ 3 => "a", 4 => "b" })
    shadow = Fixture::Hashes::Shadow
    assert_equal 3, Fixture.hashes_shadow_size(shadow.new(h: { "a" => 1 }, m: { "b" => 2 }, c: Set["c"]))
    twice_set = Set.new.compare_by_identity.tap { |t| t << +"x" << +"x" }
    [{ h: twice, m: {}, c: Set[] }, { h: {}, m: twice, c: Set[] }, { h: {}, m: {}, c: twice_set }].each do |fields|
      assert_raises(ArgumentError) { shadow.new(**fields) }
    end
    assert_includes File.read(File.join(OUT_DIR, "fixture.rbs")), "attr_reader entries: Hash[String, A]"
    assert_includes File.read(File.join(OUT_DIR, "fixture.rbs")), "def self.hashes_nested: (Hash[String, Hash[Integer, String]] m) -> Hash[Integer, String]?"
  end

  def test_map_with_its_own_hash_is_built_with_it
    assert_equal "a", Fixture.hashes_by_last({ 13 => "a", 4 => "b" }, 23)
    assert_nil Fixture.hashes_by_last({ 13 => "a" }, 5)
    error = assert_raises(ArgumentError) { Fixture.hashes_by_last({ 13 => "a", 23 => "b" }, 3) }
    assert_equal "Hash has keys that are distinct in Ruby but equal in Lean", error.message
  end

  # Not `==`: it ignores the order, and Lean code can see it.
  def test_maps_and_sets_keep_leans_order_through_ruby
    [1, 6, 7, 12, 13, 200].each do |n|
      words = Array.new(n) { "w#{_1 * 7}" }
      counts = Fixture.hashes_count(words)
      assert_equal counts.keys, Fixture.hashes_bump(counts, words.first).keys
      set = words.reduce(Set.new) { |s, w| Fixture.sets_add(s, w) }
      assert_equal set.to_a, Fixture.sets_add(set, words.first).to_a
      ints = Fixture.sets_of_list(Array.new(n) { _1 * 7 })
      assert_equal ints.to_a, Fixture.sets_same(ints).to_a
    end
  end

  def test_io_function_runs_when_called_and_raises_on_failure
    assert_output("hello wörld\n") { assert_nil Fixture.effects_hello("wörld") }
    assert_output("0 1 2 ", "done\n") { assert_equal 3, Fixture.effects_count(3) }
    assert_equal 2, Fixture.effects_checked(2)
    assert_output("caught one\n") { assert_equal 100, Fixture.effects_checked(1) }
    assert_equal "zero", assert_raises(IOError) { Fixture.effects_checked(0) }.message
    assert_equal [0, 1, 2, 0, 1, 2, 99], Fixture.effects_counter(3)
    assert_equal true, Fixture.effects_elapsed
    assert_equal 42, Fixture.effects_parse("42")
    error = assert_raises(Fixture::Lydite::Error) { Fixture.effects_parse("x") }
    assert_equal "not a number: x", error.value
    assert_equal 8, Fixture.effects_via_alias(7)
    assert_output("a\n") { assert_equal Fixture::Effects::Report.new(lines: 1, ok: true), Fixture.effects_report(["a"], true) }
    assert_output("") { assert_equal 2, Fixture.effects_report(%w[a b]).lines }
    assert_equal [255, 0], capture_io { Fixture.effects_bytes("\xFF\x00".b) }.first.bytes
    stdin = $stdin
    $stdin = StringIO.new("héllo\nrest\n")
    assert_equal ["HéLLO", ""], [Fixture.effects_echo, ($stdin.read; Fixture.effects_echo)]
    $stdin = StringIO.new("b\xFF\n")
    assert_equal "invalid UTF-8 encoding", assert_raises(IOError) { Fixture.effects_echo }.message
    assert_equal Fixture::Effects::IOError.new(code: 3), Fixture.effects_missing(3)
    assert_match "no such file or directory", assert_raises(::IOError) { Fixture.effects_missing(0) }.message
  ensure
    $stdin = stdin if stdin
  end

  def test_types_declared_outside_the_module_namespace_nest_under_the_module
    receipt, status = Fixture.pay(Fixture::Receipt.new(total: 5, note: "x"), :draft)
    assert_equal [Fixture::Receipt.new(total: 5, note: "x paid"), :paid], [receipt, status]
    assert_raises(ArgumentError) { Fixture.pay(Fixture::Receipt.new(total: 5, note: "x"), :open) }
  end

  def test_class_with_a_namespace_below_it_loads_before_that_namespace
    assert_equal 3, Fixture.settle(Fixture::Wallet.new(coins: 5), Fixture::Wallet::Billing::Invoice.new(due: 2))
  end

  def test_rarely_used_runtime_calls
    assert_output("", "n = 4\n") { assert_equal 5, Fixture.coverage_traced(4) }
    assert_equal [5, "IO.TaskState.finished"], Fixture.coverage_tasks(5)
    assert_equal true, Fixture.coverage_pid
    Dir.mktmpdir do |dir|
      path = File.join(dir, "a.txt")
      File.write(path, "")
      assert_equal ["bye", false], Fixture.coverage_handles(path)
      assert_equal [File.realpath(path), true, true], Fixture.coverage_paths(path)
      sub = File.join(dir, "sub")
      Dir.mkdir(sub)
      assert_match "directory not empty", assert_raises(IOError) { Fixture.coverage_not_empty(sub) }.message
    end
  end

  def test_stream_read_and_tty
    stdin = $stdin
    $stdin = StringIO.new("héllo")
    assert_equal [$stdout.tty?, "hé"], Fixture.coverage_streams
  ensure
    $stdin = stdin if stdin
  end

  def test_files_and_environment
    Dir.mktmpdir do |dir|
      path = File.join(dir, "a.txt")
      assert_equal "héllo\n", Fixture.files_round_trip(path, "héllo\n")
      assert_equal "héllo\n", File.read(path, encoding: "UTF-8")
      assert_equal %w[héllo more], Fixture.files_append(path, "more")
      assert_equal [true, false, 12], Fixture.files_info(path)
      assert_equal [true, true], Fixture.files_info(dir).first(2)
      assert_equal [false, false, 0], Fixture.files_info(File.join(dir, "none"))
      missing = File.join(dir, "none.txt")
      assert_equal "no such file or directory (error code: 2)\n  file: #{missing}", assert_raises(IOError) { Fixture.files_read(missing) }.message
      assert_equal "missing #{missing}", Fixture.files_read_or(missing)
      assert_match "inappropriate type", assert_raises(IOError) { Fixture.files_read_or(dir) }.message
      File.binwrite(path, "\xFF")
      assert_raises(IOError) { Fixture.files_read(path) }
      assert_equal "\x00\xFF\n".b, Fixture.files_binary(path, "\x00\xFF\n".b)
      fresh = File.join(dir, "new.txt")
      assert_nil Fixture.files_create(fresh)
      assert_equal "new", File.read(fresh)
      assert_match(/\Aalready exists \(error code: \d+, file exists\)\n  file: /, assert_raises(IOError) { Fixture.files_create(fresh) }.message)
      assert_equal %w[a.txt c.txt false], Fixture.files_tree(File.join(dir, "sub"))
      assert_equal "caught: not opened for reading", Fixture.files_misuse(path)
    end
    assert_equal ENV["PATH"], Fixture.files_env("PATH")
    assert_nil Fixture.files_env("LYDITE_NOT_SET")
    assert_equal Dir.pwd, Fixture.files_cwd
    assert_equal "a/b", Fixture.files_joined("a", "b")
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    assert_nil Fixture.files_nap(20)
    assert_operator Process.clock_gettime(Process::CLOCK_MONOTONIC) - started, :>=, 0.02
    assert_equal [2, 3, 4], [Fixture.sleep(1), Fixture.exit(1), Fixture.format(1)]
    stdout = $stdout
    $stdout = StringIO.new.tap(&:close)
    said = Fixture.files_say("x")
    $stdout = stdout
    assert_equal "caught: not opened for writing", said
    out, status = Open3.capture2e("ruby", "-r", File.join(OUT_DIR, "fixture.rb"), "-e", "Fixture.files_quit(3)")
    assert_equal ["", 3], [out, status.exitstatus]
  ensure
    $stdout = stdout if stdout
  end

  def test_a_condition_too_deep_for_the_stack_raises_stack_overflow
    rung = Fixture::Staff::Rung
    assert_equal 4, Fixture.staff_rung_up(rung.new(n: 3))
    error = assert_raises(Fixture::Lydite::StackOverflow) { rung.new(n: 1_000_000) }
    assert_match "`Staff::Rung.new` ran out of Ruby's stack", error.message
    assert_kind_of SystemStackError, error.cause
  end

  def test_a_condition_on_a_long_list_runs_in_a_fiber
    lineup = Fixture::Staff::Lineup
    assert_equal lineup.new(ids: [3, 1, 2]), Fixture.staff_lineup_push(lineup.new(ids: [1, 2]), 3)
    assert_raises(ArgumentError) { lineup.new(ids: [1, 1]) }
    assert_equal 1_500, Fiber.new { lineup.new(ids: Array.new(1_500) { _1 }) }.resume.ids.size
  end

  def test_one_self_call_per_call_goes_as_deep_as_memory_allows
    f = Fixture
    n = 100_000
    xs = (0...n).to_a
    Fiber.new do
      assert_equal n, f.climb(n)
      assert_equal xs.map { _1 * 2 }, f.linear_twice(xs)
      assert_equal xs.select(&:even?), f.linear_keep(xs)
      assert_equal (xs + xs).sort, f.linear_merge(xs, xs)
      assert_equal n + 1, f.linear_pick(0, xs.map { [_1, n] }).size
      assert_equal xs, f.linear_pair_up(xs)
      assert_equal xs, f.linear_halve(xs.map { _1 * 2 })
      assert_equal "odd 7", assert_raises(f::Lydite::Error) { f.linear_halve([2] * n + [7]) }.value
      assert_equal (0...n).sum { _1.even? ? _1 : 1 }, f.linear_tally(n)
    end.resume
  end

  def test_results_agree_around_the_switch_from_plain_calls_to_loops
    f = Fixture
    [63, 64, 65, 66, 128, 200].each do |n|
      xs = (0...n).to_a
      assert_equal xs.map { _1 * 2 }, f.linear_twice(xs)
      assert_equal xs.select(&:even?), f.linear_keep(xs)
      assert_equal (xs + xs).sort, f.linear_merge(xs, xs)
      assert_equal xs, f.linear_halve(xs.map { _1 * 2 })
      assert_equal (0...n).sum { _1.even? ? _1 : 1 }, f.linear_tally(n)
      error = assert_raises(f::Lydite::Error) { f.linear_halve([2] * n + [7]) }
      assert_equal "odd 7", error.value
    end
    xs = [2] * 63 + [1] * 100_000 + [4] * 63
    assert_equal xs.select(&:even?), f.linear_keep(xs)
  end

  def test_nested_recursion_over_long_lists_runs_in_a_fiber
    book = [[[1] * 100] * 100] * 100
    assert_equal 1_000_000, Fiber.new { Fixture.linear_book(book) }.resume
  end

  def test_a_wide_and_deep_rose_tree_fits_in_a_fiber
    assert_equal 1 + 100 * 65, Fiber.new { Fixture.linear_rose_sum(64, 100) }.resume
  end

  def test_a_function_with_many_variables_fits_in_a_fiber
    xs = (0...2_000).map { _1 % 9 }
    assert_equal wide(3, xs), Fiber.new { Fixture.linear_wide(3, xs) }.resume
  end

  def wide(k, xs)
    xs.sum(k) { |x| (0...40).reduce([x, 0]) { |(a, sum), i| (a = (a * (i + 3) + x) % (k + i + 7)).then { [_1, sum + _1] } }.last }
  end

  def test_backtrace_names_a_function_inside_its_loops
    error = assert_raises(NoMethodError) { Fixture.l_Fixture_Linear_twice_Loop!(Object.new) }
    assert_includes error.backtrace.join, "l_Fixture_Linear_twice_Loop!'"
    assert_includes Fixture::Lydite.backtrace(error).map { it[/in '(.*)'/, 1] }, "Fixture.Linear.twice"
  end

  def test_plain_calls_nest_no_deeper_than_the_switch
    frames = 0
    count = TracePoint.new(:call) { frames = caller.count { it.include?("l_Fixture_Linear_twice") } if _1.method_id == :l_Fixture_Linear_twice_Loop! }
    count.enable { Fixture.linear_twice([1] * 500) }
    assert_equal 66, frames
  end

  def test_a_result_is_not_checked_against_its_proved_condition
    lineup = Fixture::Staff::Lineup.new(ids: [1, 2])
    checks = []
    result = TracePoint.new(:call) { checks << _1.method_id if _1.method_id.to_s.include?("lyditeCheck") }.enable { Fixture.staff_lineup_push(lineup, 3) }
    assert_empty checks
    assert_equal Fixture::Staff::Lineup.new(ids: [3, 1, 2]), result
    assert result.frozen? && result.ids.frozen?
  end

  def kept_sheet(name: "a")
    entries = Array.new(3) { |i| Fixture::Kept::Entry.new(name: "#{name}#{i}", count: i, level: 255) }
    Fixture::Kept::Sheet.new(title: "t", entries:)
  end

  # Not through `new`: it checks the fields and freezes them.
  def unchecked(type, **fields) = type.allocate.tap { Data.instance_method(:initialize).bind_call(_1, **fields) }

  # Not `reload`: it freezes the fields, and `YAML.unsafe_load` or an old dump does not.
  def thawed(value)
    case value
    when Data then unchecked(value.class, **value.to_h.transform_values { thawed(_1) })
    when Array then value.map { thawed(_1) }
    when String then value.dup
    else value
    end
  end

  def reload(value) = Marshal.load(Marshal.dump(value))

  def test_marshal_gives_back_an_equal_frozen_value
    plan = Fixture::Kept::Plan
    [kept_sheet, item(1.0, "a"), Fixture::Staff::Employee.new(name: "ann", salary: 1000),
     Fixture::Variants::Expr::Sum.new(terms: [Fixture::Variants::Expr::Num.new(arg0: 1)]),
     Fixture::Generics::Crate.new(item: 1), Fixture::Generics::Box.new(val: plan::Done.new(n: 1, last: true))].each do |v|
      loaded = reload(v)
      assert_equal v, loaded
      assert_same v.class, loaded.class
      assert_predicate loaded, :frozen?
    end
    assert Ractor.shareable?(reload(kept_sheet))
  end

  def test_marshal_load_checks_what_new_checks
    staff = Fixture::Staff
    { unchecked(staff::Counted, n: 0, label: "c") => "Positive must satisfy n > 0",
      unchecked(staff::Bounded, n: 6, cap: 5) => "Bounded must satisfy n ≤ cap",
      unchecked(staff::Employee, name: 1, tag: 7, salary: 1) => "name must be a valid UTF-8 String" }.each do |bad, message|
      [bad, [bad], { a: bad }].each do |v|
        assert_includes assert_raises(ArgumentError) { reload(v) }.message, message
      end
    end
  end

  def test_marshal_load_fills_in_a_field_added_with_a_default
    ann = Fixture::Staff::Employee.new(name: "ann", salary: 1)
    dump = Marshal.dump(ann)
    without = ->(field) { dump.sub(field, "").sub("{\b", "{\a") }
    assert_equal ann, Marshal.load(without.(":\btagi\f"))
    assert_match "missing keyword: :salary", assert_raises(ArgumentError) { Marshal.load(without.(":\vsalaryi\x06")) }.message
  end

  # Not only an error: Ruby can end the whole process when the stack runs out.
  def test_marshal_raises_for_a_value_nested_too_deep
    expr = Fixture::Variants::Expr
    deep = (1..50_000).reduce(expr::Num.new(arg0: 1)) { |e, _| expr::Sum.new(terms: [e]) }
    assert_raises(SystemStackError) { Marshal.dump(deep) }
    assert_raises(SystemStackError) { Thread.new { Marshal.dump(deep) }.tap { _1.report_on_exception = false }.value }
  end

  def test_marshal_dump_does_not_call_the_class_to_h
    label = Class.new(Fixture::Kept::Label) { def to_h = { "text" => text } }.new(text: "a", tags: [])
    assert_equal({ text: "a", tags: [] }, label.send(:marshal_dump))
  end

  def test_a_dump_in_the_format_of_ruby_still_loads
    dump = "\x04\bS:\x19Fixture::Kept::Label\a:\ttextI\"\x06a\x06:\x06ET:\ttags[\x06I\"\x06b\x06;\aT".b
    assert_equal Fixture::Kept::Label.new(text: "a", tags: ["b"]), Marshal.load(dump)
  end

  def test_a_value_lean_did_not_change_comes_back_as_the_same_object
    sheet = kept_sheet
    assert_same sheet, Fixture.kept_sheet_same(sheet)
    bumped = Fixture.kept_sheet_bump(sheet, 1)
    assert_equal [true, false, true], bumped.entries.zip(sheet.entries).map { |a, b| a.equal?(b) }
    assert_equal sheet.entries[1].with(level: 0), bumped.entries[1]
  end

  def test_lean_updates_leave_the_passed_value_as_it_was
    sheet = kept_sheet
    entry = sheet.entries[2]
    2.times do
      assert_equal entry.with(name: "a2#{"0123456789" * 10}", count: 102, level: 99), Fixture.kept_entry_stamp(entry, 100)
      assert_equal 0, Fixture.kept_sheet_bump(sheet, 2).entries[2].level
    end
    assert_equal kept_sheet, sheet
  end

  def test_a_value_that_can_still_change_is_not_shared_with_the_result
    sheet = thawed(kept_sheet)
    result = Fixture.kept_sheet_same(sheet)
    sheet.entries[0].name << "!"
    sheet.entries.clear
    assert_equal kept_sheet, result
    assert_same result, Fixture.kept_sheet_same(result)
  end

  def test_an_unchanged_part_of_a_recursive_value_is_kept
    k = Fixture::Kept::Plan
    left = k::Step.new(name: "a", rest: k::Done.new(n: 1, last: false))
    right = k::Done.new(n: 2, last: false)
    result = Fixture.kept_plan_finish(k::Both.new(a: left, b: right))
    assert_same left, result.a
    assert_equal k::Done.new(n: 2, last: true), result.b
  end

  def test_an_array_field_is_still_updated_in_place
    rows = Fixture::Kept::Rows.new(title: "t", rows: [1, 2])
    owns = 0
    TracePoint.new(:call) { owns += 1 if _1.method_id == :own }.enable do
      assert_equal rows.with(rows: [1, 2, 3]), Fixture.kept_rows_add(rows, 3)
    end
    assert_equal 0, owns
    assert_equal [1, 2], rows.rows
  end

  def encoded_entries
    count = 0
    TracePoint.new(:call) { count += 1 if _1.method_id == :encode_Kept_Entry }.enable { yield }
    count
  end

  def test_the_last_value_of_a_type_is_converted_once
    sheet = kept_sheet
    assert_equal [3, 0], Array.new(2) { encoded_entries { Fixture.kept_sheet_bump(sheet, 9) and Fixture.kept_sheet_same(sheet) } }
    bumped = Fixture.kept_sheet_bump(sheet, 1)
    assert_equal 0, encoded_entries { assert_equal bumped, Fixture.kept_sheet_same(bumped) }
    assert_equal 3, encoded_entries { Fiber.new { Fixture.kept_sheet_same(bumped) }.resume }
  end

  def test_a_value_that_can_still_change_is_converted_each_time
    sheet = thawed(kept_sheet)
    Fixture.kept_sheet_same(sheet)
    sheet.entries.pop
    assert_equal 2, Fixture.kept_sheet_same(sheet).entries.size
  end

  def test_a_value_frozen_while_it_was_converted_is_converted_again
    sheet = thawed(kept_sheet)
    TracePoint.new(:return) do |tp|
      next unless tp.method_id == :encode_Kept_Sheet

      sheet.entries.pop
      Ractor.make_shareable(sheet)
    end.enable { Fixture.kept_sheet_bump(sheet, 9) }
    assert_equal 2, Fixture.kept_sheet_bump(sheet, 9).entries.size
  end

  def test_a_value_frozen_while_it_was_converted_is_not_the_result
    sheet = thawed(kept_sheet)
    encoded = 0
    result = nil
    TracePoint.new(:return) do |tp|
      next unless tp.method_id == :encode_Kept_Entry && (encoded += 1) == 3

      sheet.entries.pop
      Ractor.make_shareable(sheet)
    end.enable { result = Fixture.kept_sheet_same(sheet) }
    assert_equal 3, result.entries.size
    assert_equal 3, Fixture.kept_sheet_bump(result, 9).entries.size
  end

  def test_a_frozen_thread_can_call
    sheet = kept_sheet
    assert_same sheet, Thread.new { Thread.current.freeze && Fixture.kept_sheet_same(sheet) }.value
  end

  # A signal handler can run between any two lines.
  def test_a_call_inside_another_call_does_not_change_a_remembered_value
    path = Fixture::Kept::Path.new(steps: [1, 2, 3])
    (1..).each do |stop|
      line = 0
      inner = nil
      Fixture.kept_path_flip(path)
      TracePoint.new(:line) do
        next unless (line += 1) == stop

        inner = Fixture.kept_path_rest(path)
        # Not left as the last result: the outer call replaces it.
        Fixture.kept_path_flip(inner)
      end.enable(target_thread: Thread.current) do
        assert_equal [3, 2, 1], Fixture.kept_path_flip(path).steps
      end
      break assert_operator(stop, :>, 20) unless inner

      2.times { assert_equal [3, 2], Fixture.kept_path_flip(inner).steps, "line #{stop}" }
    end
  end

  def test_the_same_hash_or_set_is_converted_once
    converted = 0
    trace = TracePoint.new(:call) { converted += 1 if _1.method_id == :note }
    # Not values another test passes: this thread may still remember those.
    counts = { "once" => 1, "twice" => 2 }
    set = Set[11, 12]
    trace.enable(target_thread: Thread.current) do
      3.times { assert_equal 3, Fixture.hashes_total(counts.dup) }
      3.times { assert_equal set, Fixture.sets_same(set) }
    end
    # Not 2: `sets_same` also notes each of its results.
    assert_equal 5, converted
  end

  def test_a_change_to_a_hash_reaches_the_next_call
    names = { 1 => +"a", 2 => Class.new(String) { def eql?(_) = true }.new("b") }
    assert_equal %w[a b], Fixture.hashes_names(names).sort
    names[1] << "x"
    names[2] << "y"
    assert_equal %w[ax by], Fixture.hashes_names(names).sort
    result = Fixture.hashes_bump({ "a" => 1 }, "a")
    result["a"] = 10
    assert_equal 10, Fixture.hashes_total(result)
    assert_raises(ArgumentError) { Fixture.hashes_total({ "a" => 10.0 }) }
  end

  # Not one thread for both: a new thread remembers nothing.
  def test_a_remembered_hash_or_set_acts_like_a_new_one
    random = Random.new(1)
    map = {}
    set = Set.new
    200.times do
      random.rand(40).times { map[random.rand(300) * 7] = set.add(random.rand(300) * 7).size }
      map = map.to_a.shuffle(random:).to_h if random.rand(4).zero?
      gone = random.rand(3).zero? ? random.rand(2100) : 0
      map = Fixture.hashes_shrink(map, gone)
      set = Fixture.sets_shrink(set, gone)
      known = [Fixture.hashes_order(map), Fixture.sets_order(set)]
      assert_equal Thread.new { [Fixture.hashes_order(map), Fixture.sets_order(set)] }.value, known
    end
  end

  def item(price = 1.0, *tags) = Fixture::Hashes::Item.new(price:, tags:)

  def test_the_same_data_in_a_hash_is_converted_once
    converted = 0
    items = { 1 => item(1.0, "a"), 2 => item(2.0) }
    TracePoint.new(:call) { converted += 1 if _1.method_id == :encode_Hashes_Item }.enable(target_thread: Thread.current) do
      3.times { assert_equal ["a"], Fixture.hashes_tags(items.dup) }
      assert_equal 2, converted
      result = Fixture.hashes_restock(items, 2, "b")
      assert_same items[1], result[1]
      assert_equal %w[a b], Fixture.hashes_tags(result).sort
      assert_equal 2, converted
      2.times { assert_equal 1, Fixture.hashes_held({ "a" => items[1], "b" => nil }) }
      assert_equal 3, converted
    end
  end

  def test_only_changed_data_in_a_hash_is_converted
    items = (1..8).to_h { [_1, item(_1.to_f, _1.to_s)] }
    fresh = item(9.0, "9")
    # Not a Hash of Hashes: those that differ only in order are the same key.
    [[items, 8], [items.merge(4 => fresh), 1], [items.merge(9 => fresh), 2], [items.except(2, 3, 4), 0],
      [{ 0 => fresh }.merge(items), 4], [items.to_a.reverse.to_h, 0], [items.transform_keys { _1 + 1 }, 8]].each do |hash, count|
      converted = 0
      TracePoint.new(:call) { converted += 1 if _1.method_id == :encode_Hashes_Item }.enable(target_thread: Thread.current) do
        assert_equal hash.values.flat_map(&:tags).sort, Fixture.hashes_tags(hash).sort
      end
      assert_equal count, converted
    end
  end

  def test_only_changed_values_are_put_into_the_kept_table
    names = (1..8).to_h { [_1, _1.to_s] }
    items = (1..8).to_h { [_1.to_s, item(_1.to_f, _1.to_s)] }
    calls = [[-> { Fixture.hashes_names(_1) }, names, "new"], [-> { Fixture.hashes_held(_1) }, items, item(9.0, "9")]]
    # Not in this thread: it may remember a Hash of another test.
    Thread.new do
      calls.each do |call, hash, new|
        a, b, c, d, e = hash.keys
        [[hash, 8], [hash.merge(d => new), 1], [hash, 1], [hash.merge([a, b, c, d].to_h { [_1, new] }), 4], [hash, 4],
          [hash.merge([a, b, c, d, e].to_h { [_1, new] }), 8], [hash, 8], [hash.except(a), 0], [hash.except(a).merge(a => new), 1],
          [hash.except(a, b), 6], [hash, 8], [hash.to_a.reverse.to_h, 8]].each do |given, count|
          put = 0
          TracePoint.new(:call) { put += _1.binding.local_variable_get(:parts).size / 2 if _1.method_id == :pairs }.enable(target_thread: Thread.current) { call.(given) }
          assert_equal count, put
        end
      end
    end.join
  end

  def test_a_changed_string_with_its_own_equality_is_seen
    names = (1..8).to_h { [_1, _1.to_s] }
    same = +"new"
    def same.eql?(_) = true
    changed = names.merge(2 => same.freeze)
    Fixture.hashes_names(names)
    assert_equal changed.values.sort, Fixture.hashes_names(changed).sort
    changed = names.merge(3 => "three")
    assert_equal changed.values.sort, Fixture.hashes_names(changed).sort
  end

  def test_strings_with_their_own_copy_methods_are_the_text_they_hold
    copies = 0
    odd = ->(text) do
      s = +text
      s.define_singleton_method(:dup) { "x#{copies += 1}" }
      s.define_singleton_method(:encoding) { Encoding::UTF_8 }
      s.define_singleton_method(:to_s) { "y" }
      s.freeze
    end
    plain, a = { "a" => 1, "b" => 2 }, odd.("a")
    [[plain, plain], [{ a => 3, "b" => 2 }, { "a" => 3, "b" => 2 }], [{ a => 4, "b" => 2 }, { "a" => 4, "b" => 2 }]].each do |given, same|
      assert_equal same.merge("b" => 3), Fixture.hashes_bump(given, "b")
    end
    assert_equal %w[a b], Fixture.hashes_names({ 1 => "a", 2 => "b" }).sort
    assert_equal %w[a d], Fixture.hashes_names({ 1 => a, 2 => "d" }).sort
    assert_equal 0, copies
  end

  def test_a_map_whose_keys_never_equal_themselves_is_built_anew
    [{ 1 => 1, 2 => 2 }, { 1 => 5, 2 => 2 }].each { assert_equal _1.values.sum, Fixture.hashes_never_total(_1) }
  end

  def test_char_and_byte_keys_with_their_own_methods_are_the_text_they_hold
    key = +"a"
    def key.ord = 120
    def key.b = "x".b
    [{ "a" => 1, "b" => 2 }, { key.freeze => 5, "b" => 2 }].each do |hash|
      assert_equal hash.values.sum, Fixture.hashes_char_total(hash)
      assert_equal hash.values.sum, Fixture.hashes_bytes_total(hash.transform_keys { _1.equal?(key) ? key : _1.b })
    end
  end

  def test_a_key_that_claims_to_be_nil_is_the_text_it_holds
    key = +"a"
    def key.nil? = true
    [{ "a" => 1, "b" => 2 }, { key.freeze => 3, "b" => 2 }].each { assert_equal _1.values.sum, Fixture.hashes_maybe_total(_1) }
  end

  def test_a_value_that_claims_to_be_nil_is_checked
    text = +"text"
    def text.nil? = true
    assert_equal 0, Fixture.containers_or_zero(nil)
    assert_raises(ArgumentError) { Fixture.containers_or_zero(text) }
  end

  def test_a_string_that_claims_to_be_frozen_is_copied
    text = +"a"
    def text.frozen? = true
    names = { 1 => text, 2 => "b" }
    assert_equal %w[a b], Fixture.hashes_names(names).sort
    text << "z"
    assert_equal %w[az b], Fixture.hashes_names(names).sort
    text << "z"
    assert_equal %w[azz c], Fixture.hashes_names(names.merge(2 => "c")).sort
  end

  def test_an_updated_table_is_the_one_a_new_conversion_gives
    random = Random.new(1)
    # Not any keys: multiples of 8 share a few buckets, where the order shows.
    hashes = [(0...40).to_h { [_1 * 8, _1.to_s] }]
    updated = 0
    TracePoint.new(:return) { updated += 1 if _1.method_id == :replace && _1.return_value }.enable(target_thread: Thread.current) do
      400.times do |i|
        hash = hashes.sample(random:)
        hash = hash.except(*hash.keys.sample(random.rand(3), random:))
        hash = hash.merge(hash.keys.sample(random.rand(5), random:).to_h { [_1, "#{i}-#{_1}"] })
        random.rand(4).times { hash[random.rand(200) * 8] = "new #{i}" }
        hashes = [hash, *hashes.first(2)]
        assert_equal Thread.new { Fixture.hashes_names(hash) }.value, Fixture.hashes_names(hash)
      end
    end
    assert_operator updated, :>, 100
  end

  def test_an_updated_set_is_the_one_a_new_conversion_gives
    random = Random.new(1)
    # Not any elements: multiples of 8 share a few buckets, where the order shows.
    sets = [(0...60).to_set { _1 * 8 }]
    updated = 0
    TracePoint.new(:return) { updated += 1 if _1.method_id == :replace && _1.return_value }.enable(target_thread: Thread.current) do
      400.times do
        set = sets.sample(random:)
        set = set - set.to_a.sample(random.rand(3), random:)
        random.rand(4).times { set << random.rand(200) * 8 }
        sets = [set, *sets.first(2)]
        assert_equal Thread.new { Fixture.sets_order(set) }.value, Fixture.sets_order(set)
      end
    end
    assert_operator updated, :>, 100
  end

  def test_an_updated_tree_set_is_the_one_a_new_conversion_gives
    random = Random.new(1)
    set = (0...60).to_set
    updated = 0
    TracePoint.new(:return) { updated += 1 if _1.method_id == :replace && _1.return_value }.enable(target_thread: Thread.current) do
      200.times do
        set -= set.to_a.sample(random.rand(3), random:)
        random.rand(4).times { set << random.rand(200) - 100 }
        assert_equal set.sort, Fixture.sets_listed(set)
      end
    end
    assert_operator updated, :>, 100
    # Not updated: an insert may replace an element when the order treats two as equal.
    names = (1..8).to_set { "a" * _1 }
    tried = 0
    TracePoint.new(:call) { tried += 1 if _1.method_id == :replace }.enable(target_thread: Thread.current) do
      assert_equal "a" * 8, Fixture.sets_longest(names)
      assert_equal "a" * 9, Fixture.sets_longest(names | ["a" * 9])
    end
    assert_equal 0, tried
  end

  def test_only_changed_elements_are_put_into_the_kept_set
    set = (0...60).to_set { _1 * 8 }
    odd = Array.new(21) { _1 * 2 + 1 }
    # Not in this thread: it may remember a Set of another test.
    Thread.new do
      Fixture.sets_order(set)
      [[set | [1], true], [set, true], [set - [472], true], [set, true], [set - [0], true], [set, false], [set | odd.first(20), true],
        [set, false], [set | odd, false], [set, false], [Set[1, *set], false], [set, true], [set.to_a.reverse.to_set, false]].each do |given, kept|
        updates = []
        TracePoint.new(:return) { updates << !_1.return_value.nil? if _1.method_id == :replace }.enable(target_thread: Thread.current) { Fixture.sets_order(given) }
        assert_equal [kept], updates
      end
    end.join
  end

  def test_an_added_element_goes_by_the_hash_of_its_set
    set = (0...20).to_set
    (20...28).each do |k|
      Fixture.sets_eighths(set, 100)
      set |= [k]
      assert_equal Thread.new { Fixture.sets_eighths(set, 100) }.value, Fixture.sets_eighths(set, 100)
    end
  end

  def test_an_added_element_that_lean_already_has_is_refused
    names = %w[a b c d e f g h].to_set.compare_by_identity
    twice = names.dup << +"a"
    assert_equal 9, Fixture.sets_add(names, "i").size
    assert_raises(ArgumentError) { Fixture.sets_add(twice, "i") }
    assert_raises(ArgumentError) { Fixture.sets_add(twice.dup.delete_if { _1 == "b" }, "i") }
    assert_equal names.to_a.sort, Fixture.sets_add(names, "a").to_a.sort
  end

  def test_an_updated_table_leaves_the_other_arguments_alone
    map = (1..8).to_h { [_1, _1] }
    assert_equal 136, Fixture.hashes_total_plus(map, 100)
    assert_equal 137, Fixture.hashes_total_plus(map.merge(1 => 2), 100)
    assert_equal 145, Fixture.hashes_total_plus(map.merge(9 => 9), 100)
  end

  def test_an_added_key_goes_by_the_hash_of_its_map
    map = (0...20).to_h { [_1, _1] }
    (20...28).each do |k|
      Fixture.hashes_eighths(map)
      map = map.merge(k => k)
      assert_equal Thread.new { Fixture.hashes_eighths(map) }.value, Fixture.hashes_eighths(map)
    end
  end

  def test_an_added_key_that_lean_already_has_is_refused
    names = (1..8).to_h { [_1.to_s, _1] }.compare_by_identity
    assert_equal 36, Fixture.hashes_total(names)
    names[+"1"] = 9
    assert_raises(ArgumentError) { Fixture.hashes_total(names) }
    assert_raises(ArgumentError) { Fixture.hashes_total(names.reject { |k, _| k == "2" }) }
    assert_equal 28, Fixture.hashes_total(names.reject { |_, v| [8, 9].include?(v) })
  end

  def test_a_returned_hash_with_one_value_changed_is_updated
    result = Fixture.hashes_bump({ "a" => 1, "b" => 2, "c" => 3 }, "a")
    changed = result.merge("b" => 7)
    put = 0
    TracePoint.new(:call) { put += _1.binding.local_variable_get(:parts).size / 2 if _1.method_id == :pairs }.enable(target_thread: Thread.current) do
      assert_equal 12, Fixture.hashes_total(changed)
      assert_equal 1, put
      assert_equal 7, Fixture.hashes_total(result)
    end
  end

  def test_data_of_an_older_hash_is_not_kept
    items = { 1 => item(1.0, "a"), 2 => item(2.0, "b") }
    result = Fixture.hashes_restock(items, 2, "c")
    converted = 0
    TracePoint.new(:call) { converted += 1 if _1.method_id == :encode_Hashes_Item }.enable(target_thread: Thread.current) do
      assert_equal %w[a b c], Fixture.hashes_tags(result).sort
      assert_equal 0, converted
      assert_equal %w[a b], Fixture.hashes_tags(items).sort
    end
    assert_equal 2, converted
  end

  def test_data_of_a_refused_hash_is_not_kept
    kept, refused = item(1.0, "a"), item(2.0, "b")
    assert_equal 1, Fixture.hashes_held({ "a" => kept })
    twice = {}.compare_by_identity
    2.times { twice[+"b"] = refused }
    converted = 0
    TracePoint.new(:call) { converted += 1 if _1.method_id == :encode_Hashes_Item }.enable(target_thread: Thread.current) do
      assert_match "distinct in Ruby but equal in Lean", assert_raises(ArgumentError) { Fixture.hashes_held(twice) }.message
      assert_equal 2, converted
      assert_equal 1, Fixture.hashes_held({ "a" => kept })
      assert_equal 2, converted
      assert_equal 1, Fixture.hashes_held({ "b" => refused })
    end
    assert_equal 3, converted
  end

  def test_equal_data_in_a_hash_is_not_taken_for_the_last_one
    assert_equal 0, Fixture.hashes_negative({ 1 => item(0.0) })
    assert_equal 1, Fixture.hashes_negative({ 1 => item(-0.0) })
    items = { 1 => item(1.0, "a"), 2 => item(1.0, "b") }
    assert_equal %w[a b], Fixture.hashes_tags(items).sort
    items[2] = item(1.0, "c")
    assert_equal %w[a c], Fixture.hashes_tags(items).sort
    items[3] = items.delete(1)
    assert_equal %w[a c], Fixture.hashes_tags(items).sort
    assert_equal [2, 3], Fixture.hashes_discard(items, 0).keys.sort
    assert_equal [2, 4], Fixture.hashes_discard(items.transform_keys { _1 == 3 ? 4 : _1 }, 0).keys.sort
    Fixture.hashes_tags(items)
    assert_equal ["c"], Fixture.hashes_tags(items.slice(2))
  end

  def test_methods_the_caller_overrides_do_not_change_what_is_converted
    counts = { "a" => 1 }
    def counts.flatten(*) = ["a", 99]
    def counts.singleton_methods(*) = []
    assert_equal 1, Fixture.hashes_total(counts)
    set = Set[3, 4]
    def set.to_a = [7]
    assert_equal [3, 4], Fixture.sets_order(set).sort
    negative = { "a" => -1 }
    def negative.each = yield("a", 1)
    assert_equal 1, Fixture.hashes_total(negative)
    doubled = Class.new(Hash) do
      def each = super { |k, v| yield k, v * 2 }
      def flat_map = ["a", 50]
    end
    assert_equal 2, Fixture.hashes_total(doubled["a", 1])
    assert_equal [1, 2], Fixture.sets_order(Class.new(Set) { def map = [7] }.new([1, 2])).sort
  end

  def test_each_is_read_once
    changing = Module.new { define_method(:each) { |&b| b.call("a", (@reads = @reads.to_i + 1) == 1 ? 1 : -1) } }
    assert_equal 1, Fixture.hashes_total({}.extend(changing))
    assert_equal 1, Fixture.hashes_total(Class.new(Hash) { define_method(:each, changing.instance_method(:each)) }.new)
    set = Set[1]
    def set.each = yield((@reads = @reads.to_i + 1) == 1 ? 1 : "x")
    assert_equal [1], Fixture.sets_order(set)
    signs = Class.new(Hash).new.compare_by_identity
    [0.0, -0.0].each { signs[_1] = 1 }
    assert_equal 2, Fixture.hashes_signs(signs)
    twice = {}
    def twice.each = 2.times { yield 1, "a" }
    assert_equal "Hash yields 1 twice", assert_raises(ArgumentError) { Fixture.hashes_names(twice) }.message
    def twice.each = 2.times { yield "a", _1 }
    assert_raises(ArgumentError) { Fixture.hashes_total(twice) }
    unread = Class.new(Set) { def each = raise("read") }.new
    assert_raises(ArgumentError) { Fixture.hashes_total(unread) }
    [[1, unread], [unread, ["a"]]].each { |k, v| assert_raises(ArgumentError) { Fixture.hashes_sorted(Class.new(Hash)[k, v]) } }
    cyclic = [].tap { _1 << _1 }
    [cyclic, Class.new(Hash)["a", cyclic]].each { |v| assert_raises(ArgumentError) { Fixture.hashes_total(v) } }
    assert_raises(ArgumentError) { Fixture.hashes_total(Class.new(Hash)["a", -1]) }
    keys = Class.new(Hash).new.compare_by_identity
    keys["a"] = 1
    keys[Class.new(String) { def eql?(_) = false }.new("a")] = 2
    assert_raises(ArgumentError) { Fixture.hashes_total(keys) }
  end

  def test_a_string_reused_by_each_is_converted_before_it_changes
    reused = Module.new do
      def each
        s = +""
        %w[a b].each_with_index { |t, i| is_a?(Hash) ? yield(s.replace(t), i + 1) : yield(s.replace(t)) }
      end
    end
    assert_equal 3, Fixture.hashes_total(Class.new(Hash) { define_method(:each, reused.instance_method(:each)) }.new)
    assert_equal Set["a", "b", "c"], Fixture.sets_add(Class.new(Set) { define_method(:each, reused.instance_method(:each)) }.new, "c")
    nested = Class.new(Hash) { def each = (s = +"").then { yield 1, [s.replace("a")]; yield 2, [s.replace("b")] } }.new
    assert_equal({ 0 => ["zero"], 1 => ["a"], 2 => ["b"] }, Fixture.hashes_sorted(nested))
  end

  def test_data_whose_class_overrides_equal_is_not_taken_for_the_last_one
    same = Module.new { def equal?(_) = true }
    items = %w[a b].map { |t| Class.new(Fixture::Hashes::Item) { include same }.new(price: 1.0, tags: [t]) }
    items.each { |i| assert_equal i.tags, Fixture.hashes_tags({ 1 => i }) }
    lits = [1, 2].map { |n| Class.new(Fixture::Variants::Expr::Num) { include same }.new(n) }
    assert_equal [1, 2], lits.map { Fixture.variants_expr_eval(_1) }
  end

  def test_data_in_a_hash_that_can_still_change_is_converted_each_time
    items = { 1 => item, 2 => thawed(item(1.0, "a")) }
    assert_equal ["a"], Fixture.hashes_tags(items)
    items[2].tags << "b"
    assert_equal %w[a b], Fixture.hashes_tags(items)
  end

  def test_data_frozen_while_its_hash_was_converted_is_converted_again
    items = { 1 => thawed(item(1.0, "a")) }
    TracePoint.new(:return) do |tp|
      next unless tp.method_id == :encode_Hashes_Item

      items[1].tags << "b"
      Ractor.make_shareable(items[1])
    end.enable(target_thread: Thread.current) { assert_equal ["a"], Fixture.hashes_tags(items) }
    assert_equal %w[a b], Fixture.hashes_tags(items)
  end

  # Not one thread for both: a new thread remembers nothing.
  def test_a_remembered_hash_of_data_acts_like_a_new_one
    random = Random.new(2)
    items = {}
    200.times do |i|
      random.rand(20).times { items[random.rand(100)] = item(1.0, _1.to_s) }
      items = items.to_a.shuffle(random:).to_h if random.rand(4).zero?
      key = random.rand(100)
      n = random.rand(3).zero? ? random.rand(100) : 0
      act = lambda do
        kept = Fixture.hashes_restock(items, key, i.to_s)
        [kept, Fixture.hashes_discard(kept, n), Fixture.hashes_tags(kept), Fixture.hashes_tags(items)]
      end
      fresh = Thread.new(&act).value
      known = act.call
      assert_equal fresh, known
      assert_equal fresh.first(2).map(&:to_a), known.first(2).map(&:to_a)
      items = known[1]
    end
  end

  def test_a_huge_hash_is_not_remembered
    [100_000, 100_001].each do |n|
      Thread.new do
        assert_equal (0...n).to_a, Fixture.hashes_order(Array.new(n) { [_1, 0] }.to_h).sort
        kept = Thread.current[:"Fixture::Lydite.memo"].values.flatten(1).compact
        assert_equal n == 100_000 ? 1 : 0, kept.size
      end.join
    end
  end

  def test_a_result_is_not_remembered_with_text_ruby_cannot_see
    quote = Fixture.kept_quote_trim(Fixture::Kept::Quote.new(lines: [1], text: " abc "))
    assert_equal "abc", quote.text
    assert_equal "abc", Fixture.kept_quote_source(quote)
  end

  def test_a_map_in_a_value_comes_back_in_lean_order
    counts = ("a".."z").to_h { [_1, 1] }
    stock = Fixture::Kept::Stock.new(id: 1, counts:)
    backward = Fixture::Kept::Stock.new(id: 1, counts: counts.to_a.reverse.to_h)
    orders = [stock, backward].map { Fixture.kept_stock_same(_1).counts.keys }
    refute_equal counts.keys, orders[0]
    refute_equal counts.keys.reverse, orders[1]
  end

  def test_a_kept_value_holds_utf_8_text
    sheet = kept_sheet(name: "a".encode(Encoding::US_ASCII))
    sheet = sheet.with(title: "t".encode(Encoding::US_ASCII))
    assert_equal Encoding::UTF_8, Fixture.kept_sheet_same(sheet).title.encoding
  end

  def test_a_value_lean_rounds_comes_back_rounded_at_any_depth
    k = Fixture::Kept
    log = k::Log.new(id: 1, last: k::Rough.new(id: 2, reading: k::Reading.new(level: 0.1), limit: 0.2))
    single = ->(x) { [x].pack("f").unpack1("f") }
    result = Fixture.kept_log_same(log)
    assert_equal [single.(0.1), single.(0.2)], [result.last.reading.level, result.last.limit]
  end

  def test_structures_named_like_ruby_classes_do_not_hide_them
    f = Fixture
    args = [f::Encoding.new(bits: 8), f::Process.new(pid: 1, name: "a"), f::Data.new(bytes: "xy".b), f::Math::Add.new(a: 2, b: 3),
            f::ArgumentError.new(code: 4), f::IndexError.new(pos: 5), f::Struct.new(ok: true)]
    assert_equal ["a!", 26], f.shadowed(*args)
    assert_kind_of ::Data, args[2]
    assert_raises(::ArgumentError) { f.shadowed(*args.reverse) }
    assert_raises(::IndexError) { f.bytes_byte_at([5, 6], 2) }
  end

  def test_deep_recursion_names_the_function_and_the_stack_setting
    error = assert_raises(Fixture::Lydite::StackOverflow) { Fixture.ackermann(1, 1_000_000) }
    assert_kind_of StandardError, error
    assert_kind_of SystemStackError, error.cause
    assert_equal "`Fixture.ackermann` ran out of Ruby's stack (deep recursion or deeply nested data); set RUBY_THREAD_VM_STACK_SIZE (bytes), or RUBY_FIBER_VM_STACK_SIZE in a Fiber, to raise the limit", error.message
    out, status = Open3.capture2e({ "RUBY_THREAD_VM_STACK_SIZE" => (256 * 1024 * 1024).to_s }, RbConfig.ruby, "-r", File.join(OUT_DIR, "fixture.rb"), "-e", "p Fixture.ackermann(1, 100_000)")
    assert status.success?, out
    assert_equal "100002\n", out
    assert_raises(Fixture::Lydite::StackOverflow) { Fiber.new { Fixture.ackermann(1, 7_000) }.resume }
    out, status = Open3.capture2e({ "RUBY_FIBER_VM_STACK_SIZE" => (256 * 1024 * 1024).to_s }, RbConfig.ruby, "-r", File.join(OUT_DIR, "fixture.rb"), "-e", "p Fiber.new { Fixture.ackermann(1, 100_000) }.resume")
    assert status.success?, out
    assert_equal "100002\n", out
    nested = Fixture::Variants::Expr::Num.new(arg0: 1)
    30_000.times { nested = Fixture::Variants::Expr::Neg.new(e: nested) }
    assert_match "`Fixture.Variants.Expr.double` ran out of", assert_raises(Fixture::Lydite::StackOverflow) { Fixture.variants_expr_double(nested) }.message
  end

  def test_signed_fixed_width_integers_are_range_checked
    delta = Fixture::Signed::Delta
    assert_equal delta.new(dx: 127, dy: 2**63 - 1), Fixture.signed_delta_flip(delta.new(dx: -127, dy: -2**63 + 1))
    assert_equal delta.new(dx: -128, dy: -2**63), Fixture.signed_delta_flip(delta.new(dx: -128, dy: -2**63))
    assert_equal [-5, 3, -5, 32_767], Fixture.signed_clamp([-9, 3, -32_768, 32_767])
    assert_equal [-2, 3], Fixture.signed_clamp([-9, 3], -2)
    assert_equal [-128_000, nil], Fixture.signed_widen(-128, -1)
    assert_equal [127_000, 2**63 - 1], Fixture.signed_widen(127, 2**63 - 1)
    { -> { Fixture.signed_widen(128, 0) } => "a must be an Integer in -2**7...2**7 (Int8), got 128",
      -> { Fixture.signed_widen(0, -2**63 - 1) } => "b must be an Integer in -2**63...2**63 (ISize)",
      -> { Fixture.signed_clamp([1.0]) } => "xs[0] must be an Integer in -2**15...2**15 (Int16), got 1.0",
      -> { delta.new(dx: -129, dy: 0) } => "dx must be an Integer in -2**7...2**7 (Int8), got -129" }.each do |call, message|
      assert_includes assert_raises(ArgumentError, &call).message, message
    end
    assert_includes File.read(File.join(OUT_DIR, "fixture.rbs")), "def self.signed_clamp: (Array[Integer] xs, ?Integer lo) -> Array[Integer]"
  end

  def test_float_math_matches_ruby
    close = ->(want, got) { want.zip(got).each { |w, g| w.nan? ? assert_predicate(g, :nan?) : assert_in_epsilon(w, g, 1e-12) } }
    x = 0.5
    close.([Math.sin(x), Math.cos(x), Math.tan(x), Math.atan(x), Math.sinh(x), Math.cosh(x), Math.tanh(x), Math.asinh(x)], Fixture.floats_trig(x))
    close.([Math.log(x), Math.log2(x), Math.log10(x), Math.exp(x), 2**x], Fixture.floats_logs(x))
    close.([8.0, 8.0, Math.atan2(2.0, 3.0)], Fixture.floats_power(2.0, 3.0))
    close.([Float::NAN, Float::NAN, Math.atan2(-8.0, 0.5)], Fixture.floats_power(-8.0, 0.5))
    assert_equal [Float::INFINITY, Float::INFINITY], Fixture.floats_power(-Float::INFINITY, 0.5).first(2)
    assert_equal [0.0, 0.0], Fixture.floats_power(-Float::INFINITY, -0.5).first(2)
    assert_equal [-Float::INFINITY, -Float::INFINITY], Fixture.floats_power(-Float::INFINITY, 3.0).first(2)
    close.([Float::NAN, Float::NAN, Float::NAN, Math.exp(-1.0), 0.5], Fixture.floats_logs(-1.0))
    assert_equal(-Float::INFINITY, Fixture.floats_logs(0.0).first)
    assert_in_epsilon(-2.0, Fixture.floats_cube(-8.0), 1e-12)
  end

  def test_float32_rounds_to_single_precision
    single = ->(x) { [x].pack("f").unpack1("f") }
    assert_equal single.(single.(single.(0.1) + single.(0.2)) / 2), Fixture.singles_mean([0.1, 0.2])
    assert_equal single.(0.1), Fixture.singles_widen(0.1)
    assert_equal Float::INFINITY, Fixture.singles_widen(1e39)
    sample = Fixture::Singles::Sample.new(level: 0.1, gain: 1.0, channel: 3)
    assert_equal sample.with(level: single.(single.(0.1) * single.(0.3)), gain: 2.0), Fixture.singles_sample_boost(sample, 0.3)
    assert_equal 3.4028234663852886e38, Fixture.singles_widen(3.4028235e38)
    assert_includes assert_raises(ArgumentError) { Fixture.singles_mean([1]) }.message, "xs[0] must be a Float (Float32), got 1"
    assert_includes File.read(File.join(OUT_DIR, "fixture.rbs")), "def self.singles_mean: (Array[Float] xs) -> Float"
  end

  def test_float32_math_is_close_to_ruby
    close = ->(want, got) { want.zip(got).each { |w, g| w.nan? ? assert_predicate(g, :nan?) : assert_in_epsilon(w, g, 1e-6) } }
    x = 0.5
    close.([Math.sin(x), Math.cos(x), Math.tan(x), Math.atan(x), Math.sinh(x), Math.cosh(x), Math.tanh(x), Math.asinh(x),
            Math.exp(x), 2**x, Math.log(x), Math.log2(x), Math.log10(x), Math.asin(x), Math.acos(x), Float::NAN, Math.atanh(x)],
           Fixture.singles_math(x))
    close.([8.0, Math.atan2(2.0, 3.0)], Fixture.singles_power(2.0, 3.0))
    close.([Float::NAN, Math.atan2(-8.0, 0.5)], Fixture.singles_power(-8.0, 0.5))
  end

  def test_float_fields_are_scalars_in_a_data
    vec = Fixture::Floats::Vec.new(x: 3.0, y: 4.0, label: "v")
    assert_equal 5.0, Fixture.floats_vec_norm(vec)
    assert_equal vec.with(x: 1.5, y: 2.0), Fixture.floats_vec_scale(vec, 0.5)
    error = assert_raises(ArgumentError) { Fixture::Floats::Vec.new(x: 3, y: 4.0, label: "v") }
    assert_match "x must be a Float, got 3", error.message
  end

  def test_option_is_nil_or_the_value
    assert_equal 0, Fixture.containers_or_zero(nil)
    assert_equal 7, Fixture.containers_or_zero(7)
    assert_equal 5, Fixture.containers_find([1, 5, 9], 3)
    assert_nil Fixture.containers_find([1, 2], 3)
    assert_equal false, Fixture.containers_flag(true)
    assert_equal true, Fixture.containers_flag(false)
    assert_nil Fixture.containers_flag(nil)
    assert_nil Fixture.arrays_get_opt([1, 2], 2)
    error = assert_raises(ArgumentError) { Fixture.containers_or_zero(-1) }
    assert_match "a must be a non-negative Integer (Nat) or nil, got -1", error.message
  end

  def test_none_default_can_be_omitted
    assert_equal 4, Fixture.containers_bump(3)
    assert_equal 8, Fixture.containers_bump(3, 5)
  end

  def test_some_literal_default_can_be_omitted
    assert_equal [10, 100, 5], [Fixture.defaults_limit, Fixture.defaults_limit(nil), Fixture.defaults_limit(5)]
    assert_equal ["(some false) (some hi)", "none none", "(some true) (some hi)"],
                 [Fixture.defaults_hint, Fixture.defaults_hint(nil, nil), Fixture.defaults_hint(true)]
    assert_raises(ArgumentError) { Fixture.defaults_lengths }
    q = Fixture::Defaults::Quota.new("ann")
    assert_equal [3, "basic"], [q.cap, q.label]
    assert_equal "bob none none", Fixture.defaults_quota_cap(Fixture::Defaults::Quota.new(owner: "bob", cap: nil, label: nil))
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_includes rbs, "def self.defaults_limit: (?Integer? n) -> Integer"
    assert_includes rbs, "def self.defaults_lengths: (Array[Integer]? xs) -> Integer"
  end

  def test_list_and_array_are_ruby_arrays
    assert_equal 6, Fixture.arrays_sum([1, 2, 3])
    assert_equal [3, 2, 1], Fixture.rev([1, 2, 3])
    assert_equal [], Fixture.arrays_double([])
    assert_equal %w[a! é!], Fixture.containers_shout(%w[a é])
    assert_equal "héllo", Fixture.containers_letters(%w[h é l l o])
    assert_equal [1, 3], Fixture.containers_firsts([1, nil, 3])
    assert_equal 3, Fixture.containers_maybe_all([1, 2])
    assert_equal 0, Fixture.containers_maybe_all(nil)
    assert_equal [1, 2, 1], Fixture.arrays_row_bang([[1, 2], [3]], 0)
  end

  def test_array_elements_are_checked
    error = assert_raises(ArgumentError) { Fixture.arrays_sum(1) }
    assert_match "xs must be an Array, got 1", error.message
    error = assert_raises(ArgumentError) { Fixture.arrays_sum([1, -2]) }
    assert_match "xs[1] must be a non-negative Integer (Nat), got -2", error.message
    error = assert_raises(ArgumentError) { Fixture.arrays_row_bang([[1], [2, "x"]], 0) }
    assert_match 'g[1][1] must be a non-negative Integer (Nat), got "x"', error.message
    error = assert_raises(ArgumentError) { Fixture.containers_firsts([nil, 1.5]) }
    assert_match "xs[1] must be a non-negative Integer (Nat) or nil, got 1.5", error.message
    error = assert_raises(ArgumentError) { Fixture.containers_maybe_all("x") }
    assert_match 'xs must be an Array or nil, got "x"', error.message
    error = assert_raises(ArgumentError) { Fixture.rev(nil) }
    assert_match "must be an Array (List), got nil", error.message
  end

  def test_arrays_are_not_shared_with_the_caller
    xs = [5]
    assert_equal [5, 1, 2], Fixture.containers_push_twice(xs)
    assert_equal [5], xs
    refute_predicate xs, :frozen?
    frozen = [5].freeze
    assert_equal [5, 1, 2], Fixture.containers_push_twice(frozen)
    out = Fixture.arrays_zeros(2)
    refute_predicate out, :frozen?
    out << 1
    assert_equal [0, 0], Fixture.arrays_zeros(2)
    rows = [[1]]
    Fixture.arrays_row_bang(rows, 0)
    assert_equal [[1]], rows
    refute_predicate rows[0], :frozen?
  end

  def test_containers_of_structures_and_in_fields
    pt = Fixture::Point
    assert_equal [pt.new(x: 2, y: 3)], Fixture.containers_shift([pt.new(x: 1, y: 2)], 1)
    basket = Fixture::Containers::Basket.new(owner: nil, items: [1, 2], tags: %w[a])
    assert_equal 3, Fixture.containers_basket_total(basket)
    added = Fixture.containers_basket_add(basket, 4)
    assert_equal Fixture::Containers::Basket.new(owner: nil, items: [1, 2, 4], tags: %w[a]), added
    assert_equal [1, 2], basket.items
    assert_predicate added.items, :frozen?
    error = assert_raises(ArgumentError) { Fixture::Containers::Basket.new(owner: 1, items: [], tags: []) }
    assert_match "owner must be a valid UTF-8 String or nil, got 1", error.message
    error = assert_raises(ArgumentError) { Fixture::Containers::Basket.new(owner: "a", items: [], tags: [1]) }
    assert_match "tags[0] must be a valid UTF-8 String, got 1", error.message
  end

  def test_data_holds_frozen_copies_of_arrays
    items = [1, 2]
    tags = [+"a"]
    basket = Fixture::Containers::Basket.new(owner: nil, items: items, tags: tags)
    items << -5
    assert_equal [1, 2], basket.items
    refute_predicate items, :frozen?
    assert_raises(FrozenError) { basket.items << -5 }
    assert_raises(FrozenError) { basket.tags << 1 }
    assert_equal 3, Fixture.containers_basket_total(basket)
  end

  def test_data_holds_frozen_strings
    name = +"Ann"
    person = Fixture::Strings::Person.new(name: name, initial: "A", age: 1)
    name << "\xff"
    assert_equal "Ann", person.name
    refute_predicate name, :frozen?
    assert_raises(FrozenError) { person.name << "x" }
    assert_raises(FrozenError) { person.initial << "x" }
    assert_same person.name, Fixture::Strings::Person.new(name: person.name, initial: "A", age: 1).name
    tag = +"a"
    basket = Fixture::Containers::Basket.new(owner: +"o", items: [], tags: [tag])
    assert_raises(FrozenError) { basket.tags[0] << "x" }
    assert_raises(FrozenError) { basket.owner << "x" }
    refute_predicate tag, :frozen?
    assert_predicate Fixture.strings_person_rename(person, "Bob").name, :frozen?
  end

  def test_array_subclass_is_taken_as_a_plain_array
    sub = Class.new(Array)
    assert_instance_of Array, Fixture.containers_push_twice(sub.new([1]))
    assert_instance_of Array, Fixture::Containers::Basket.new(owner: nil, items: sub.new([1]), tags: []).items
  end

  # An Array that holds `items` but whose own methods show `shown`.
  def disguised(items, shown)
    items.dup.tap do |xs|
      %i[each map reverse_each [] first at to_a to_ary dup then].each { |m| xs.define_singleton_method(m) { |*a, &b| shown.public_send(m, *a, &b) } }
      xs.define_singleton_method(:size) { shown.size }
    end
  end

  def test_an_array_with_methods_of_its_own_cannot_hide_a_bad_element
    bad = disguised([-7], [7])
    {
      "xs[0]" => -> { Fixture.proofs_at_idx(bad, 0) },
      "g[0][0]" => -> { Fixture.arrays_bump_rows([bad]) },
      "xss[0][0]" => -> { Fixture.lengths(disguised([[-7]], [[7]])) },
      "v[1]" => -> { Fixture.vectors_sum(disguised([1, -2, 3], [1, 2, 3])) },
      "p[0]" => -> { Fixture.tuples_swap(disguised([-1, "a"], [1, "a"])) },
      "t[0][1]" => -> { Fixture.tuples_left_nested([disguised([1, -2], [1, 2]), 3]) },
      "t[2]" => -> { Fixture.tuples_rotate(disguised([1, true, 2], [1, true, "a"])) },
      "ps[0][1]" => -> { Fixture.tuples_total([disguised(["a", -1], ["a", 1])]) },
      "items[0]" => -> { Fixture::Containers::Basket.new(owner: nil, items: bad, tags: []) },
      "m[1][0]" => -> { Fixture.hashes_sorted({ 1 => disguised([2], ["a"]) }) },
      "b.val[0]" => -> { Fixture.generics_box_items(Fixture::Generics::Box.new(disguised([2], ["a"]))) }
    }.each { |label, call| assert_match "#{label} must be", assert_raises(ArgumentError, &call).message }
    assert_raises(ArgumentError) { Fixture.vectors_sum(disguised([1, 2], [1, 2, 3])) }
    assert_raises(ArgumentError) { Fixture.tuples_swap(disguised([1, "a", 2], [1, "a"])) }
    first = ["a", 1]
    second = ["b", 2]
    second.define_singleton_method(:size) { first.replace(["a", -9]).size }
    assert_equal 3, Fixture.tuples_total([first, second])
  end

  def test_an_array_with_methods_of_its_own_is_read_as_it_is
    assert_equal 5, Fixture.proofs_at_idx(disguised([5], [7]), 0)
    assert_equal 5, Fixture.sum_list(disguised([2, 3], [7]))
    assert_equal ["a", 1], Fixture.tuples_swap(disguised([1, "a"], [2, "b"]))
    assert_equal 1, Fixture.tuples_total(disguised([["a", 1]], [["a", 2]]))
    basket = Fixture::Containers::Basket.new(owner: nil, items: [], tags: disguised(["a"], ["b"]))
    assert_equal ["a"], basket.tags
  end

  def disguised_table(entries, shown)
    entries.dup.tap do |t|
      %i[each each_pair map to_h to_hash to_a flatten size dup then].each { |m| t.define_singleton_method(m) { |*a, &b| shown.public_send(m, *a, &b) } }
    end
  end

  def test_a_hash_or_set_with_methods_of_its_own_cannot_hide_a_bad_entry
    stock = disguised_table({ "a" => -5 }, { "a" => 5 })
    filled = disguised_table(Set[-5], Set[5])
    names = disguised_table({ -1 => "a" }, { 1 => "a" })
    {
      'stock["a"]' => -> { Fixture::Hashes::Inv.new(stock:, name: "x") },
      "stock key" => -> { Fixture::Hashes::Inv.new(stock: disguised_table({ 1 => 1 }, { "a" => 1 }), name: "x") },
      "filled element" => -> { Fixture::Hashes::Blank.new(id: 1, filled:) },
      'm["a"] key' => -> { Fixture.hashes_nested({ "a" => names }) },
      'm["b"] key' => -> { Fixture.hashes_nested(Class.new(Hash)["b", names]) },
      "ss[0] element" => -> { Fixture.sets_nested([filled]) },
      'i.entries["a"]' => -> { Fixture.hashes_lookup(Fixture::Hashes::Index.new(stock), "a") }
    }.each { |label, call| assert_match "#{label} must be", assert_raises(ArgumentError, &call).message }
  end

  def test_a_hash_or_set_with_methods_of_its_own_is_read_as_it_is
    stock = disguised_table({ "a" => 5 }, { "a" => 7 })
    filled = disguised_table(Set[5], Set[6, 7])
    assert_equal({ "a" => 5 }, Fixture::Hashes::Inv.new(stock:, name: "x").stock)
    assert_equal Set[5], Fixture::Hashes::Blank.new(id: 1, filled:).filled
    assert_equal({ 1 => "a" }, Fixture.hashes_nested({ "a" => disguised_table({ 1 => "a" }, { 1 => "b" }) }))
    assert_equal 1, Fixture.sets_nested([filled])
    assert_equal 5, Fixture.hashes_lookup(Fixture::Hashes::Index.new(stock), "a")
    assert_equal({ 1 => "a" }, Fixture.hashes_nested(Class.new(Hash)["a", disguised_table({ 1 => "a" }, { 1 => "b" })]))
  end

  def test_an_optional_set_is_read_once_like_any_argument
    set = Set[-1]
    def set.each = yield((@reads = @reads.to_i + 1) == 1 ? 1 : -1)
    assert Fixture.sets_has(set, 1)
    assert_raises(ArgumentError) { Fixture.sets_has(Set[-1], 1) }
    refute Fixture.sets_has(nil, 1)
  end

  def test_a_refused_element_is_named_by_its_index
    error = assert_raises(ArgumentError) { Fixture.kept_first_of(7, [[1], [], [2, 3, "x"]]) }
    assert_match 'xs[2][2] must be a non-negative Integer (Nat), got "x"', error.message
  end

  def test_an_index_in_a_check_leaves_a_parameter_alone
    assert_equal 9, Fixture.kept_first_of(7, [[1], [2]])
    assert_equal 4, Fixture.kept_sizes([1, 2], [[3], [[4]]])
    error = assert_raises(ArgumentError) { Fixture.kept_sizes([1, -2], [[3], [[4]]]) }
    assert_match "i0[1] must be a non-negative Integer (Nat), got -2", error.message
  end

  def test_strings_in_a_data_with_their_own_methods_are_the_text_they_hold
    label = Fixture::Kept::Label
    single = +"a"
    def single.+(_) = "x"
    def single.<<(_) = "x"
    def single.to_s = "x"
    def single.+@ = "x"
    sub = Class.new(String) do
      def +(_) = "x"
      def <<(_) = "x"
      def +@ = "x"
    end
    noted = single.clone.tap { _1.instance_variable_set(:@note, +"n") }.freeze
    [single, single.clone.freeze, noted, sub.new("a"), sub.new("a").freeze].each do |s|
      made = label.new(text: s, tags: [])
      assert_equal "a!?", Fixture.kept_label_shout(made).text
      assert_equal "a!?", Fixture.kept_label_shout(Ractor.make_shareable(made)).text
      assert_equal %w[aa!], Fixture.kept_loud([label.new(text: s, tags: [s])])
    end
  end

  def test_lean_gets_the_fields_of_a_data_not_what_its_readers_return
    label = Class.new(Fixture::Kept::Label) { def text = :other }
    assert_equal %w[b!], Fixture.kept_loud([label.new(text: "b", tags: [])])
    range = Class.new(Fixture::Proofs::Range) { def hi = -5 }
    assert_equal 2, Fixture.proofs_range_width(range.new(lo: 1, hi: 3))
    employee = Class.new(Fixture::Staff::Employee) { def name = raise("read") }
    assert_equal "a", Fixture.staff_employee_promote(employee.new(name: "a", salary: 1)).name
    box = Class.new(Fixture::Generics::Box) { def val = [-1] }
    assert_equal ["a", "x"], Fixture.generics_box_items(box.new(["a"])).val
    shelf = Fixture::Generics::Shelf.new(name: "s", box: Fixture::Generics::Box.new(1), tags: box.new(["a"]))
    assert_equal %w[a s], Fixture.generics_shelf_grow(shelf).tags.val
    leaf = Fixture::Generics::Tree::Leaf.new
    node = Class.new(Fixture::Generics::Tree::Node) { def v = -1 }
    assert_equal [4], Fixture.generics_tree_items(node.new(l: leaf, v: 4, r: leaf))
  end

  def test_a_reader_replaced_in_the_class_itself_does_not_reach_lean
    script = <<~RUBY
      require #{File.join(OUT_DIR, "fixture.rb").dump}
      Fixture::Proofs::Range.class_eval { def hi = -5 }
      Fixture::Staff::Named.prepend(Module.new { def name = "other" })
      print Fixture.proofs_range_width(Fixture::Proofs::Range.new(lo: 1, hi: 3)), Fixture::Staff::Employee.new(name: "a", salary: 1).name
    RUBY
    out, status = Open3.capture2e(RbConfig.ruby, "-W0", "-e", script)
    assert_predicate status, :success?, out
    assert_equal "2a", out
  end

  def test_a_subclass_in_a_field_is_not_initialized_again_after_the_check
    box = Class.new(Fixture::Generics::Box) { def initialize(val:) = super(val: val.map { _1[1..] || 0 }) }
    shelf = Fixture::Generics::Shelf.new(name: "s", box: Fixture::Generics::Box.new(1), tags: box.new(["a"]))
    assert_equal [""], shelf.tags.val
    assert_kind_of box, shelf.tags
    assert_predicate shelf.tags, :frozen?
    node = Class.new(Fixture::Generics::Tree::Node) { def initialize(l:, v:, r:) = super(l:, v: v[1..] || 0, r:) }
    leaf = Fixture::Generics::Tree::Leaf.new
    garden = Fixture::Generics::Garden.new(name: "g", tree: node.new(l: leaf, v: "a", r: leaf), beds: leaf)
    assert_equal "", garden.tree.v
  end

  def test_the_methods_of_a_data_in_a_field_are_not_called
    box = Class.new(Fixture::Generics::Box) do
      def then = ["junk"]
      def class = String
      def with(**) = raise("called")
    end
    shelf = Fixture::Generics::Shelf.new(name: "s", box: Fixture::Generics::Box.new(1), tags: box.new(["a"]))
    assert_equal %w[a s], Fixture.generics_shelf_grow(shelf).tags.val
  end

  def test_an_object_that_says_it_is_an_integer_is_not_one
    proxy = Class.new(SimpleDelegator) { def is_a?(type) = __getobj__.is_a?(type) }.new(5)
    assert_raises(ArgumentError) { Fixture.hashes_sized([proxy], {}) }
  end

  def test_the_each_of_a_hash_cannot_change_an_argument_that_was_checked
    xs = [1]
    m = { 1 => 2 }
    m.define_singleton_method(:each) { |&b| (xs[0] = -1) && super(&b) }
    assert_match "xs[0] must be", assert_raises(ArgumentError) { Fixture.hashes_sized(xs, m) }.message
  end

  def test_an_object_equal_to_false_is_not_a_bool
    [true, false].each { |b| assert_raises(ArgumentError) { Fixture.strings_describe("a", 1, SimpleDelegator.new(b)) } }
  end

  def test_a_byte_array_field_does_not_call_the_b_of_a_string
    body = +"a"
    def body.b = self
    packet = Fixture::Bytes::Packet.new(id: 1, body:)
    refute_predicate body, :frozen?
    body << "b"
    assert_equal "a", packet.body
  end

  def test_a_data_that_can_still_change_is_not_changed
    label = thawed(Fixture::Kept::Label.new(text: "abc", tags: []))
    assert_equal "abc!?", Fixture.kept_label_shout(label).text
    assert_equal "abc", label.text
  end

  def test_a_string_put_into_a_data_is_the_text_it_holds
    label = thawed(Fixture::Kept::Label.new(text: "a", tags: ["b"]))
    odd = +"c"
    def odd.+(_) = "x"
    def odd.<<(_) = "x"
    label.tags[0] = odd.freeze
    assert_equal %w[ac!], Fixture.kept_loud([label])
    label.tags[0] = "\u00e9".encode("ISO-8859-1").freeze
    assert_equal ["a\u00e9!"], Fixture.kept_loud([label])
    assert_equal ["a\u00e9!"], Fixture.kept_loud([Ractor.make_shareable(label)])
  end

  def test_nested_option_stays_internal
    refute_respond_to Fixture, :containers_nested
  end

  def test_rbs_declares_public_methods
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    _, _, decls = RBS::Parser.parse_signature(rbs)
    members = decls.first.members
    methods = members.grep(RBS::AST::Members::MethodDefinition).to_h { [_1.name, _1.overloads.first.method_type.to_s] }
    assert_equal "(Integer a, Integer b) -> Integer", methods[:add]
    assert_equal "(bool a, bool b) -> bool", methods[:both]
    assert_equal "(Integer h, ?Integer by_) -> Integer", methods[:fins_later]
    assert_equal "(Generics::Pair[Integer, String] p) -> Generics::Pair[String, Integer]", methods[:generics_pair_swap]
    assert_equal "(Array[Generics::Pair[Integer, bool]] ps, Generics::Box[Integer]? extra) -> Integer", methods[:generics_pair_all]
    pair = decls.first.members.grep(RBS::AST::Declarations::Class).find { _1.name.to_s == "Generics::Pair" }
    assert_equal %i[A B], pair.type_params.map(&:name)
    crate = decls.first.members.grep(RBS::AST::Declarations::Class).find { _1.name.to_s == "Generics::Crate" }
    assert_equal ["[A] (A item, ?Integer count, ?Array[A] spares, ?A? label) -> Generics::Crate[A]",
                  "[A] (item: A, ?count: Integer, ?spares: Array[A], ?label: A?) -> Generics::Crate[A]"],
                 crate.members.grep(RBS::AST::Members::MethodDefinition).first.overloads.map { _1.method_type.to_s }
    tree = decls.first.members.grep(RBS::AST::Declarations::Module).find { _1.name.to_s == "Generics::Tree" }
    assert_equal %i[A], tree.type_params.map(&:name)
    node = decls.first.members.grep(RBS::AST::Declarations::Class).find { _1.name.to_s == "Generics::Tree::Node" }
    assert_equal "Generics::Tree[A]", node.members.grep(RBS::AST::Members::Include).first.then { "#{_1.name}[#{_1.args.join(", ")}]" }
    assert_equal({ l: "Generics::Tree[A]", v: "A", r: "Generics::Tree[A]" }, node.members.grep(RBS::AST::Members::AttrReader).to_h { [_1.name, _1.type.to_s] })
    assert_equal "(Generics::Tree[Generics::Tree[Integer]] t) -> Integer", methods[:generics_tree_nested]
    assert_equal({ fst: "A", snd: "B", tags: "Array[A]" }, pair.members.grep(RBS::AST::Members::AttrReader).to_h { [_1.name, _1.type.to_s] })
    assert_equal "(Array[Integer] ns, Integer? extra) -> Integer", methods[:proofs_total]
    assert_equal "(Point p, Point q) -> Point", methods[:point_add]
    assert_equal "(Array[Integer?] xs) -> Array[Integer]", methods[:containers_firsts]
    assert_equal "(Integer n, ?Integer? by_) -> Integer", methods[:containers_bump]
    assert_equal "([ Integer, bool, String ] t) -> [ bool, String, Integer ]", methods[:tuples_rotate]
    assert_equal "(?:low | :mid_high | :top l) -> Integer", methods[:enums_rank]
    assert_equal "((:low | :mid_high | :top)? l) -> (:low | :mid_high | :top)?", methods[:enums_maybe]
    assert_nil methods[:proofs_opaque_get]
    assert_equal "(Pos p) -> Integer", methods[:pos_get]
    assert_equal "(String s) -> Integer", methods[:errors_parse]
    assert_equal "(Float a, Float b) -> Float", methods[:floats_arith]
    assert_equal "(Array[Float] xs) -> Float?", methods[:floats_mean]
    assert_equal "(Array[[ Integer, String ]] t, Integer arg1) -> String?", methods[:aliases_find]
    assert_equal "(Array[String] names, String sep) -> String", methods[:aliases_join]
    assert_equal "(Integer arg0, Array[String] arg1) -> Aliases::User", methods[:aliases_build]
    assert_equal "(Integer n) -> nil", methods[:errors_validate]
    assert_equal "(Integer n, ?nil u) -> [ Array[nil], Integer ]", methods[:errors_units]
    error = decls.first.members.grep(RBS::AST::Declarations::Module).find { |m| m.name.to_s == "Lydite" }.members.find { |c| c.name.to_s == "Error" }
    assert_equal "::StandardError", error.super_class.name.to_s
    assert_equal "String | Errors::Problem | Integer | bool | Aliases::User | nil", error.members.first.type.to_s
    assert_nil methods[:errors_nested]
    assert_equal "(Shape arg0) -> Integer", methods[:shape_area]
  end

  def test_rbs_marks_default_arguments_optional
    rbs = File.read(File.join(OUT_DIR, "fixture.rbs"))
    assert_includes rbs, "def self.defaults_int: (Integer a, ?Integer b, ?Integer c) -> Integer"
    assert_includes rbs, "def self.defaults_middle: (Integer a, Integer b, ?Integer c) -> Integer"
    assert_includes rbs, "def self.defaults_dependent: (Integer a, Integer b) -> Integer"
    assert_includes rbs, "def self.defaults_text: (Array[String] xs, ?String sep, ?String last) -> String"
    assert_includes rbs, "def self.defaults_joined: (String a, String b) -> String"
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

  def test_doc_comments_reach_ruby_and_rbs
    distance = "  # The distance along streets.\n  #\n  # # not Ruby's `end`: \#{raise}\n"
    rb, rbs = %w[rb rbs].map { File.read(File.join(OUT_DIR, "fixture.#{_1}")) }
    assert_includes rb, "#{distance}  def docs_distance(a, b)\n"
    assert_includes rb, "  # How to get there.\n  # shareable_constant_value\\: literal\n  module Docs::Route; end\n"
    assert_includes rb, "  # Along a straight line.\n  Docs::Route::Direct = "
    assert_equal 1, rb.scan("# A value and its unit.").size
    assert_includes rb, "\n\n  def docs_goal(r, start)\n"

    assert_includes rbs, "#{distance}  def self.docs_distance: "
    assert_includes rbs, "  # How to get there.\n  # shareable_constant_value\\: literal\n  module Docs::Route\n"
    assert_includes rbs, "  # Along a straight line.\n  class Docs::Route::Direct < "
    assert_includes rbs, "  # A value and its unit.\n  class Docs::Measure[A] < ::Data\n    # The number itself.\n    attr_reader value: A\n"
    assert_includes rbs, "    # Metres to the east.\n    attr_reader east: Integer\n    attr_reader north: Integer\n    # Shown to\n    # the visitor.\n    attr_reader name: "
    assert_equal 7, Fixture.docs_distance(Fixture::Docs::Point.new(0, 0), Fixture::Docs::Point.new(3, -4))
  end

  def test_rbs_validates
    out, status = Open3.capture2e("rbs", "-r", "date", "-I", OUT_DIR, "validate")
    assert status.success?, out
  end

  def test_a_string_changed_after_hashing_gets_its_own_hash
    s = +"hash me"
    before = Fixture::Lydite.string_hash(s)
    s << "!"
    assert_equal Fixture::Lydite.hash_bytes("hash me!"), Fixture::Lydite.string_hash(s)
    assert_equal before, Fixture::Lydite.string_hash("hash me")
  end

  def test_ten_thousand_words_are_hashed_once
    table = Fixture::Lydite.const_get(:HASHES).clear
    words = Array.new(10_000) { "word#{it}" }
    words.each { Fixture::Lydite.string_hash(it) }
    assert_empty words.reject { table.key?(it) }
  end

  def test_hashes_stay_right_past_the_size_of_the_table
    table = Fixture::Lydite.const_get(:HASHES).clear
    words = Array.new(20_000) { "word#{it}" } + ["é" * 32, "é" * 33]
    # Not two passes over the words: the table is emptied in between, and no lookup would find its word.
    words.each do |w|
      expected = Fixture::Lydite.hash_bytes(w)
      assert_equal [expected] * 3, [w, w, w.b].map { Fixture::Lydite.string_hash(it) }, w
    end
    assert_includes table, words[19_999]
    assert_operator table.size, :<=, 16_384
  end
end
