# frozen_string_literal: true

require "test_helper"
require "rbconfig"
require "json"
require "tmpdir"
require "fileutils"

class ExamplesTest < Minitest::Test
  def test_shop_example_prints_its_expected_output = check_example("Shop")

  def test_booking_example_prints_its_expected_output = check_example("Booking")

  def test_booking_schedule_agrees_with_comparing_every_pair
    schedule, reservation, slot = load_booking.then { [_1::Schedule, _1::Reservation, _1::Slot] }
    accepts = lambda do |items|
      schedule.new(items:, next_id: 100).items == items
    rescue ArgumentError
      false
    end
    book = ->(id, room, start, stop) { reservation.new(id:, room:, guest: "g", slot: slot.new(start:, stop:)) }
    random = Random.new(7)
    seen = Hash.new(0)
    2000.times do
      ids = random.rand(3).zero? ? Array.new(5) { random.rand(12) } : (0..11).to_a.sample(5, random:)
      items = ids.take(random.rand(6)).map do |id|
        start = random.rand(-15..15)
        book.(id, ["", "O", "Oak", "Oé"].sample(random:), start, start + random.rand(1..6))
      end
      apart = items.combination(2).all? do |a, b|
        a.id != b.id && (a.room != b.room || a.slot.stop <= b.slot.start || b.slot.stop <= a.slot.start)
      end
      seen[apart] += 1
      assert_equal apart, accepts.(items), items.inspect
    end
    assert_operator seen.values.min, :>, 300
  end

  def test_booking_calls_give_the_same_results_however_a_schedule_was_passed_before
    booking = load_booking
    key = :"Booking::Lydite.memo"
    threads = Array.new(4) do |seed|
      Thread.new do
        random = Random.new(seed)
        states = [booking.empty]
        Array.new(300) do |i|
          state = states.sample(random:)
          room = %w[A B].sample(random:)
          start = random.rand(100)
          slot = booking::Slot.new(start:, stop: start + 1 + random.rand(9))
          call = [[:reserve, state, room, "g#{i}", slot], [:cancel, state, random.rand(1..9)], [:agenda, state, room],
                  [:openings, state, room, 0, 100, 3]].sample(random:)
          results = [false, true].map do |forget|
            Thread.current[key] = nil if forget
            booking.public_send(*call)
          rescue booking::Lydite::Error => e
            e.value
          end
          states << results[0] if results[0].is_a?(booking::Schedule)
          results
        end
      end
    end
    pairs = threads.flat_map(&:value)
    pairs.each { |remembered, converted| assert_equal converted, remembered }
    assert_operator pairs.count { |r, _| r.is_a?(booking::Schedule) }, :>, 200
  end

  def test_booking_loads_many_reservations_without_comparing_every_pair
    booking = load_booking
    # Not a time limit: CI machines vary. The name shows that the pairwise default was not picked.
    refute_includes booking::LEAN_NAMES.values, "List.instDecidablePairwise"
    items = Array.new(10_000) do |i|
      booking::Reservation.new(id: i, room: "R#{i % 20}", guest: "g", slot: booking::Slot.new(start: i, stop: i + 20))
    end.shuffle(random: Random.new(1))
    build = ->(rows) { Fiber.new { booking::Schedule.new(items: rows, next_id: 10_000) }.resume }
    assert_equal items, build.(items).items
    late = items.index { _1.id == 9_999 }
    [{ id: 0 }, { slot: booking::Slot.new(start: 9_978, stop: 9_980) }].each do |change|
      rows = items.dup
      rows[late] = rows[late].with(**change)
      assert_raises(ArgumentError) { build.(rows) }
    end
  end

  def load_booking
    dir = File.expand_path("../examples/booking", __dir__)
    out, status = Open3.capture2e(LYDITE, "compile", "Booking", "-o", "out", "--strict", chdir: dir)
    assert status.success?, out
    require File.join(dir, "out/booking")
    Booking
  end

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
