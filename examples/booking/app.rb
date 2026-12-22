# frozen_string_literal: true

require "tmpdir"
require_relative "desk"

def at(hour, min = 0) = Time.utc(2026, 12, 24, hour, min)
def show(times) = times.map { _1.strftime("%H:%M") }.join("-")

Dir.mktmpdir do |dir|
  path = File.join(dir, "bookings.json")
  desk = Desk.load(path)
  desk.reserve(room: "Oak", guest: "Aki", from: at(10), to: at(11))
  desk.reserve(room: "Oak", guest: "Ben", from: at(11), to: at(12, 30))
  desk.reserve(room: "Elm", guest: "Chie", from: at(10, 30), to: at(11, 30))

  begin
    desk.reserve(room: "Oak", guest: "Dai", from: at(12), to: at(13))
  rescue Booking::Lydite::Error => e
    case e.value
    in Booking::Refusal::Taken[other:] then puts "refused: #{other.guest} has #{other.room}"
    in Booking::Refusal::UnknownId[id:] then puts "refused: no booking #{id}"
    end
  end

  begin
    desk.reserve(room: "Oak", guest: "Dai", from: at(15), to: at(14))
  rescue ArgumentError => e
    puts "refused: #{e.message}"
  end

  puts "openings: #{desk.openings("Oak", from: at(9), to: at(18), minutes: 60).map { show(_1) }.join(", ")}"
  desk.cancel(1)

  desk = Desk.load(path)
  desk.agenda("Oak").each { |from, to, guest| puts "Oak #{show([from, to])} #{guest}" }

  data = JSON.parse(File.read(path))
  data["bookings"] << data["bookings"].last.merge("id" => 1)
  File.write(path, JSON.generate(data))
  begin
    Desk.load(path)
  rescue ArgumentError => e
    puts "corrupt file: #{e.message}"
  end
end
