# frozen_string_literal: true

require "json"
require_relative "out/booking"

class Desk
  def self.load(path)
    return new(path, Booking.empty) unless File.exist?(path)

    data = JSON.parse(File.read(path, encoding: "UTF-8"), symbolize_names: true)
    items = data[:bookings].map do |r|
      Booking::Reservation.new(**r.slice(:id, :room, :guest), slot: Booking::Slot.new(start: r[:start], stop: r[:stop]))
    end
    # Not trusting the file: `new` raises ArgumentError if it holds a double booking.
    new(path, Booking::Schedule.new(items:, next_id: data[:next_id]))
  end

  def initialize(path, schedule)
    @path = path
    @schedule = schedule
  end

  def reserve(room:, guest:, from:, to:)
    id = @schedule.next_id
    # Not `to_i` for the end: it drops a fraction of a second that the guest still has the room.
    commit Booking.reserve(@schedule, room, guest, Booking::Slot.new(start: from.to_i, stop: to.ceil.to_i))
    id
  end

  def cancel(id) = commit(Booking.cancel(@schedule, id))

  def agenda(room) = Booking.agenda(@schedule, room).map { [*times(_1.slot), _1.guest] }

  def openings(room, from:, to:, minutes:)
    Booking.openings(@schedule, room, from.ceil.to_i, to.to_i, minutes * 60).map { times(_1) }
  end

  private

  def times(slot) = [Time.at(slot.start).utc, Time.at(slot.stop).utc]

  def commit(schedule)
    rows = schedule.items.map { |r| { id: r.id, room: r.room, guest: r.guest, start: r.slot.start, stop: r.slot.stop } }
    File.write("#{@path}.new", JSON.pretty_generate(next_id: schedule.next_id, bookings: rows))
    File.rename("#{@path}.new", @path)
    @schedule = schedule
  end
end
