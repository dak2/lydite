# frozen_string_literal: true

require "test_helper"
require File.join(OUT_DIR, "fixture.rb")

class DifferentialTest < Minitest::Test
  def self.encode(value, shape) = shape == "bool" ? (value ? 1 : 0) : value
  def self.decode(value, shape) = shape == "bool" ? value == 1 : value

  JSON.parse(File.read(File.join(OUT_DIR, "cases.json"))).fetch("cases").each_with_index do |c, i|
    define_method("test_#{i}_#{c["fn"]}") do
      args = c["args"].map { self.class.encode(_1["value"], _1["shape"]) }
      result = Fixture.public_send(Fixture::ENTRYPOINTS.fetch(c["fn"]), *args)
      assert_equal c["result"]["value"], self.class.decode(result, c["result"]["shape"]),
        "#{c["fn"]}(#{c["args"].map { _1["value"] }.join(", ")})"
    end
  end
end
