# frozen_string_literal: true

require "test_helper"
require "shape"
require File.join(OUT_DIR, "fixture.rb")

class DifferentialTest < Minitest::Test
  JSON.parse(File.read(File.join(OUT_DIR, "cases.json"))).fetch("cases").each_with_index do |c, i|
    define_method("test_#{i}_#{c["fn"]}") do
      args = c["args"].map { Shape.encode(_1["value"], _1["shape"]) }
      result = Fixture.public_send(Fixture::ENTRYPOINTS.fetch(c["fn"]), *args)
      assert_equal c["result"]["value"], Shape.decode(result, c["result"]["shape"]),
        "#{c["fn"]}(#{c["args"].map { _1["value"] }.join(", ")})"
    end
  end
end
