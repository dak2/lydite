# frozen_string_literal: true

require "test_helper"
require "shape"
require "json"

require File.join(TMP_DIR, "fixture.rb")

class DifferentialTest < Minitest::Test
  F = Lydite::Generated::Fixture

  JSON.parse(File.read(File.join(TMP_DIR, "cases.json"))).fetch("cases").each_with_index do |c, i|
    define_method("test_#{i}_#{c["fn"]}") do
      args = c["args"].map { Shape.encode(_1["value"], _1["shape"]) }
      result = F.public_send(F::ENTRYPOINTS.fetch(c["fn"]), *args)
      assert_equal c["result"]["value"], Shape.decode(result, c["result"]["shape"]), "#{c["fn"]}(#{c["args"].map { _1["value"] }.join(", ")})"
    end
  end
end
