# frozen_string_literal: true

require "test_helper"
require "shape"
require "rbconfig"

FIXTURE_RB = File.join(OUT_DIR, "fixture.rb")
if ENV["LYDITE_LOOPS"]
  eval File.read(FIXTURE_RB, encoding: "UTF-8").gsub("if depth == 64\n", "if depth == 1\n"), TOPLEVEL_BINDING, FIXTURE_RB
else
  require FIXTURE_RB
end

class DifferentialTest < Minitest::Test
  JSON.parse(File.read(File.join(OUT_DIR, "cases.json"))).fetch("cases").each_with_index do |c, i|
    define_method("test_#{i}_#{c["fn"]}") do
      args = c["args"].map { Shape.encode(_1["value"], _1["shape"]) }
      result = Fixture.public_send(Fixture::ENTRYPOINTS.fetch(c["fn"]), *args)
      assert_equal c["result"]["value"], Shape.decode(result, c["result"]["shape"]),
        "#{c["fn"]}(#{c["args"].map { _1["value"] }.join(", ")})"
    end
  end

  # Not long inputs for every case: moving the switch from plain calls to loops to depth 1 runs the loops on short ones.
  unless ENV["LYDITE_LOOPS"]
    def test_loops_agree_with_native_lean
      assert_operator File.read(FIXTURE_RB, encoding: "UTF-8").scan("if depth == 64\n").size, :>, 20
      out, status = Open3.capture2e({ "LYDITE_LOOPS" => "1" }, RbConfig.ruby, "-EUTF-8", "-I", __dir__, __FILE__)
      assert status.success?, out[-3000..] || out
    end
  end
end
