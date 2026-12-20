# frozen_string_literal: true

require "test_helper"

PROGRAMS = JSON.parse(File.read(File.join(OUT_DIR, "programs.json")))
PROGRAMS.map { _1["fn"].split(".").first(2) }.uniq.each do |parts|
  require File.join(OUT_DIR, *parts.map { _1.sub(/\A./, &:downcase) }) + ".rb"
end

class ProgramsTest < Minitest::Test
  PROGRAMS.each do |w|
    mod = Object.const_get(w["fn"].split(".").first(2).join("::"))
    w["results"].each do |n, want|
      define_method("test_#{w["fn"]}_#{n}") do
        assert_equal want, mod.public_send(mod::ENTRYPOINTS.fetch(w["fn"]), n)
      end
    end
  end
end
