# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "tmpdir"

OUT_DIR = File.expand_path("../tmp", __dir__)
FIXTURE_DIR = File.expand_path("lean", __dir__)
LYDITE = File.expand_path(ENV["LYDITE"] || "../.lake/build/bin/lydite", __dir__)
