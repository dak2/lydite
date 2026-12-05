# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "tmpdir"

OUT_DIR = File.expand_path("../tmp", __dir__)
FIXTURE_DIR = File.expand_path("lean", __dir__)
