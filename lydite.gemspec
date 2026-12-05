# frozen_string_literal: true

require_relative "lib/lydite/version"

Gem::Specification.new do |spec|
  spec.name = "lydite"
  spec.version = Lydite::VERSION
  spec.authors = ["dak2"]
  spec.summary = "Run Lean-verified functions as plain Ruby"
  spec.homepage = "https://github.com/dak2/lydite"
  spec.required_ruby_version = ">= 4.0"
  spec.files = Dir["lib/**/*.rb"]
end
