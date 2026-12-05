# frozen_string_literal: true

module Lydite
  module Runtime
    # Not true/false: IR Bool is a u8 that generated code compares with 0 and 1.
    def lean_strict_and(a, b) = a & b
    def lean_strict_or(a, b) = a | b
  end
end
