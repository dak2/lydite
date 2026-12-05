# frozen_string_literal: true

module Lydite
  module Runtime
    def lean_string_append(a, b) = (a + b).freeze
    def lean_string_mk(chars) = list_to_a(chars).pack("U*").freeze
    def lean_string_of_usize(n) = n.to_s.freeze
    def lean_usize_of_nat(n) = n & USIZE_MASK
    def lean_system_platform_nbits(_unit) = 64

    USIZE_MASK = (1 << 64) - 1
  end
end
