# frozen_string_literal: true

module Lydite
  module Runtime
    def lean_nat_add(a, b) = a + b
    def lean_nat_sub(a, b) = a > b ? a - b : 0
    def lean_nat_mul(a, b) = a * b
    def lean_nat_div(a, b) = b.zero? ? 0 : a / b
    def lean_nat_div_exact(a, b) = lean_nat_div(a, b)
    def lean_nat_mod(a, b) = b.zero? ? a : a % b
    def lean_nat_pow(a, b) = a**b
    def lean_nat_gcd(a, b) = a.gcd(b)
    def lean_nat_log2(a) = a.zero? ? 0 : a.bit_length - 1
    def lean_nat_pred(a) = a.zero? ? 0 : a - 1
    def lean_nat_land(a, b) = a & b
    def lean_nat_lor(a, b) = a | b
    def lean_nat_lxor(a, b) = a ^ b
    def lean_nat_shiftl(a, b) = a << b
    def lean_nat_shiftr(a, b) = a >> b
    def lean_nat_dec_eq(a, b) = a == b ? 1 : 0
    def lean_nat_dec_lt(a, b) = a < b ? 1 : 0
    def lean_nat_dec_le(a, b) = a <= b ? 1 : 0
  end
end
