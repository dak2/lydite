namespace Lydite.Prelude

def externs : List (String × String) := [
  ("lean_nat_add", "#1 + #2"),
  ("lean_nat_sub", "#1 > #2 ? #1 - #2 : 0"),
  ("lean_nat_mul", "#1 * #2"),
  ("lean_nat_div", "#2.zero? ? 0 : #1 / #2"),
  ("lean_nat_mod", "#2.zero? ? #1 : #1 % #2"),
  ("lean_nat_pow", "#1**#2"),
  ("lean_nat_gcd", "#1.gcd(#2)"),
  ("lean_nat_log2", "#1.zero? ? 0 : #1.bit_length - 1"),
  ("lean_nat_pred", "#1.zero? ? 0 : #1 - 1"),
  ("lean_nat_land", "#1 & #2"),
  ("lean_nat_lor", "#1 | #2"),
  ("lean_nat_lxor", "#1 ^ #2"),
  ("lean_nat_shiftl", "#1 << #2"),
  ("lean_nat_shiftr", "#1 >> #2"),
  -- Not true/false: IR Bool is a u8 that generated code compares with 0 and 1.
  ("lean_nat_dec_eq", "#1 == #2 ? 1 : 0"),
  ("lean_nat_dec_lt", "#1 < #2 ? 1 : 0"),
  ("lean_nat_dec_le", "#1 <= #2 ? 1 : 0")
]

end Lydite.Prelude
