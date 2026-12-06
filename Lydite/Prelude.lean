import Lydite.Helpers

namespace Lydite.Prelude

structure Extern where
  c : String
  ruby : String
  helpers : List Helper := []

def ext (c ruby : String) (helpers : List Helper := []) : Extern := { c, ruby, helpers }

def externs : List Extern := [
  ext "lean_nat_add" "#1 + #2",
  ext "lean_nat_sub" "#1 > #2 ? #1 - #2 : 0",
  ext "lean_nat_mul" "#1 * #2",
  ext "lean_nat_div" "#2.zero? ? 0 : #1 / #2",
  ext "lean_nat_mod" "#2.zero? ? #1 : #1 % #2",
  ext "lean_nat_pow" "#1**#2",
  ext "lean_nat_gcd" "#1.gcd(#2)",
  ext "lean_nat_log2" "#1.zero? ? 0 : #1.bit_length - 1",
  ext "lean_nat_pred" "#1.zero? ? 0 : #1 - 1",
  ext "lean_nat_land" "#1 & #2",
  ext "lean_nat_lor" "#1 | #2",
  ext "lean_nat_lxor" "#1 ^ #2",
  ext "lean_nat_shiftl" "#1 << #2",
  ext "lean_nat_shiftr" "#1 >> #2",
  -- Not true/false: IR Bool is a u8 that generated code compares with 0 and 1.
  ext "lean_nat_dec_eq" "#1 == #2 ? 1 : 0",
  ext "lean_nat_dec_lt" "#1 < #2 ? 1 : 0",
  ext "lean_nat_dec_le" "#1 <= #2 ? 1 : 0",
  ext "lean_nat_to_int" "#1",
  ext "lean_int_neg_succ_of_nat" "-#1 - 1",
  ext "lean_nat_abs" "#1.abs",
  ext "lean_int_neg" "-#1",
  ext "lean_int_add" "#1 + #2",
  ext "lean_int_sub" "#1 - #2",
  ext "lean_int_mul" "#1 * #2",
  -- Not Ruby's `/` and `%` alone: they floor, while Lean's `/` and `%` are Euclidean (0 ≤ r).
  ext "lean_int_ediv" "#2.zero? ? 0 : #2 > 0 ? #1 / #2 : -(#1 / -#2)",
  ext "lean_int_emod" "#2.zero? ? #1 : #1 % #2.abs",
  -- Not `/`: `Int.tdiv` and `Int.tmod` round toward zero, like `remainder`.
  ext "lean_int_div" "#2.zero? ? 0 : (#1 - #1.remainder(#2)) / #2",
  ext "lean_int_mod" "#2.zero? ? #1 : #1.remainder(#2)",
  ext "lean_int_div_exact" "#2.zero? ? 0 : (#1 - #1.remainder(#2)) / #2",
  ext "lean_int_dec_eq" "#1 == #2 ? 1 : 0",
  ext "lean_int_dec_lt" "#1 < #2 ? 1 : 0",
  ext "lean_int_dec_le" "#1 <= #2 ? 1 : 0",
  ext "lean_int_dec_nonneg" "#1 >= 0 ? 1 : 0",
  -- Not always copying on push: a frozen Array is one that may be shared (see `inc` in Emit).
  ext "lean_mk_empty_array_with_capacity" "[]",
  ext "lean_array_push" "#1.frozen? ? [*#1, #2] : #1.push(#2)",
  ext "lean_array_to_list" "Lydite.list_of(#1)" [.listOf]
]

def find? (c : String) : Option Extern := externs.find? (·.c == c)

end Lydite.Prelude
