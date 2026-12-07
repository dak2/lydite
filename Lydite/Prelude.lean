import Lydite.Helpers

namespace Lydite.Prelude

structure Extern where
  c : String
  ruby : String
  helpers : List Helper := []

def ext (c ruby : String) (helpers : List Helper := []) : Extern := { c, ruby, helpers }

def hexMask (bits : Nat) : String := "0x" ++ "".pushn 'f' (bits / 4)

-- Not hand-written per width: the five unsigned types share every operation, differing only in the mask.
def uintExterns (t : String) (bits : Nat) : List Extern :=
  let m := hexMask bits
  let widths := [("uint8", 8), ("uint16", 16), ("uint32", 32), ("uint64", 64), ("usize", 64)]
  [ ext s!"lean_{t}_of_nat" s!"#1 & {m}",
    ext s!"lean_{t}_of_nat_mk" "#1",
    ext s!"lean_{t}_to_nat" "#1",
    ext s!"lean_bool_to_{t}" "#1",
    ext s!"lean_{t}_add" s!"(#1 + #2) & {m}",
    ext s!"lean_{t}_sub" s!"(#1 - #2) & {m}",
    ext s!"lean_{t}_mul" s!"(#1 * #2) & {m}",
    ext s!"lean_{t}_div" "#2.zero? ? 0 : #1 / #2",
    ext s!"lean_{t}_mod" "#2.zero? ? #1 : #1 % #2",
    ext s!"lean_{t}_neg" s!"-#1 & {m}",
    ext s!"lean_{t}_land" "#1 & #2",
    ext s!"lean_{t}_lor" "#1 | #2",
    ext s!"lean_{t}_xor" "#1 ^ #2",
    ext s!"lean_{t}_complement" s!"#1 ^ {m}",
    -- Not shifting by the raw amount: Lean reduces it modulo the width.
    ext s!"lean_{t}_shift_left" s!"(#1 << (#2 % {bits})) & {m}",
    ext s!"lean_{t}_shift_right" s!"#1 >> (#2 % {bits})",
    ext s!"lean_{t}_log2" "#1.zero? ? 0 : #1.bit_length - 1",
    ext s!"lean_{t}_dec_eq" "#1 == #2 ? 1 : 0",
    ext s!"lean_{t}_dec_lt" "#1 < #2 ? 1 : 0",
    ext s!"lean_{t}_dec_le" "#1 <= #2 ? 1 : 0" ] ++
  (widths.filter (·.1 != t)).map fun (u, ubits) =>
    ext s!"lean_{t}_to_{u}" (if ubits < bits then s!"#1 & {hexMask ubits}" else "#1")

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
] ++ uintExterns "uint8" 8 ++ uintExterns "uint16" 16 ++ uintExterns "uint32" 32 ++
  -- Not the host's word size: output must not depend on where Lydite ran, so USize is always 64 bits.
  uintExterns "uint64" 64 ++ uintExterns "usize" 64 ++ [ext "lean_system_platform_nbits" "64"]

def find? (c : String) : Option Extern := externs.find? (·.c == c)

end Lydite.Prelude
