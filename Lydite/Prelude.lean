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
  ext "lean_array_to_list" "Lydite.list_of(#1)" [.listOf],
  ext "lean_array_mk" "Lydite.array_of(#1)" [.arrayOf],
  ext "lean_mk_array" "Array.new(#1, Lydite.shared(#2))" [.shared],
  ext "lean_array_get_size" "#1.size",
  ext "lean_array_size" "#1.size",
  ext "lean_array_fget" "Lydite.shared(#1[#2])" [.shared],
  ext "lean_array_uget" "Lydite.shared(#1[#2])" [.shared],
  -- Not `shared`: a borrowed element gets an `inc`, which freezes it, before anything can keep it.
  ext "lean_array_fget_borrowed" "#1[#2]",
  ext "lean_array_uget_borrowed" "#1[#2]",
  ext "lean_array_fset" "Lydite.own(#1).tap { |a| a[#2] = #3 }" [.own],
  ext "lean_array_uset" "Lydite.own(#1).tap { |a| a[#2] = #3 }" [.own],
  -- Not Lean's print-and-continue when out of bounds: `fetch` raises IndexError, so a Ruby caller
  -- never gets a made-up default value.
  ext "lean_array_set" "Lydite.own(#1).tap { |a| a.fetch(#2); a[#2] = #3 }" [.own],
  ext "lean_array_get" "Lydite.shared(#2.fetch(#3))" [.shared],
  ext "lean_array_get_borrowed" "#2.fetch(#3)",
  ext "lean_array_propagate_mark" "#2",
  ext "lean_array_pop" "Lydite.own(#1).tap(&:pop)" [.own],
  ext "lean_array_fswap" "Lydite.own(#1).tap { |a| a[#2], a[#3] = a[#3], a[#2] }" [.own],
  ext "lean_array_swap" "#2 < #1.size && #3 < #1.size ? Lydite.own(#1).tap { |a| a[#2], a[#3] = a[#3], a[#2] } : #1" [.own],
  -- Not `<<`: a Ruby String may be a frozen literal or held elsewhere, so it is never changed in place.
  ext "lean_string_append" "#1 + #2",
  ext "lean_string_push" "#1 + [#2].pack(\"U\")",
  ext "lean_string_mk" "Lydite.array_of(#1).pack(\"U*\")" [.arrayOf],
  ext "lean_string_length" "#1.length",
  ext "lean_string_of_usize" "#1.to_s",
  -- Not Lean's print-and-continue: a Ruby caller should not get the type's default value in place
  -- of a result.
  ext "lean_panic_fn_borrowed" "raise(Lydite::Panic, #2)" [.panic],
  ext "lean_string_utf8_byte_size" "#1.bytesize",
  ext "lean_string_dec_eq" "#1 == #2 ? 1 : 0",
  -- Not a per-character loop: UTF-8 byte order is code point order, which is how Lean compares.
  ext "lean_string_dec_lt" "#1 < #2 ? 1 : 0",
  ext "lean_string_compare" "(#1 <=> #2) + 1",
  -- Not character indexes: a Lean position counts UTF-8 bytes.
  ext "lean_string_utf8_get" "Lydite.char_at(#1, #2)" [.charAt],
  ext "lean_string_utf8_get_fast" "Lydite.char_at(#1, #2)" [.charAt],
  ext "lean_string_utf8_next" "Lydite.next_pos(#1, #2)" [.nextPos],
  ext "lean_string_utf8_next_fast" "Lydite.next_pos(#1, #2)" [.nextPos],
  ext "lean_string_utf8_prev" "Lydite.prev_pos(#1, #2)" [.prevPos],
  ext "lean_string_utf8_at_end" "#2 >= #1.bytesize ? 1 : 0",
  ext "lean_string_is_valid_pos" "Lydite.char_start?(#1, #2) || #2 == #1.bytesize ? 1 : 0" [.charStart],
  ext "lean_string_utf8_extract" "Lydite.extract(#1, #2, #3)" [.extract],
  ext "lean_string_utf8_extract_fast" "Lydite.extract(#1, #2, #3)" [.extract],
  ext "lean_string_utf8_set" "Lydite.string_set(#1, #2, #3)" [.stringSet],
  ext "lean_string_get_byte_fast" "#1.getbyte(#2)",
  ext "lean_string_uget_byte_fast" "#1.getbyte(#2)",
  ext "lean_string_memcmp" "#1.byteslice(#3, #5) == #2.byteslice(#4, #5) ? 1 : 0",
  ext "lean_obj_tag_nat" "Lydite.tag(#1)" [.tag],
  -- Not Ruby's `hash`: it differs per process, and Lean's value decides HashMap iteration order.
  ext "lean_string_hash" "Lydite.string_hash(#1)" [.stringHash],
  ext "lean_uint64_mix_hash" "Lydite.mix_hash(#1, #2)" [.mixHash],
  ext "lean_string_propagate_mark" "#2"
] ++ uintExterns "uint8" 8 ++ uintExterns "uint16" 16 ++ uintExterns "uint32" 32 ++
  -- Not the host's word size: output must not depend on where Lydite ran, so USize is always 64 bits.
  uintExterns "uint64" 64 ++ uintExterns "usize" 64 ++ [ext "lean_system_platform_nbits" "64"]

def find? (c : String) : Option Extern := externs.find? (·.c == c)

end Lydite.Prelude
