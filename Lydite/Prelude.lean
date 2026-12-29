import Lean.Data.Name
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
  -- Not a plain mask at 64 bits: the mask is a Bignum, so `&` allocates even when the value already fits.
  [ ext s!"lean_{t}_of_nat" (if bits < 64 then s!"#1 & {m}" else s!"(#1 <= {m} ? #1 : #1 & {m})"),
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

-- Not a negative Integer: IR passes a signed integer as its two's complement bits, as `UIntN`.
def sintExterns (t : String) (bits : Nat) : List Extern :=
  let m := hexMask bits
  let sign := s!"0x8{"".pushn '0' (bits / 4 - 1)}"
  let signed (x : String) := s!"(({x} ^ {sign}) - {sign})"
  let widths := [("int8", 8), ("int16", 16), ("int32", 32), ("int64", 64), ("isize", 64)]
  [ ext s!"lean_{t}_of_nat" s!"#1 & {m}",
    ext s!"lean_{t}_of_int" s!"#1 & {m}",
    -- Not `lean_int64_to_int`: in lean.h that one takes a C `int64_t`, not an `Int64`.
    ext (if t == "int64" then "lean_int64_to_int_sint" else s!"lean_{t}_to_int") (signed "#1"),
    ext s!"lean_bool_to_{t}" "#1",
    ext s!"lean_{t}_to_float" s!"{signed "#1"}.to_f",
    -- Not Ruby's FloatDomainError: C saturates and maps NaN to 0.
    ext s!"lean_float_to_{t}" s!"#1.nan? ? 0 : #1.clamp(-{sign}, {sign} - 1).to_i & {m}",
    ext s!"lean_{t}_add" s!"(#1 + #2) & {m}",
    ext s!"lean_{t}_sub" s!"(#1 - #2) & {m}",
    ext s!"lean_{t}_mul" s!"(#1 * #2) & {m}",
    -- Not Ruby's `/` and `%`: they round down, Lean's fixed-width division rounds toward zero.
    ext s!"lean_{t}_div" s!"#2.zero? ? 0 : ({signed "#1"} - {signed "#1"}.remainder({signed "#2"})) / {signed "#2"} & {m}",
    ext s!"lean_{t}_mod" s!"#2.zero? ? #1 : {signed "#1"}.remainder({signed "#2"}) & {m}",
    ext s!"lean_{t}_neg" s!"-#1 & {m}",
    ext s!"lean_{t}_abs" s!"{signed "#1"}.abs & {m}",
    ext s!"lean_{t}_land" "#1 & #2",
    ext s!"lean_{t}_lor" "#1 | #2",
    ext s!"lean_{t}_xor" "#1 ^ #2",
    ext s!"lean_{t}_complement" s!"#1 ^ {m}",
    -- Not shifting by the raw amount: Lean reduces it modulo the width.
    ext s!"lean_{t}_shift_left" s!"(#1 << ({signed "#2"} % {bits})) & {m}",
    ext s!"lean_{t}_shift_right" s!"({signed "#1"} >> ({signed "#2"} % {bits})) & {m}",
    ext s!"lean_{t}_dec_eq" "#1 == #2 ? 1 : 0",
    ext s!"lean_{t}_dec_lt" s!"{signed "#1"} < {signed "#2"} ? 1 : 0",
    ext s!"lean_{t}_dec_le" s!"{signed "#1"} <= {signed "#2"} ? 1 : 0" ] ++
  (widths.filter (·.1 != t)).map fun (u, ubits) =>
    ext s!"lean_{t}_to_{u}" s!"{signed "#1"} & {hexMask ubits}"

-- Not the exponent as is: `ldexp` rejects one outside a C int, where Lean gives +0 below and keeps only zero,
-- NaN and infinity above.
def scaleb : String :=
  "(#2 < -2**31 ? 0.0 : #2 >= 2**31 ? (#1.zero? ? 0.0 : #1 * ::Float::INFINITY) : ::Math.ldexp(#1, #2.clamp(-10000, 10000)))"

-- Not `Math` alone: outside a function's domain Ruby raises and C returns NaN.
def floatExterns : List Extern :=
  let plain := ["sin", "cos", "tan", "atan", "sinh", "cosh", "tanh", "asinh", "exp", "cbrt"]
  let partialFns := ["asin", "acos", "acosh", "atanh", "log", "log2", "log10"]
  let widths := [("uint8", 8), ("uint16", 16), ("uint32", 32), ("uint64", 64), ("usize", 64)]
  [ ext "lean_float_add" "#1 + #2",
    ext "lean_float_sub" "#1 - #2",
    ext "lean_float_mul" "#1 * #2",
    ext "lean_float_div" "#1 / #2",
    ext "lean_float_negate" "-#1",
    ext "lean_float_decLt" "#1 < #2 ? 1 : 0",
    ext "lean_float_decLe" "#1 <= #2 ? 1 : 0",
    ext "lean_float_beq" "#1 == #2 ? 1 : 0",
    ext "lean_float_to_string" "Lydite.float_str(#1)" [.floatStr],
    ext "lean_float_isnan" "#1.nan? ? 1 : 0",
    ext "lean_float_isfinite" "#1.finite? ? 1 : 0",
    ext "lean_float_isinf" "#1.infinite? ? 1 : 0",
    ext "lean_float_of_bits" "[#1].pack(\"Q\").unpack1(\"D\")",
    -- Not the bits Ruby holds for NaN: Lean reports one NaN, whatever produced it.
    ext "lean_float_to_bits" "(#1.nan? ? 0x7ff8000000000000 : [#1].pack(\"D\").unpack1(\"Q\"))",
    ext "lean_float_scaleb" scaleb,
    ext "lean_float_frexp" "::Math.frexp(#1).then { |f, e| Lydite::Ctor2.new(0, f, e) }" [.ctor],
    ext "lean_float_maximum" "Lydite.float_pick(#1, #2, true, false)" [.floatPick],
    ext "lean_float_minimum" "Lydite.float_pick(#1, #2, false, false)" [.floatPick],
    ext "lean_float_maximum_number" "Lydite.float_pick(#1, #2, true, true)" [.floatPick],
    ext "lean_float_minimum_number" "Lydite.float_pick(#1, #2, false, true)" [.floatPick],
    -- Not `Math.sqrt` alone: it raises below zero and drops the sign of -0.0.
    ext "sqrt" "(#1 > 0 ? ::Math.sqrt(#1) : #1.zero? ? #1 : ::Float::NAN)",
    ext "atan2" "::Math.atan2(#1, #2)",
    ext "exp2" "2.0**#1",
    ext "pow" "Lydite.float_pow(#1, #2)" [.floatPow],
    ext "fma" "Lydite.fma(#1, #2, #3, 53, -1074)" [.fma],
    ext "fabs" "#1.abs",
    ext "ceil" "Lydite.whole(#1) { #1.ceil }" [.whole],
    ext "floor" "Lydite.whole(#1) { #1.floor }" [.whole],
    ext "round" "Lydite.whole(#1) { #1.round }" [.whole] ] ++
  plain.map (fun f => ext f s!"::Math.{f}(#1)") ++
  partialFns.map (fun f => ext f s!"Lydite.domain \{ ::Math.{f}(#1) }" [.domain]) ++
  widths.flatMap fun (t, bits) =>
    [ ext s!"lean_{t}_to_float" "#1.to_f",
      -- Not `to_i` alone: C saturates, and maps NaN and negatives to 0.
      ext s!"lean_float_to_{t}" s!"(#1 >= 0 ? (#1 < 2**{bits} ? #1.to_i : 2**{bits} - 1) : 0)" ]

-- Not single-precision arithmetic in Ruby: a double result rounded once to single precision is what C gives
-- for +, -, *, / and sqrt; Math functions may differ from C's in the last bit.
def float32Externs : List Extern :=
  let f32 (x : String) := s!"Lydite.f32({x})"
  let plain := ["sin", "cos", "tan", "atan", "sinh", "cosh", "tanh", "asinh", "exp", "cbrt"]
  let partialFns := ["asin", "acos", "acosh", "atanh", "log", "log2", "log10"]
  let uints := [("uint8", 8), ("uint16", 16), ("uint32", 32), ("uint64", 64), ("usize", 64)]
  let sints := [("int8", 8), ("int16", 16), ("int32", 32), ("int64", 64), ("isize", 64)]
  -- Not `to_f` first for 64-bit integers: rounding to double and then to single can land one step off.
  let ofInt (x : String) (bits : Nat) :=
    if bits < 64 then (f32 s!"{x}.to_f", [Helper.f32]) else (f32 s!"Lydite.round_float({x}, 24, -149)", [.f32, .roundFloat])
  [ ext "lean_float32_add" (f32 "#1 + #2") [.f32],
    ext "lean_float32_sub" (f32 "#1 - #2") [.f32],
    ext "lean_float32_mul" (f32 "#1 * #2") [.f32],
    ext "lean_float32_div" (f32 "#1 / #2") [.f32],
    ext "lean_float32_negate" "-#1",
    ext "lean_float32_decLt" "#1 < #2 ? 1 : 0",
    ext "lean_float32_decLe" "#1 <= #2 ? 1 : 0",
    ext "lean_float32_beq" "#1 == #2 ? 1 : 0",
    ext "lean_float32_to_string" "Lydite.float_str(#1)" [.floatStr],
    ext "lean_float32_isnan" "#1.nan? ? 1 : 0",
    ext "lean_float32_isfinite" "#1.finite? ? 1 : 0",
    ext "lean_float32_isinf" "#1.infinite? ? 1 : 0",
    ext "lean_float32_of_bits" "[#1].pack(\"L\").unpack1(\"f\")",
    ext "lean_float32_to_bits" "(#1.nan? ? 0x7fc00000 : [#1].pack(\"f\").unpack1(\"L\"))",
    ext "lean_float32_scaleb" (f32 scaleb) [.f32],
    ext "lean_float32_frexp" "::Math.frexp(#1).then { |f, e| Lydite::Ctor2.new(0, f, e) }" [.ctor],
    ext "lean_float32_maximum" "Lydite.float_pick(#1, #2, true, false)" [.floatPick],
    ext "lean_float32_minimum" "Lydite.float_pick(#1, #2, false, false)" [.floatPick],
    ext "lean_float32_maximum_number" "Lydite.float_pick(#1, #2, true, true)" [.floatPick],
    ext "lean_float32_minimum_number" "Lydite.float_pick(#1, #2, false, true)" [.floatPick],
    ext "lean_float_to_float32" (f32 "#1") [.f32],
    ext "lean_float32_to_float" "#1",
    ext "sqrtf" (f32 "(#1 > 0 ? ::Math.sqrt(#1) : #1.zero? ? #1 : ::Float::NAN)") [.f32],
    ext "atan2f" (f32 "::Math.atan2(#1, #2)") [.f32],
    ext "exp2f" (f32 "2.0**#1") [.f32],
    ext "powf" (f32 "Lydite.float_pow(#1, #2)") [.f32, .floatPow],
    ext "fmaf" (f32 "Lydite.fma(#1, #2, #3, 24, -149)") [.f32, .fma],
    ext "fabsf" "#1.abs",
    ext "ceilf" "Lydite.whole(#1) { #1.ceil }" [.whole],
    ext "floorf" "Lydite.whole(#1) { #1.floor }" [.whole],
    ext "roundf" "Lydite.whole(#1) { #1.round }" [.whole] ] ++
  plain.map (fun f => ext s!"{f}f" (f32 s!"::Math.{f}(#1)") [.f32]) ++
  partialFns.map (fun f => ext s!"{f}f" (f32 s!"Lydite.domain \{ ::Math.{f}(#1) }") [.f32, .domain]) ++
  uints.flatMap (fun (t, bits) =>
    let (r, hs) := ofInt "#1" bits
    [ ext s!"lean_{t}_to_float32" r hs,
      ext s!"lean_float32_to_{t}" s!"(#1 >= 0 ? (#1 < 2**{bits} ? #1.to_i : 2**{bits} - 1) : 0)" ]) ++
  sints.flatMap fun (t, bits) =>
    let sign := s!"0x8{"".pushn '0' (bits / 4 - 1)}"
    let (r, hs) := ofInt s!"((#1 ^ {sign}) - {sign})" bits
    [ ext s!"lean_{t}_to_float32" r hs,
      ext s!"lean_float32_to_{t}" s!"#1.nan? ? 0 : #1.clamp(-{sign}, {sign} - 1).to_i & {hexMask bits}" ]

-- Not Lean's own definitions: core calls these `String.Internal` externs (in `repr`, `toString`)
-- instead of the functions they stand for.
def stringInternals : List Extern :=
  let char := "[#2].pack(\"U\")"
  [ ext "lean_string_posof" s!"(#1.byteindex({char}) || #1.bytesize)",
    -- Not `length` of the slice: a position inside a character counts that character too.
    ext "lean_string_offsetofpos" "#1.byteslice(0, #2).each_byte.count { |b| b & 0xC0 != 0x80 }",
    ext "lean_string_pushn" s!"+#1 << {char} * #3",
    ext "lean_string_isempty" "#1.empty? ? 1 : 0",
    ext "lean_string_foldl" "#3.each_char.reduce(#2) { |a, c| Lydite.apply(#1, a, c.ord) }" [.apply],
    ext "lean_string_isprefixof" "#2.start_with?(#1) ? 1 : 0",
    ext "lean_string_any" "#1.each_char.any? { |c| Lydite.apply(#2, c.ord) == 1 } ? 1 : 0" [.apply],
    ext "lean_string_contains" s!"#1.include?({char}) ? 1 : 0",
    -- Not `capitalize`: Lean changes only an ASCII first letter and leaves the rest as is.
    ext "lean_string_capitalize" "#1.sub(/\\A[a-z]/, &:upcase)",
    ext "lean_string_nextwhile" "Lydite.next_while(#1, #2, #3)" [.nextWhile],
    -- Not `strip`: Lean's whitespace is space, tab, CR and LF only.
    ext "lean_string_trim" "#1.gsub(/\\A[ \\t\\r\\n]+|[ \\t\\r\\n]+\\z/, \"\")",
    -- Not `join` alone: it gives a US-ASCII String for an empty Array.
    ext "lean_string_intercalate" "Lydite.array_of(#2).join(#1).force_encoding(::Encoding::UTF_8)" [.arrayOf],
    ext "lean_string_front" "Lydite.char_at(#1, 0)" [.charAt],
    -- Not `#1[#2..]`: a count past the end gives nil, and one past 64 bits raises.
    ext "lean_string_drop" "#1[[#2, #1.length].min..]",
    ext "lean_string_dropright" "#1[0, [#1.length - #2, 0].max]",
    ext "lean_string_pos_sub" "#1 > #2 ? #1 - #2 : 0",
    ext "lean_string_pos_min" "[#1, #2].min" ]

-- Not an Array of Integers: a binary String holds a byte per byte and has the same owned-or-frozen rule.
def byteArrayExterns : List Extern :=
  let utf8 := "#1.dup.force_encoding(::Encoding::UTF_8)"
  [ ext "lean_byte_array_mk" "#1.pack(\"C*\")",
    ext "lean_byte_array_data" "#1.bytes",
    ext "lean_mk_empty_byte_array" "::String.new",
    ext "lean_byte_array_push" "+#1 << #2",
    ext "lean_byte_array_size" "#1.bytesize",
    -- Not `bytesize` alone: a FloatArray is an Array of Floats.
    ext "lean_sarray_size" "#1.is_a?(::String) ? #1.bytesize : #1.size",
    ext "lean_byte_array_uget" "#1.getbyte(#2)",
    ext "lean_byte_array_fget" "#1.getbyte(#2)",
    -- Not Lean's silent 0 when out of bounds: IndexError, as `xs[i]!` on an Array.
    ext "lean_byte_array_get" "(#2 < #1.bytesize && #1.getbyte(#2)) || raise(::IndexError, ::Kernel.format(\"index %d outside of byte array bounds: %d\", #2, #1.bytesize))",
    ext "lean_byte_array_set" "#2 < #1.bytesize ? (+#1).tap { |s| s.setbyte(#2, #3) } : #1",
    ext "lean_byte_array_fset" "(+#1).tap { |s| s.setbyte(#2, #3) }",
    ext "lean_byte_array_uset" "(+#1).tap { |s| s.setbyte(#2, #3) }",
    ext "lean_sarray_dec_eq" "#1 == #2 ? 1 : 0",
    ext "lean_byte_array_dec_lt" "#1 < #2 ? 1 : 0",
    ext "lean_byte_array_compare" "(#1 <=> #2) + 1",
    ext "lean_byte_array_hash" "Lydite.string_hash(#1)" [.stringHash],
    ext "lean_byte_array_copy_slice" "Lydite.copy_slice(#1, #2, #3, #4, #5)" [.copySlice],
    ext "lean_sarray_mark_linear" "#1",
    ext "lean_sarray_propagate_mark" "#2",
    ext "lean_string_to_utf8" "#1.b",
    ext "lean_string_from_utf8_unchecked" utf8,
    ext "lean_string_validate_utf8" s!"{utf8}.valid_encoding? ? 1 : 0" ]

-- Not packed doubles: an Array of Floats keeps Lean's in-place updates and needs no conversion at the boundary.
def floatArrayExterns : List Extern :=
  [ ext "lean_float_array_mk" "#1",
    ext "lean_float_array_data" "#1",
    ext "lean_mk_empty_float_array" "[]",
    ext "lean_float_array_push" "Lydite.push(#1, #2)" [.own],
    ext "lean_float_array_size" "#1.size",
    ext "lean_float_array_uget" "#1[#2]",
    ext "lean_float_array_fget" "#1[#2]",
    -- Not Lean's silent 0.0 when out of bounds: IndexError, as `xs[i]!` on an Array.
    ext "lean_float_array_get" "(#2 < #1.size && #1[#2]) || raise(::IndexError, ::Kernel.format(\"index %d outside of float array bounds: %d\", #2, #1.size))",
    ext "lean_float_array_uset" "Lydite.set(#1, #2, #3)" [.own],
    ext "lean_float_array_fset" "Lydite.set(#1, #2, #3)" [.own],
    ext "lean_float_array_set" "#2 < #1.size ? Lydite.set(#1, #2, #3) : #1" [.own] ]

-- Not `STDOUT`: `$stdout` is what Ruby code redirects, so Lean's output follows it.
def ioExterns : List Extern :=
  [ ext "lean_get_stdout" "Lydite.stream($stdout)" [.stream],
    ext "lean_get_stderr" "Lydite.stream($stderr)" [.stream],
    ext "lean_get_stdin" "Lydite.stream($stdin)" [.stream],
    -- Not a value: the world `runST` starts from carries nothing.
    ext "lean_void_mk" "nil",
    ext "lean_st_mk_ref" "Lydite::Ref.new(#1)" [.ref],
    -- Not the bare value: the reference keeps it too, so it is shared from here on.
    ext "lean_st_ref_get" "#1.value.freeze" [.ref],
    ext "lean_st_ref_set" "#1.put(#2)" [.ref],
    ext "lean_st_ref_swap" "#1.swap(#2)" [.ref],
    -- Not frozen: `take` hands the value over, which lets `modify` update it in place.
    ext "lean_st_ref_take" "#1.swap(nil)" [.ref],
    ext "lean_st_ref_put" "#1.put(#2)" [.ref],
    ext "lean_st_ref_ptr_eq" "#1.equal?(#2) ? 1 : 0",
    ext "lean_get_current_time" "Lydite.io { Lydite.lean_time(::Time.now) }" [.io, .time],
    ext "lean_io_mono_ms_now" "::Process.clock_gettime(::Process::CLOCK_MONOTONIC, :millisecond)",
    ext "lean_io_mono_nanos_now" "::Process.clock_gettime(::Process::CLOCK_MONOTONIC, :nanosecond)" ]

-- Not threads: a task runs to its end where it is spawned, so results do not depend on timing.
def taskExterns : List Extern :=
  [ ext "lean_task_pure" "Lydite::Thunk.new(nil, #1.freeze)" [.thunk],
    ext "lean_task_get_own" "#1.get" [.thunk],
    ext "lean_task_spawn" "Lydite::Thunk.new(nil, Lydite.apply(#1, 0).freeze)" [.thunk, .apply],
    ext "lean_task_map" "Lydite::Thunk.new(nil, Lydite.apply(#1, #2.get).freeze)" [.thunk, .apply],
    ext "lean_task_bind" "Lydite.apply(#2, #1.get)" [.thunk, .apply],
    ext "lean_io_as_task" "Lydite::Thunk.new(nil, Lydite.apply(#1, nil).freeze)" [.thunk, .apply],
    ext "lean_io_map_task" "Lydite::Thunk.new(nil, Lydite.apply(#1, #2.get, nil).freeze)" [.thunk, .apply],
    ext "lean_io_bind_task" "Lydite.apply(#2, #1.get, nil)" [.thunk, .apply],
    ext "lean_io_wait" "#1.get" [.thunk],
    ext "lean_io_wait_any" "#1.f0.get" [.thunk],
    ext "lean_io_cancel" "0",
    ext "lean_io_check_canceled" "0",
    ext "lean_io_get_task_state" "2" ]

-- Not text mode: Lean reads and writes bytes and checks UTF-8 itself.
def fileExterns : List Extern :=
  let modes := "[\"rb\", \"wb\", ::File::WRONLY | ::File::CREAT | ::File::EXCL | ::File::BINARY, \"r+b\", \"ab\"]"
  -- Not the bytes as they are: a name or variable from the system need not be UTF-8, a Lean String must be.
  let utf8 := ".dup.force_encoding(::Encoding::UTF_8).scrub"
  let platform (name pattern : String) := ext s!"lean_system_platform_{name}" s!"::RUBY_PLATFORM.match?(/{pattern}/) ? 1 : 0"
  [ ext "lean_io_prim_handle_mk" s!"Lydite.io(#1) \{ Lydite::Handle.new(#1, {modes}[#2]) }" [.io, .handle],
    ext "lean_io_prim_handle_flush" "Lydite.io { #1.io.flush; 0 }" [.io],
    ext "lean_io_prim_handle_rewind" "Lydite.io { #1.io.rewind; 0 }" [.io],
    ext "lean_io_prim_handle_truncate" "Lydite.io { #1.io.truncate(#1.io.pos); 0 }" [.io],
    ext "lean_io_prim_handle_is_tty" "#1.io.tty? ? 1 : 0",
    ext "lean_io_prim_handle_read" "Lydite.io { (#1.io.read(#2) || \"\").b }" [.io],
    ext "lean_io_prim_handle_write" "Lydite.io { #1.io.write(#2); 0 }" [.io],
    ext "lean_io_prim_handle_get_line" "Lydite.get_line(#1.io)" [.getLine],
    ext "lean_io_prim_handle_put_str" "Lydite.io { #1.io.write(#2); 0 }" [.io],
    ext "lean_io_metadata" "Lydite.metadata(#1, true)" [.metadata],
    ext "lean_io_symlink_metadata" "Lydite.metadata(#1, false)" [.metadata],
    ext "lean_io_remove_file" "Lydite.io(#1) { ::File.delete(#1); 0 }" [.io],
    ext "lean_io_create_dir" "Lydite.io(#1) { ::Dir.mkdir(#1); 0 }" [.io],
    ext "lean_io_remove_dir" "Lydite.io(#1) { ::Dir.rmdir(#1); 0 }" [.io],
    ext "lean_io_rename" "Lydite.io(#1) { ::File.rename(#1, #2); 0 }" [.io],
    ext "lean_io_realpath" s!"Lydite.io(#1) \{ ::File.realpath(#1){utf8} }" [.io],
    ext "lean_io_read_dir" s!"Lydite.io(#1) \{ ::Dir.children(#1).sort.map \{ |n| Lydite::Ctor2.new(0, #1.dup, n{utf8}) } }" [.io],
    ext "lean_io_current_dir" s!"Lydite.io \{ ::Dir.pwd{utf8} }" [.io],
    ext "lean_io_app_path" s!"Lydite.io \{ ::File.expand_path($PROGRAM_NAME){utf8} }" [.io],
    ext "lean_io_getenv" s!"::ENV[#1].then \{ |v| v ? Lydite::Ctor1.new(1, v{utf8}) : 0 }" [.ctor],
    ext "lean_io_process_get_pid" "::Process.pid",
    ext "lean_io_get_random_bytes" "Lydite.io { ::Random.urandom(#1) }" [.io],
    -- Not a bare `exit` or `sleep`: a public function of the module may have that name.
    ext "lean_io_exit" "::Kernel.exit(#1)",
    ext "lean_dbg_sleep" "(::Kernel.sleep(#1 / 1000.0); Lydite.apply(#2, 0))" [.apply],
    ext "lean_dbg_trace" "($stderr.puts(#1); Lydite.apply(#2, 0))" [.apply],
    ext "lean_dbg_trace_if_shared" "#2",
    platform "windows" "mswin|mingw|cygwin",
    platform "osx" "darwin",
    platform "linux" "linux",
    ext "lean_system_platform_emscripten" "0" ]

def parseNat : String :=
  "Lydite.slice_text(#1).then { |t| Lydite::NAT.match?(t) ? Lydite::Ctor1.new(1, t.delete(\"_\").to_i) : 0 }"

-- Not `to_s` alone: it gives US-ASCII, where every other String a caller gets is UTF-8.
def decimal : String := "#1.to_s.force_encoding(::Encoding::UTF_8)"

def externs : List Extern := [
  -- Not only the intrinsic `String.Slice.toNat?`: Lean 4.38 makes that function an extern.
  ext "lean_string_slice_to_nat" parseNat [.sliceText, .ctor],
  ext "lean_nat_add" "#1 + #2",
  ext "lean_nat_sub" "#1 > #2 ? #1 - #2 : 0",
  ext "lean_nat_mul" "#1 * #2",
  ext "lean_nat_div" "#2.zero? ? 0 : #1 / #2",
  ext "lean_nat_div_exact" "#2.zero? ? 0 : #1 / #2",
  ext "lean_nat_mod" "#2.zero? ? #1 : #1 % #2",
  ext "lean_nat_pow" "#1**#2",
  ext "lean_nat_gcd" "#1.gcd(#2)",
  ext "lean_nat_log2" "#1.zero? ? 0 : #1.bit_length - 1",
  ext "lean_decode_decimal_lit" "#1.match?(/\\A[0-9_]*\\z/) ? Lydite::Ctor1.new(1, #1.delete(\"_\").to_i) : 0" [.ctor],
  ext "lean_nat_powmod" "#3.zero? ? #1**#2 : #1.pow(#2, #3)",
  ext "lean_nat_trailing_zeros" "#1.zero? ? 0 : (#1 & -#1).bit_length - 1",
  ext "lean_int_trailing_zeros" "#1.zero? ? 0 : (#1 & -#1).bit_length - 1",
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
  -- Not always copying on push: a frozen value is one that may be shared (see `inc` in Emit).
  ext "lean_mk_empty_array_with_capacity" "[]",
  ext "lean_array_push" "Lydite.push(#1, #2)" [.own],
  -- Not moving the elements out: a copy of the Array may hold them too, so they leave it shared,
  -- as they do through `fget`.
  ext "lean_array_to_list" "Lydite.list_of(#1.each(&:freeze))" [.listOf],
  ext "lean_array_mk" "Lydite.to_array(#1)" [.own],
  ext "lean_mk_array" "::Array.new(#1, #2.freeze)",
  ext "lean_array_get_size" "#1.size",
  ext "lean_array_size" "#1.size",
  ext "lean_array_fget" "Lydite.owned(#1[#2], #1)" [.rc],
  ext "lean_array_uget" "Lydite.owned(#1[#2], #1)" [.rc],
  -- Not counted here: a borrowed element gets an `inc` before anything can keep it.
  ext "lean_array_fget_borrowed" "#1[#2]",
  ext "lean_array_uget_borrowed" "#1[#2]",
  ext "lean_array_fset" "Lydite.set(#1, #2, #3)" [.own],
  ext "lean_array_uset" "Lydite.set(#1, #2, #3)" [.own],
  -- Not Lean's print-and-continue when out of bounds: `fetch` raises IndexError, so a Ruby caller
  -- never gets a made-up default value.
  ext "lean_array_set" "Lydite.set_checked(#1, #2, #3)" [.own],
  ext "lean_array_get" "Lydite.owned(#3 <= 0x3fffffffffffffff ? #2.fetch(#3) : Lydite.index_error(#2, #3), #2)" [.rc, .indexError],
  ext "lean_array_get_borrowed" "#3 <= 0x3fffffffffffffff ? #2.fetch(#3) : Lydite.index_error(#2, #3)" [.indexError],
  ext "lean_array_propagate_mark" "#2",
  ext "lean_array_pop" "Lydite.pop(#1)" [.own],
  ext "lean_array_fswap" "Lydite.swap(#1, #2, #3)" [.own],
  ext "lean_array_swap" "#2 < #1.size && #3 < #1.size ? Lydite.swap(#1, #2, #3) : #1" [.own],
  -- Not always copying: `+s` copies only a frozen String, which is one that may be shared.
  ext "lean_string_append" "+#1 << #2",
  -- Not `[c].pack("U")`: it builds an Array and a String per character.
  -- Not `<< c` for every character: a US-ASCII String (from `to_s`) would take a codepoint above 127 as a raw byte.
  ext "lean_string_push" "#2 < 0x80 ? +#1 << #2 : +#1 << #2.chr(::Encoding::UTF_8)",
  ext "lean_string_mk" "Lydite.array_of(#1).pack(\"U*\")" [.arrayOf],
  ext "lean_string_length" "#1.length",
  ext "lean_string_of_usize" decimal,
  ext "lean_nat_big_to_decimal" decimal,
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
  -- Not `char_at` for ASCII: the call took most of the time of a character loop.
  -- Not checking the position: Lean proves that this one is before the end.
  ext "lean_string_utf8_get_fast" "(b = #1.getbyte(#2)) < 0x80 ? b : Lydite.char_at(#1, #2)" [.charAt],
  ext "lean_string_utf8_next" "Lydite.next_pos(#1, #2)" [.nextPos],
  ext "lean_string_utf8_next_fast" "#1.getbyte(#2) < 0x80 ? #2 + 1 : Lydite.next_pos(#1, #2)" [.nextPos],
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
] ++ stringInternals ++ [
  ext "lean_mk_thunk" "Lydite::Thunk.new(#1)" [.thunk],
  ext "lean_thunk_pure" "Lydite::Thunk.new(nil, #1.freeze)" [.thunk],
  ext "lean_thunk_get_own" "#1.get" [.thunk],
  ext "lean_name_eq" "Lydite.name_eq(#1, #2) ? 1 : 0" [.nameEq]] ++ uintExterns "uint8" 8 ++ uintExterns "uint16" 16 ++ uintExterns "uint32" 32 ++
  -- Not the host's word size: output must not depend on where Lydite ran, so USize is always 64 bits.
  uintExterns "uint64" 64 ++ uintExterns "usize" 64 ++ [ext "lean_system_platform_nbits" "64"] ++ floatExterns ++ float32Externs ++ byteArrayExterns ++ floatArrayExterns ++ ioExterns ++ taskExterns ++ fileExterns ++
  sintExterns "int8" 8 ++ sintExterns "int16" 16 ++ sintExterns "int32" 32 ++ sintExterns "int64" 64 ++ sintExterns "isize" 64

def find? (c : String) : Option Extern := externs.find? (·.c == c)

-- Not Lean's own loop for these: run char by char in Ruby, the core string functions dominated profiles
-- (`csvSum` of 50k lines: 2.6 s). Each one gives what the Lean definition gives; `guard`, when present,
-- names the inputs it handles, and Lean's compiled code runs for the rest.
structure Intrinsic where
  decl : Lean.Name
  ruby : String
  guard : Option String := none
  helpers : List Helper := []
  -- Not decremented after the call: the Ruby code takes over what it is given, as Lean's does.
  consumes : Bool := false

def intrinsics : List Intrinsic := [
  { decl := `String.Slice.isNat, ruby := "Lydite::NAT.match?(Lydite.slice_text(#1)) ? 1 : 0", helpers := [.sliceText] },
  { decl := `String.Slice.isInt, ruby := "Lydite::INT.match?(Lydite.slice_text(#1)) ? 1 : 0", helpers := [.sliceText] },
  { decl := `String.Slice.toNat?, ruby := parseNat, helpers := [.sliceText, .ctor] },
  { decl := `String.Slice.toInt?, ruby := "Lydite.slice_text(#1).then { |t| Lydite::INT.match?(t) ? Lydite::Ctor1.new(1, t.delete(\"_\").to_i) : 0 }",
    helpers := [.sliceText, .ctor] },
  { decl := `String.Slice.trimAscii, ruby := "Lydite.trim_slice(#1)", helpers := [.trimSlice] },
  -- Not every call: from the start of a part, Lean's search restarts one character after a failed
  -- match, which finds the same leftmost separators as `byteindex`.
  { decl := `String.splitOnAux, ruby := "Lydite.split_on(#1, #2, #4)", guard := some "#5 == 0 && #3 == #4 && #6 == 0 && !#2.empty? && (#4 == #1.bytesize || #4 < #1.bytesize && #1.getbyte(#4) & 0xC0 != 0x80)",
    helpers := [.splitOn] },
  -- Not Lean's loop: its three-state jump table per cell cost a third of list-heavy profiles.
  { decl := `List.reverseAux._redArg, ruby := "Lydite.reverse_onto(#1, #2)", helpers := [.reverseOnto],
    consumes := true },
  -- Not Lean's loop: it swaps the pushed element back one step per call.
  { decl := .mkNum `_private.Init.Data.Array.Basic 0 ++ `Array.insertIdx.loop._redArg, ruby := "Lydite.move_back(#2, #1, #3)",
    helpers := [.own], consumes := true },
  -- Not Lean's loop: it walks positions back from the end one call at a time.
  { decl := `String.toListImpl, ruby := "Lydite.list_of(#1.codepoints)", helpers := [.listOf] },
  -- Not Lean's table of the first 128 numbers: building it costs more code than it saves time.
  { decl := `Nat.reprFast, ruby := decimal, consumes := true },
  { decl := `Int.repr, ruby := decimal },
  { decl := `String.quote, ruby := "Lydite.quote(#1)", helpers := [.quote], consumes := true },
  { decl := `Std.Format.pretty, ruby := "Lydite.pretty(#1, #2, #3, #4)", helpers := [.pretty], consumes := true },
  -- Not Lean's four lead-byte masks: a valid UTF-8 String has a character start exactly where a byte is no continuation byte.
  { decl := `String.Pos.Raw.isValidForSlice, ruby := "#2 < #1.f2 - #1.f1 ? (#1.f0.getbyte(#1.f1 + #2) & 0xC0 != 0x80 ? 1 : 0) : (#2 == #1.f2 - #1.f1 ? 1 : 0)" }]

structure SpecIntrinsic where
  decl : Lean.Name
  -- Not the pattern: it comes second in `decl`, and may be a literal.
  params : List Lean.Name
  -- Not in the order of `decl`: the pattern comes last.
  ruby : String
  helpers : List Helper := []

-- Not a Slice as is: Ruby searches a String, so a Slice pattern is read as its text.
-- Not a Char or predicate pattern: Lean inlines those into a lambda, so there is no one function to compare with.
def specPatterns : List (Lean.Name × String) := [(`String, "#1"), (`String.Slice, "Lydite.slice_text(#1)")]

def specIntrinsics : List SpecIntrinsic := [
  -- Not `gsub(pat, repl)`: Ruby reads `\0` and `\k<name>` in a replacement String as backreferences.
  { decl := `String.Slice.replace, params := [`String.Slice, `String],
    ruby := "Lydite.slice_text(#1).gsub(#3) { #2 }", helpers := [.sliceText] },
  { decl := `String.Slice.contains, params := [`String.Slice],
    ruby := "Lydite.slice_text(#1).include?(#2) ? 1 : 0", helpers := [.sliceText] }]

structure LoopIntrinsic where
  -- Not a name: Lean gives each caller its own copy of the loop, so this is a call whose loop has the same code.
  source : Lean.MacroM Lean.Term
  -- Not in the order of `source`: `#1`, `#2`, ... are the parameters of the loop.
  ruby : String
  guard : String
  helpers : List Helper := []

-- Not `for` or `fold` over a split: the loop holds the code of the caller too, so there is no one loop to compare with.
def loopIntrinsics : List LoopIntrinsic := [
  { source := `(fun (s p : String) => Std.Iter.toArray (String.split s p)),
    ruby := "Lydite.split_slices(#1, 0, #1.bytesize, #4, #5)", guard := "Lydite.search_start?(#4)", helpers := [.splitSlices] },
  { source := `(fun (s : String.Slice) (p : String) => Std.Iter.toArray (String.Slice.split s p)),
    ruby := "Lydite.split_slices(#1.f0, #1.f1, #1.f2, #2, #3)", guard := "Lydite.search_start?(#2)", helpers := [.splitSlices] }]

def findIntrinsic? (d : Lean.Name) : Option Intrinsic := intrinsics.find? (·.decl == d)

end Lydite.Prelude
