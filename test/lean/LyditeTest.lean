import Lydite

open Lean Lydite

#guard (rubyModuleName `Fixture.Sub).toOption == some "Fixture::Sub"
#guard (rubyModuleName `Fixture.sub).toOption == none

def extern (n : String) (args : List String) : Option String :=
  (Prelude.find? n).map (expandExternPattern ·.ruby args)

#guard extern "lean_nat_sub" ["a", "b"] == some "a > b ? a - b : 0"
#guard extern "lean_nat_dec_eq" ["a", "b"] == some "a == b ? 1 : 0"
#guard extern "lean_nat_nope" [] == none
#guard extern "lean_array_uset" ["a", "i", "v"] == some "Lydite.set(a, i, v)"
#guard extern "lean_array_get_borrowed" ["d", "a", "i"] == some "i <= 0x3fffffffffffffff ? a.fetch(i) : Lydite.index_error(a, i)"
#guard extern "lean_uint8_add" ["a", "b"] == some "(a + b) & 0xff"
#guard extern "lean_usize_shift_left" ["a", "b"] == some "(a << (b % 64)) & 0xffffffffffffffff"
#guard extern "lean_uint64_to_uint16" ["a"] == some "a & 0xffff"
#guard extern "lean_uint8_to_usize" ["a"] == some "a"
#guard extern "lean_int_emod" ["a", "b"] == some "b.zero? ? a : a % b.abs"

#guard rubyStr "a#{b}\"" == "\"a\\#{b}\\\"\""

def defaultsOf (ds : Array (Option String)) : Array (Option String) :=
  (trailingDefaults (ds.map fun d => { name := "x", ty := .nat, default := d })).map (·.default)

#guard defaultsOf #[some "1", none, some "2", some "3"] == #[none, none, some "2", some "3"]
#guard defaultsOf #[some "1", none] == #[none, none]
#guard defaultsOf #[] == #[]

section JoinPoints
open IR

def param (i : Nat) : Param := { x := ⟨i⟩, borrow := false, ty := .tobject }
def boolAlt (i : Nat) (b : FnBody) : Alt :=
  .ctor { name := .anonymous, cidx := i, size := 0, usize := 0, ssize := 0 } b

-- block_2 runs after block_4, its only jumper, so its param must exist before the loop.
def outerJump : FnBody :=
  .jdecl ⟨2⟩ #[param 3] (.inc ⟨3⟩ 1 true false (.ret (.var ⟨3⟩))) <|
  .jdecl ⟨4⟩ #[param 5] (.jmp ⟨2⟩ #[.var ⟨5⟩]) <|
  .case .anonymous ⟨1⟩ .uint8 #[boolAlt 0 (.jmp ⟨4⟩ #[.var ⟨1⟩]), boolAlt 1 (.jmp ⟨4⟩ #[.var ⟨1⟩])]

#guard match (emitFn {} "f" `f #[param 1] outerJump).run' {} with
  | .ok s => (s.splitOn "x_3 = x_5 = nil").length == 2
  | .error _ => false

-- Not a plain name: a program may declare one.
#guard bucketOf != `Lydite.bucketOf

end JoinPoints

#guard isMethodName "sum_squares" && isMethodName "valid?" && isMethodName "reset!"
#guard !isMethodName "add'" && !isMethodName "x₁" && !isMethodName "a?b" && !isMethodName "?"

#guard leanVersionOf "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117, Release)" == some "4.36.0"
#guard leanVersionOf "nope" == none
#guard (checkLeanVersion s!"Lean (version {Lean.versionString}, x)").toOption.isSome
#guard (checkLeanVersion "Lean (version 4.0.0, x)").toOption.isNone
#guard extern "lean_string_utf8_at_end" ["s", "i"] == some "i >= s.bytesize ? 1 : 0"
#guard [Helper.nextPos, .charAt, .closure].all (Helper.close [.nextWhile]).contains
#guard (Helper.close [.extract]).contains .charStart
#guard (Helper.close [.thunk]).contains .once
-- Not two free-standing numbers: the release tag is cut from lakefile.toml.
#guard ((include_str "../../lakefile.toml").splitOn s!"version = \"{Lydite.version}\"").length == 2
