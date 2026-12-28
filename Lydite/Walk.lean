import Lean.Compiler.IR
import Lydite.Prelude
import Lydite.Spec

open Lean IR

namespace Lydite

def exprVars : IR.Expr → Array VarId
  | .fap _ ys .. | .pap _ ys .. | .ctor _ ys => args ys
  | .reuse x _ _ ys | .ap x ys => (args ys).push x
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x => #[x]
  | .lit _ => #[]
where args (ys : Array Arg) := ys.filterMap fun | .var x => some x | .erased => none

-- Not the bodies below it.
def reads : FnBody → Array VarId
  | .vdecl _ _ e _ => exprVars e
  | .case _ x _ _ | .setTag x _ _ | .inc x _ _ _ _ | .dec x _ _ _ _ => #[x]
  | .ret a => exprVars.args #[a]
  | .jmp _ ys => exprVars.args ys
  | .set x _ y _ => (exprVars.args #[y]).push x
  | .uset x _ y _ | .sset x _ _ y _ _ => #[x, y]
  | .jdecl .. | .del .. | .unreachable => #[]

partial def lastVar (m : Nat) : FnBody → Nat
  | .vdecl x _ _ b => lastVar (max m x.idx) b
  | .jdecl _ ps v b => lastVar (lastVar (ps.foldl (max · ·.x.idx) m) v) b
  | .case _ _ _ alts => alts.foldl (lastVar · ·.body) m
  | b => if b.isTerminal then m else lastVar m b.body

namespace Walk

-- Not the number the declaration itself records: Lean's later passes do not keep it up to date.
def freshVar (ps : Array Param) (b : FnBody) : Nat := lastVar (ps.foldl (max · ·.x.idx) 0) b + 1

-- Not names one can write: a declaration of the program must not be taken for one of them.
def chars : Name := .mkNum `Lydite.walk 0
def more : Name := .mkNum `Lydite.walk 1
def head : Name := .mkNum `Lydite.walk 2
def tail : Name := .mkNum `Lydite.walk 3

def ruby? (c : Name) : Option String :=
  [(chars, "#1.codepoints"), (more, "#2 < #1.size ? 1 : 0"), (head, "#1[#2]"), (tail, "#1 + 1")].lookup c

def nameOf (f : Name) (k : Nat) : Name := f.str s!"_walk_{k}"

-- Not a list with other uses: only an index of `xs` stands for it, and nothing else can read that.
partial def body (f : Name) (k : Nat) (xs : VarId) (b : FnBody) (cursors : List VarId) : StateT Nat Option FnBody := do
  let go := body f k xs (cursors := cursors)
  let free (vs : Array VarId) : StateT Nat Option Unit := guard (!vs.any cursors.contains)
  match b with
  | .vdecl x t e b =>
    match e with
    | .proj i c =>
      unless cursors.contains c do return .vdecl x t e (← go b)
      if i == 0 then return .vdecl x t (mkFap head #[.var xs, .var c]) (← go b)
      return .vdecl x t (mkFap tail #[.var c]) (← body f k xs b (x :: cursors))
    | .fap g ys .. =>
      unless g == f do free (exprVars e); return .vdecl x t e (← go b)
      let some (.var c) := ys[k]? | failure
      guard (cursors.contains c)
      free (exprVars.args (ys.eraseIdxIfInBounds k))
      return .vdecl x t (mkFap (nameOf f k) (ys.push (.var xs))) (← go b)
    | _ => free (exprVars e); return .vdecl x t e (← go b)
  | .jdecl j ps v b => return .jdecl j ps (← go v) (← go b)
  | .case t x ty alts =>
    let alts ← alts.mapM fun
      | .ctor i b => return .ctor i (← go b)
      | .default b => return .default (← go b)
    unless cursors.contains x do return .case t x ty alts
    let y : VarId := ⟨← get⟩
    modify (· + 1)
    return .vdecl y .uint8 (mkFap more #[.var xs, .var x]) (.case t y .uint8 alts)
  | b =>
    free (reads b)
    if b.isTerminal then return b else return b.setBody (← go b.body)

-- Not in Ruby alone: as IR, the function goes through the same steps as any other.
def callee? (env : Environment) (isCode : Name → Bool) (f : Name) (k : Nat) : Option Decl := do
  let .fdecl _ ps t b info ← findEnvDecl env f | none
  let p ← ps[k]?
  guard (p.borrow && isCode f && (findEnvDecl env (nameOf f k)).isNone)
  let i := freshVar ps b
  let (b, _) ← (body f k ⟨i⟩ b [p.x]).run (i + 1)
  return .fdecl (nameOf f k) (ps.push { x := ⟨i⟩, borrow := true, ty := .object }) t b info

abbrev Callees := Std.HashMap Name Decl

-- Not a list used elsewhere too: it would be built all the same.
partial def onlyWalked (callee? : Name → Nat → Option Decl) (x : VarId) : FnBody → StateT Callees Option Unit
  | .vdecl _ _ e b => do
    if (exprVars e).contains x then
      let .fap f ys .. := e | failure
      let some k := ys.findIdx? (· == .var x) | failure
      guard ((exprVars e).toList.count x == 1)
      unless (← get).contains (nameOf f k) do
        let d ← callee? f k
        modify (·.insert d.name d)
    onlyWalked callee? x b
  | .jdecl _ _ v b => do onlyWalked callee? x v; onlyWalked callee? x b
  | .case _ y _ alts => do
    guard (x != y)
    alts.forM (onlyWalked callee? x ·.body)
  | .dec _ _ _ _ b => onlyWalked callee? x b
  | b => do
    guard (!(reads b).contains x)
    unless b.isTerminal do onlyWalked callee? x b.body

partial def useCallees (x start : VarId) : FnBody → FnBody
  | .vdecl y t e b =>
    let e := match e with
      | .fap f ys .. => match ys.findIdx? (· == .var x) with
        | some k => mkFap (nameOf f k) ((ys.set! k (.var start)).push (.var x))
        | none => e
      | e => e
    .vdecl y t e (useCallees x start b)
  | .jdecl j ps v b => .jdecl j ps (useCallees x start v) (useCallees x start b)
  | .case t y ty alts => .case t y ty (alts.map (·.modifyBody (useCallees x start)))
  | .dec y n c p b => if y == x then useCallees x start b else .dec y n c p (useCallees x start b)
  | b => if b.isTerminal then b else b.setBody (useCallees x start b.body)

partial def callers (callee? : Name → Nat → Option Decl) (b : FnBody) : StateM (Nat × Callees) FnBody := do
  match b with
  | .vdecl x t e b =>
    let b ← callers callee? b
    let .fap ``String.toListImpl ys .. := e | return .vdecl x t e b
    let (i, found) ← get
    let some (_, found) := (onlyWalked callee? x b).run found | return .vdecl x t e b
    set (i + 1, found)
    return .vdecl x t (mkFap chars ys) (.vdecl ⟨i⟩ .tagged (.lit (.num 0)) (useCallees x ⟨i⟩ b))
  | .jdecl j ps v b => return .jdecl j ps (← callers callee? v) (← callers callee? b)
  | .case t x ty alts => return .case t x ty (← alts.mapM fun
    | .ctor i b => return .ctor i (← callers callee? b)
    | .default b => return .default (← callers callee? b))
  | b => if b.isTerminal then return b else return b.setBody (← callers callee? b.body)

end Walk

-- Not `String.toList` where the list is only read from front to back: a constructor per character took nine
-- tenths of the time. Those functions get a copy that reads an Array of code points by index.
def walkChars (env : Environment) (isCode : Name → Bool) (d : Decl) : Decl × Walk.Callees :=
  match d with
  | .fdecl f xs t b info =>
    let (b, _, found) := (Walk.callers (Walk.callee? env isCode) b).run (Walk.freshVar xs b, {})
    (.fdecl f xs t b info, found)
  | d => (d, {})

end Lydite
