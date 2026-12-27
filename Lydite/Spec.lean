import Lean.Compiler.IR
import Lydite.Prelude
import Lydite.Public

open Lean IR

namespace Lydite

structure SpecCall where
  -- Not filled in: `args` may hold a String literal, whose text is not code.
  ruby : String
  args : List String
  helpers : List Helper
  guard : Option String := none
  consumes : Bool := false

-- Not Lean's record of what each specialization is: 4.38 keeps it private to the module being compiled.
-- Instead Lydite compiles the same call itself, and a function with the same code does the same.
structure SpecRef where
  callee : Name
  -- Not variable names: each specialization numbers its parameters itself.
  args : List (Nat ⊕ String)
  wrap : String
  intrinsic : Prelude.SpecIntrinsic

-- Not in the environment of the output: Lean would share the constants of these calls with code compiled later.
structure SpecRefs where
  env : Environment
  byType : Array SpecRef := #[]
  byLiteral : Std.HashMap (Name × String) SpecRef := {}
  loops : Array (Name × Prelude.LoopIntrinsic) := #[]

partial def calls : FnBody → Array Name → Array Name
  | .vdecl _ _ e b, acc =>
    let acc := match e with
      | .fap c .. | .pap c .. => acc.push c
      | _ => acc
    calls b acc
  | .jdecl _ _ v b, acc => calls b (calls v acc)
  | .case _ _ _ alts, acc => alts.foldl (fun acc alt => calls alt.body acc) acc
  | b, acc => if b.isTerminal then acc else calls b.body acc

-- Not `.fap` itself: Lean 4.38 adds the module that declares `c`, which nothing in Lydite reads.
def mkFap (c : Name) (ys : Array Arg) : IR.Expr := by
  first | exact .fap c ys | exact .fap c ys .anonymous

def mkPap (c : Name) (ys : Array Arg) : IR.Expr := by
  first | exact .pap c ys | exact .pap c ys .anonymous

partial def eraseCalls : FnBody → FnBody
  | .vdecl x t e b =>
    let e := match e with
      | .fap _ ys .. => mkFap .anonymous ys
      | .pap _ ys .. => mkPap .anonymous ys
      | e => e
    .vdecl x t e (eraseCalls b)
  | .jdecl j xs v b => .jdecl j xs (eraseCalls v) (eraseCalls b)
  | .case t x ty alts => .case t x ty (alts.map fun
    | .ctor i b => .ctor i (eraseCalls b)
    | .default b => .default (eraseCalls b))
  | b => if b.isTerminal then b else b.setBody (eraseCalls b.body)

-- Not by the names called: each specialization has its own loops and constants, so their code is compared too.
partial def sameCode (env refEnv : Environment) (a b : Name) : StateM (Std.HashSet (Name × Name)) Bool := do
  -- Not a second visit: a loop calls itself, and is the same if everything else is.
  if a == b || (← get).contains (a, b) then return true
  modify (·.insert (a, b))
  -- Not an `initialize` value: its code is a placeholder.
  if (getInitFnNameFor? env a).isSome || (getInitFnNameFor? refEnv b).isSome then return false
  let some (.fdecl _ xs t body _) := findEnvDecl env a | return false
  let some (.fdecl _ ys u body' _) := findEnvDecl refEnv b | return false
  let some renamed := addParamsRename {} xs ys | return false
  let cs := calls body #[]
  let ds := calls body' #[]
  unless t == u && cs.size == ds.size && (xs.zip ys).all (fun (x, y) => x.borrow == y.borrow) &&
    (eraseCalls body).alphaEqv renamed (eraseCalls body') do return false
  (cs.zip ds).allM fun (c, d) => sameCode env refEnv c d

def isSpecOf (f n : Name) : Bool :=
  f.isPrefixOf n && n.components[f.components.length]? == some `_at_

def isSame (env refEnv : Environment) (n : Name) (r : SpecRef) : Bool :=
  isSpecOf r.intrinsic.decl n && (sameCode env refEnv n r.callee).run' {}

partial def callArgs (f : Name) : FnBody → Option (Name × Array Arg)
  | .vdecl _ _ (.fap c ys ..) b => if isSpecOf f c then some (c, ys) else callArgs f b
  | b => if b.isTerminal then none else callArgs f b.body

def specRef (i : Prelude.SpecIntrinsic) (name : Name) (wrap : String) (pattern : Name ⊕ String) :
    CoreM (Option SpecRef) := do
  let saved ← getEnv
  let ref? ← try
      let value ← Meta.MetaM.run' do
        let rec go (tys : List Name) (xs : Array Lean.Expr) : MetaM Lean.Expr := do
          match tys with
          | t :: ts => Meta.withLocalDeclD `x (mkConst t) fun x => go ts (xs.push x)
          | [] =>
            let n := i.params.length
            let pat := match pattern with | .inl _ => xs[n]! | .inr s => mkStrLit s
            -- Not `mkAppM`: it looks for the iterator instances before the pattern's searcher fixes their type.
            let e ← Elab.Term.TermElabM.run' do
              let e ← Elab.Term.elabAppArgs (← Meta.mkConstWithFreshMVarLevels i.decl) #[]
                ((#[xs[0]!, pat] ++ xs.extract 1 n).map .expr) none (explicit := false) (ellipsis := false)
              Elab.Term.synthesizeSyntheticMVarsNoPostponing
              instantiateMVars e
            Meta.mkLambdaFVars xs e
        go (i.params ++ match pattern with | .inl t => [t] | .inr _ => []) #[]
      let type ← (Meta.inferType value).run'
      addAndCompile (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
      let some (.fdecl _ xs _ body _) := findEnvDecl (← getEnv) name | pure none
      let some (callee, ys) := callArgs i.decl body | pure none
      let args := xs.toList.map fun x => (ys.findIdx? (· == .var x.x)).map Sum.inl
      let args := match pattern with | .inl _ => args | .inr s => args ++ [some (Sum.inr (rubyStr s))]
      pure <| args.mapM id |>.map fun args => { callee, args, wrap, intrinsic := i }
    -- Not an error: a module that imports less than these functions need has no call to replace.
    catch _ => pure none
  if ref?.isNone then setEnv saved
  return ref?

def loopRef (i : Prelude.LoopIntrinsic) (name : Name) : CoreM (Option (Name × Prelude.LoopIntrinsic)) := do
  let saved ← getEnv
  let ref? ← try
      let value ← Meta.MetaM.run' <| Elab.Term.TermElabM.run' do
        let e ← Elab.Term.elabTermAndSynthesize (← Elab.liftMacroM i.source) none
        instantiateMVars e
      let type ← (Meta.inferType value).run'
      addAndCompile (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
      let env ← getEnv
      let some (.fdecl (body := b) ..) := findEnvDecl env name | pure none
      let loops := (calls b #[]).filter fun c => match findEnvDecl env c with
        | some (.fdecl (body := b) ..) => (calls b #[]).contains c
        | _ => false
      pure (loops[0]?.map (·, i))
    -- Not an error: a module that imports less than these functions need has no loop to replace.
    catch _ => pure none
  if ref?.isNone then setEnv saved
  return ref?

def specBase (n : Name) : List Name := n.components.takeWhile (· != `_at_)

def isLoop (env : Environment) (refs : SpecRefs) (n r : Name) : Bool :=
  n.components.contains `_at_ && specBase n == specBase r && (sameCode env refs.env n r).run' {}

partial def literals (env : Environment) (n : Name) : List String :=
  let rec go : FnBody → List String
    | .vdecl _ _ (.lit l) b => (match l with | .str s => [s] | _ => []) ++ go b
    | .vdecl _ _ (.fap c ..) b =>
      -- Not only the constants named after `n`: Lean keeps one of equal constants, whichever function it came from.
      (if c.components.any fun p => p.toString.startsWith "_closed_" then literals env c else []) ++ go b
    | .jdecl _ _ v b => go v ++ go b
    | .case _ _ _ alts => alts.toList.flatMap (go ·.body)
    | b => if b.isTerminal then [] else go b.body
  match findEnvDecl env n with
  | some (.fdecl _ _ _ body _) => go body
  | _ => []

-- Not the literals alone: the code for `""` holds none.
def patternLiterals (env : Environment) (n : Name) : List String := (literals env n ++ [""]).eraseDups

def reachable (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some i := getInitFnNameFor? env n then todo := i :: todo
      if let some (.fdecl (body := b) ..) := findEnvDecl env n then todo := (calls b #[]).toList ++ todo
  return seen

-- Not every literal of the imported modules: each costs a compile, so only calls the roots reach count.
def specRefs (roots : Array Name) : CoreM SpecRefs := do
  let env ← getEnv
  let names := reachable env roots
  let mut refs : SpecRefs := { env }
  let mut count := 0
  for i in Prelude.specIntrinsics do
    let specs := names.toList.filter (isSpecOf i.decl)
    if specs.isEmpty then continue
    for (t, wrap) in Prelude.specPatterns do
      -- Not one budget for all: a module with many patterns would run out of heartbeats.
      let ref? ← withCurrHeartbeats <| specRef i (.mkNum `lyditeSpec count) wrap (.inl t)
      count := count + 1
      if let some r := ref? then refs := { refs with byType := refs.byType.push r }
    refs := { refs with env := ← getEnv }
    for n in specs do
      if refs.byType.any (isSame env refs.env n) then continue
      for s in patternLiterals env n do
        if refs.byLiteral.contains (i.decl, s) then continue
        let ref? ← withCurrHeartbeats <| specRef i (.mkNum `lyditeSpec count) "#1" (.inr s)
        count := count + 1
        if let some r := ref? then refs := { refs with byLiteral := refs.byLiteral.insert (i.decl, s) r }
  if names.any fun n => n.components.contains `_at_ then
    for i in Prelude.loopIntrinsics do
      if let some r ← withCurrHeartbeats <| loopRef i (.mkNum `lyditeSpec count) then refs := { refs with loops := refs.loops.push r }
      count := count + 1
  return { refs with env := ← getEnv }

def loopCall (env : Environment) (refs : SpecRefs) (n : Name) : Option SpecCall := do
  let .fdecl _ xs _ _ _ ← findEnvDecl env n | none
  let (_, i) ← refs.loops.find? (isLoop env refs n ·.1)
  return { ruby := i.ruby, args := (xs.map fun x => s!"x_{x.x.idx}").toList, helpers := i.helpers, guard := i.guard,
           consumes := true }

def specCall (env : Environment) (refs : SpecRefs) (n : Name) : Option SpecCall := loopCall env refs n <|> do
  let .fdecl _ xs _ _ _ ← findEnvDecl env n | none
  let i ← Prelude.specIntrinsics.find? (isSpecOf ·.decl n)
  let r ← refs.byType.find? (isSame env refs.env n) <|>
    (patternLiterals env n).findSome? fun s => refs.byLiteral[(i.decl, s)]?.filter (isSame env refs.env n)
  let args ← r.args.mapM fun
    | .inl k => do return s!"x_{(← xs[k]?).x.idx}"
    | .inr s => some s
  let holes := (List.range args.length).map fun k => s!"#{k + 1}"
  let pat ← holes.getLast?
  return { ruby := expandExternPattern r.intrinsic.ruby (holes.dropLast ++ [expandExternPattern r.wrap [pat]]),
           args, helpers := r.intrinsic.helpers }

end Lydite
