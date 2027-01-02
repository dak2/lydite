import Lean
import Lydite.Helpers

open Lean

namespace Lydite

inductive PubType where
  | nat | int | bool | string | char | unit | float | float32 | rat | date | time
  -- Not the String with its offsets: Ruby has no view type, so a Slice crosses as the text it covers.
  | slice
  | uint (lean : String) (bits : Nat)
  | sint (lean : String) (bits : Nat)
  | fin (bound : Nat)
  | bitvec (width : Nat)
  | struct (ruby : String)
  | enum (lean : String) (syms : List String)
  | option (elem : PubType)
  | list (elem : PubType)
  | array (elem : PubType)
  -- Not a subtype: the size is a number known at compile time, so Ruby checks it without calling Lean.
  | vector (elem : PubType) (size : Nat)
  | prod (fst snd : PubType)
  | subtype (base : PubType) (check : Name) (prop : String)
  | bytes
  -- Not the buckets themselves: Lean code compiled alongside turns pairs into the map and back.
  -- `fresh` tells whether a map is the one its pairs would give; none for a map that cannot tell.
  | map (key val : PubType) (ofPairs toPairs : Name) (update fresh : Option Name := none)
  | set (elem : PubType) (ofElems toElems : Name) (update fresh : Option Name := none)
  -- Not `struct`: one Ruby class serves every instance of a parameterized structure, so the checks
  -- and conversions of `Box Nat` live in helpers named by `ident`, not in the class.
  | generic (ruby ident rbs copy : String) (tupleEnds : List String := [])
  | param (name : String)
  deriving BEq, Inhabited

-- Not nested pairs: Lean's `a × b × c` is `a × (b × c)`, which Ruby callers expect as `[a, b, c]`.
-- Not the subtype itself: it is its base value in Ruby, so `nil` clashes and dropped calls follow the base.
def PubType.reprBase : PubType → PubType
  | .subtype b .. => b.reprBase
  | t => t

def PubType.arity : PubType → Nat
  | .prod _ b@(.prod ..) => 1 + b.arity
  | .prod .. => 2
  | _ => 1

def PubType.rbs (t : PubType) (tail := false) : String :=
  match t with
  | .nat | .int | .uint .. | .sint .. | .fin _ | .bitvec _ => "Integer"
  | .string | .char | .bytes | .slice => "String"
  | .bool => "bool"
  | .unit => "nil"
  | .float | .float32 => "Float"
  -- Not a bare `Rational`: a structure of the module may have that name.
  | .rat => "::Rational"
  | .date => "::Date"
  | .time => "::Time"
  | .struct r => r
  | .generic _ _ rbs .. => rbs
  | .param n => n
  | .subtype b .. => b.rbs
  | .enum _ syms => s!"({" | ".intercalate (syms.map (":" ++ ·))})"
  | .option t => t.rbs ++ "?"
  | .list t | .array t | .vector t _ => s!"Array[{t.rbs}]"
  | .map k v .. => s!"Hash[{k.rbs}, {v.rbs}]"
  -- Not a bare `Set`: a structure of the module may have that name.
  | .set e .. => s!"::Set[{e.rbs}]"
  | .prod a b =>
    let els := s!"{a.rbs}, {b.rbs (b matches .prod ..)}"
    if tail then els else s!"[{els}]"

inductive Slot where
  | obj (i : Nat)
  | scalar (key : Nat)
  deriving Inhabited

structure PubField where
  name : String
  ty : PubType
  slot : Slot
  default : Option String := none
  -- Not a field of its own in Ruby: a parent structure (`toNamed` from `extends`) lends its fields,
  -- as Lean's `{ name := .., salary := .. }` does.
  inherited : Array PubField := #[]
  lean : Name := .anonymous
  leanType : Expr := .bvar 0
  doc : Option String := none
  deriving Inhabited

def PubField.flat (f : PubField) : Array PubField := if f.inherited.isEmpty then #[f] else f.inherited

structure PubStruct where
  decl : Name
  ruby : String
  fields : Array PubField
  -- Not a Ctor when trivial: Lean represents a structure with one relevant field as that field.
  trivial : Bool
  tag : Nat := 0
  -- Not a class of its own: a constructor of an inductive is one case of the module `variant`.
  variant : Option String := none
  -- Not fields: a proof has no Ruby value; `new` runs its condition on the first `arity` fields.
  conditions : Array (Name × String × Nat) := #[]
  -- Not always the class name: each instance of a parameterized structure has its own helpers.
  ident : String
  -- Not the instance's field types (RBS, Lean): the class is declared once, over these parameter names.
  generic : Option (List String × Array (String × Expr)) := none
  -- Not one class per instance: only the first instance of a parameterized structure defines it.
  emitClass : Bool := true
  doc : Option String := none

def PubStruct.flat (s : PubStruct) : Array PubField := s.fields.flatMap (·.flat)

structure PubVariant where
  decl : Name
  ruby : String
  -- Not the constructors' class names alone: each instance of a parameterized inductive has its own helpers.
  ctors : Array (String × String)
  ident : String
  generic : Option (List String) := none
  doc : Option String := none

structure PubParam where
  name : String
  ty : PubType
  leanType : Expr := .bvar 0
  default : Option String := none

-- Not a flag: an `IO` function takes the world and wraps its result only when it can fail.
inductive Effect where
  | pure | base | eio | io
  deriving BEq, Inhabited

structure PubFn where
  decl : Name
  name : String
  params : Array PubParam
  result : PubType
  -- Not part of `result`: Ruby reports a failure by raising, so `Except ε α` returns α or raises ε.
  error : Option PubType := none
  effect : Effect := .pure
  -- Not parameters in Ruby: each proof is checked from the data parameters before it, and Lean gets `nil`.
  proofs : Array (Nat × Name × String × Nat) := #[]
  -- Not proofs: a `Fin e` index is an argument itself, so nothing is inserted for it.
  bounds : Array (Name × String × Nat) := #[]
  doc : Option String := none

-- Not the reason text alone: a tool or agent acting on the output branches on a stable kind.
inductive SkipKind where
  | noCode | unsupportedType | uncheckedCondition | badName | unsupportedCode | unknownName
  deriving BEq, Inhabited, Repr

def SkipKind.id : SkipKind → String
  | .noCode => "no_code"
  | .unsupportedType => "unsupported_type"
  | .uncheckedCondition => "unchecked_condition"
  | .badName => "bad_name"
  | .unsupportedCode => "unsupported_code"
  | .unknownName => "unknown_name"

structure Skip where
  decl : Name
  kind : SkipKind
  why : String
  -- Not a file path: the build holds `.olean` files, and a module name maps to its source by Lake's layout.
  source : Option (Name × Position) := none
  suggestions : Array Name := #[]
  deriving Inhabited

def editDistance (a b : String) : Nat := Id.run do
  let b := b.toList.toArray
  let mut row := (List.range (b.size + 1)).toArray
  for c in a.toList, i in [1:a.length + 1] do
    let mut next := #[i]
    for j in [1:b.size + 1] do
      next := next.push (min (min (row[j]! + 1) (next[j - 1]! + 1)) (row[j - 1]! + if b[j - 1]! == c then 0 else 1))
    row := next
  return row[b.size]!

-- Not every constant: Lean adds thousands of its own, and a typo is nearly always of a definition beside it.
def suggest (env : Environment) (r : Name) : Array Name :=
  let near := env.constants.fold (init := #[]) fun acc n info =>
    if n.getPrefix == r.getPrefix && !n.isInternalDetail && info matches .defnInfo _ | .opaqueInfo _ then acc.push n else acc
  let last (n : Name) := match n with | .str _ s => s | n => n.toString
  let limit := max 1 ((last r).length / 3)
  let scored := near.filterMap fun n =>
    let d := editDistance (last r) (last n)
    if d ≤ limit then some (d, n) else none
  (scored.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.toString < y.2.toString))).toList.take 3 |>.toArray.map (·.2)

def sourceOf (decl : Name) : CoreM (Option (Name × Position)) := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? decl | return none
  let some r ← findDeclarationRanges? decl | return none
  return some (env.header.moduleNames[idx.toNat]!, r.selectionRange.pos)

def Skip.locate (s : Skip) : CoreM Skip := return { s with source := ← sourceOf s.decl }

structure Unproved where
  decl : Name
  axioms : Array Name
  -- Not in `axioms` alone: such a proof may be fine, and a longer limit tells.
  timedOut : Array Name := #[]
  source : Option (Name × Position) := none

-- Not the name Lean gives a private declaration: nobody wrote it.
def Unproved.locate (u : Unproved) : CoreM Unproved :=
  return { decl := privateToUserName u.decl, axioms := u.axioms.map privateToUserName,
           timedOut := u.timedOut.map privateToUserName, source := ← sourceOf u.decl }

def Unproved.why (u : Unproved) (mod : Name) : String :=
  if u.axioms.contains u.decl then "is an axiom: nothing proves it" else
  let mod := (u.source.map (·.1)).getD mod
  let own := (u.axioms.filter (· != ``sorryAx)).toList.map fun ax =>
    s!"the axiom `{ax}`" ++ if u.timedOut.contains ax then " (checking it ran out of time; see --proof-timeout)" else ""
  let holes := if u.axioms.contains ``sorryAx then [s!"`sorry` (`lake build {mod}` shows where)"] else []
  s!"depends on {", ".intercalate (holes ++ own)}"

register_option lydite.proofTimeout : Nat := { defValue := 60, descr := "seconds to run one `native_decide` or `bv_decide` proof again" }

inductive AxiomCheck where
  | trusted | untrusted | timedOut
  deriving BEq

-- Not the axioms of `native_decide` and `bv_decide`: they trust Lean's compiler, as the generated Ruby does.
-- Not their name or source range as proof: a project can make an axiom with the same, so what it states is run again.
def checkAxiom (ax : Name) : CoreM AxiomCheck := do
  if [``propext, ``Classical.choice, ``Quot.sound].contains ax then return .trusted
  unless ax.components.contains `_native do return .untrusted
  -- Not running a written `axiom`: the build never ran it, so it may not end. Its range starts before its name.
  if (← findDeclarationRanges? ax).any fun r => r.range.pos != r.selectionRange.pos then return .untrusted
  let some info := (← getEnv).find? ax | return .untrusted
  let .app (.app (.app (.const ``Eq _) (.const ``Bool _)) e) (.const ``Bool.true _) := info.type | return .untrusted
  let run : CoreM Bool := return (← (Meta.nativeEqTrue `lydite e).run') matches .success _
  -- Not under the heartbeat limit: compiled code does not count them. Not in this thread: a loop there cannot be stopped.
  let task ← (run.run { ← readThe Core.Context with maxHeartbeats := 0 } (← getThe Core.State)).toBaseIO.asTask .dedicated
  let deadline := (← IO.monoMsNow) + 1000 * lydite.proofTimeout.get (← getOptions)
  while !(← IO.hasFinished task) do
    if (← IO.monoMsNow) ≥ deadline then return .timedOut
    IO.sleep 5
  return if task.get matches .ok (true, _) then .trusted else .untrusted

-- Not `checkAxiom`: the build just ran each `native_decide`, and no Ruby value rests on these, so running all
-- of them again would only slow every compile down. A written axiom's range starts before its name.
def builtAxiom (ax : Name) : CoreM Bool := do
  if [``propext, ``Classical.choice, ``Quot.sound].contains ax then return true
  return ax.components.contains `_native && (← findDeclarationRanges? ax).any fun r => r.range.pos == r.selectionRange.pos

def axiomsOf (names : Array Name) : CoreM (Array Name) :=
  names.foldlM (init := #[]) fun acc n => return acc ++ (← collectAxioms n).filter (!acc.contains ·)

-- Not found by `collectAxioms`: the kernel sees a `partial def` or an `initialize` as a constant without its code.
partial def hiddenCode (env : Environment) (library : NameSet) (n : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains n then return
  modify fun (seen, hidden) => (seen.insert n, hidden)
  if (env.getModuleIdxFor? n).any fun i => library.contains env.header.moduleNames[i.toNat]! then return
  let some info := env.find? n | return
  -- Not only for a recursive `n`: Lean compiles any `n._unsafe_rec` as the code of `n`, even one a user declared.
  let code := (Compiler.mkUnsafeRecName n :: (getInitFnNameFor? env n).toList).filter env.contains
  modify fun (seen, hidden) => (seen, hidden ++ code)
  code.forM (hiddenCode env library)
  info.getUsedConstantsAsSet.toArray.forM (hiddenCode env library)

structure PubEnum where
  decl : Name
  ty : PubType
  doc : Option String := none

structure Api where
  mod : Name
  -- Not one check per use: the same subtype in two signatures shares its compiled condition.
  checks : Array (Expr × Name) := #[]
  generics : Array (Expr × PubType) := #[]
  genericCount : Nat := 0
  typeParams : Array (Expr × String) := #[]
  fns : Array PubFn := #[]
  structs : Array PubStruct := #[]
  variants : Array PubVariant := #[]
  enums : Array PubEnum := #[]
  leanTexts : Std.HashMap Expr String := {}
  skipped : Array Skip := #[]
  unproved : Array Unproved := #[]
  -- Not `#[]` when nobody looked: a caller must not take an unchecked module for a proved one.
  unprovedTheorems : Option (Array Unproved) := none
  -- Not by name: a project module may be called `Lean.Extensions`; these come from Lean's own install.
  library : NameSet := {}
  -- Not thrown at once: a signature that turns out unsupported is only skipped, and must not stop compilation.
  clash : Option MessageData := none
  deriving Inhabited

def snakeCase (s : String) : String := Id.run do
  let mut out := ""
  let mut prevLower := false
  for c in s.toList do
    if c.isUpper && prevLower then out := out.push '_'
    out := out.push c.toLower
    prevLower := c.isLower || c.isDigit
  return out

def rubyKeywords : List String :=
  ["alias", "and", "begin", "break", "case", "class", "def", "do", "else", "elsif", "end", "ensure",
   "false", "for", "if", "in", "module", "next", "nil", "not", "or", "redo", "rescue", "retry",
   "return", "self", "super", "then", "true", "undef", "unless", "until", "when", "while", "yield"]

-- Not `_1`..`_9`: Ruby reserves them for numbered block parameters, even as a method or parameter name.
def isNumbered (s : String) : Bool :=
  s.length == 2 && s.front == '_' && s.back.isDigit && s.back != '0'

-- Not checking `taken` before escaping or falling back: `class` and `class_`, or `arg2` and an
-- unnamed second parameter, would both end up as one Ruby name.
def paramName (n : Name) (i : Nat) (taken : Array String) : String := Id.run do
  let s := snakeCase n.toString
  let ok := !n.hasMacroScopes && !s.isEmpty && (s.front.isLower || s.front == '_') &&
    s.all (fun c => c.isAlphanum || c == '_')
  let base := if !ok then s!"arg{i}" else if rubyKeywords.contains s || isNumbered s then s ++ "_" else s
  let mut name := base
  let mut k := 1
  while taken.contains name do
    name := s!"{base}_{k}"
    k := k + 1
  return name

def isIdent (s : String) : Bool :=
  !s.isEmpty && (s.front.isLower || s.front == '_') && s.all (fun c => c.isAlphanum || c == '_') &&
    !rubyKeywords.contains s && !isNumbered s

-- Not allowing these as field names: the Data reader would replace the method callers rely on.
def dataMethods : List String :=
  ["clone", "deconstruct", "deconstruct_keys", "display", "dup", "freeze", "hash", "initialize",
   "inspect", "instance_variables", "itself", "marshal_dump", "marshal_load", "members", "method", "object_id",
   "public_send", "send", "tap", "to_h", "to_s", "with"]

-- Not accepting every Ruby identifier: RBS rejects non-ASCII method names such as `x₁`.
def isMethodName (s : String) : Bool :=
  let body := if s.endsWith "?" || s.endsWith "!" then (s.dropEnd 1).toString else s
  !body.isEmpty && (body.front.isLower || body.front == '_') &&
    body.all (fun c => c.isAlphanum || c == '_')

-- Not allowing these as public method names: they would replace Module methods that callers and
-- generated code (`method(:...)` for closures) rely on.
def moduleMethods : List String :=
  ["class", "clone", "const_get", "define_method", "display", "dup", "extend", "freeze", "hash",
   "include", "inspect", "instance_exec", "instance_method", "instance_variable_get", "instance_variables",
   "is_a?", "method", "methods", "name", "object_id", "private", "public_send", "raise", "respond_to?",
   "send", "tap",
   "then", "to_s"]

-- Not accepting every Ruby constant: RBS rejects non-ASCII names such as `Pπ`.
def isConstName (s : String) : Bool :=
  !s.isEmpty && s.front.isUpper && s.all (fun c => c.isAlphanum || c == '_')

-- Not allowing these as structure names: generated code defines them in the same module.
def generatedConsts : List String := ["ENTRYPOINTS", "LEAN_NAMES", "Lydite"]

-- Not allowing these as the first part of a Ruby path: the RBS names Ruby's classes without `::`.
def rbsCoreConsts : List String := ["Integer", "String", "Float", "Array", "Hash"]

-- Not `::` in method names: the private converters of `Shop::Account` are `encode_Shop_Account`.
def structIdent (ruby : String) : String := ruby.replace "::" "_"

abbrev PubM := StateT Api CoreM

def docOf (n : Name) : PubM (Option String) := do
  let doc ← findSimpleDocString? (← getEnv) n
  return doc.map (·.trimAscii.toString) |>.filter (!·.isEmpty)

def nameClash (m : MessageData) : PubM Unit :=
  modify fun a => if a.clash.isSome then a else { a with clash := some m }

-- Not Lean's own library: its types (`Lean.Json`, `Std.Format`) have internals Ruby callers should not build.
def libraryModule (env : Environment) (library : NameSet) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[idx.toNat]!
  guard (library.contains m)
  pure m

-- Not only names under the module's namespace: a type declared elsewhere, in this module (`structure Invoice`
-- above `namespace Orders`) or in an imported one (`Common.Money`), nests under the Ruby module all the same.
-- Not a top-level `::Common::Money`: two generated files would both define it, so each file gets its own class.
def constPath (n : Name) : PubM (Option (List String)) := do
  let mod := (← get).mod
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | return none
  -- Not by the namespace: a module named `System` would otherwise take in Lean's `System.FilePath`.
  if (libraryModule env (← get).library n).isSome && env.getModuleIdx? mod != some idx then return none
  let rel := if mod.isPrefixOf n && n != mod then n.replacePrefix mod .anonymous else n
  unless !rel.isAnonymous && !rel.isInternal do return none
  let parts := rel.components.filterMap fun | .str .anonymous p => some p | _ => none
  unless parts.length == rel.components.length do return none
  let path := parts.map String.capitalize
  return some path

def checkReserved (n : Name) (ruby : String) : PubM Unit := do
  let path := ruby.splitOn "::"
  if let some g := path.head?.filter generatedConsts.contains then
    nameClash m!"`{n}` would clash with the generated `{g}` constant in Ruby; rename it"
  if let some g := path.head?.filter rbsCoreConsts.contains then
    nameClash m!"`{n}` would hide Ruby's `{g}` in the generated RBS; move it into another namespace"

def checkHelperName (decl : Name) (ruby : String) : PubM Unit := do
  let a ← get
  let taken := a.structs.map (fun s => (s.decl, s.ruby)) ++ a.variants.map fun v => (v.decl, v.ruby)
  if let some (other, _) := taken.find? fun (_, r) => r != ruby && structIdent r == structIdent ruby then
    nameClash m!"`{decl}` and `{other}` both need the Ruby helper `encode_{structIdent ruby}`; rename one"

def methodName (n : Name) : String := n.mangle

-- Not trusting the caller: Ruby cannot supply the proof, so the condition is compiled and run at the
-- entry. Not every condition: one without a `Decidable` instance cannot be run.
def checkFn (prop : Expr) (xs : Array Expr) : MetaM (Option Expr) := do
  let some inst ← Meta.synthInstance? (mkApp (mkConst ``Decidable) prop) | return none
  let body ← instantiateMVars (← Meta.mkLambdaFVars xs (mkApp2 (mkConst ``Decidable.decide) prop inst))
  return if body.hasMVar || body.hasFVar then none else some body

-- Not the pretty-printer's line breaks: the condition goes into a one-line error message.
def propText (prop : Expr) : MetaM String :=
  return " ".intercalate (((toString (← Meta.ppExpr prop)).splitOn "\n").map (·.trimAscii.toString))

-- Not the proofs themselves: Ruby has none to give. Each proof field becomes its condition over the
-- data fields before it, or `none` when it cannot be run.
def fieldConditions (ctorType : Expr) : MetaM (Array (Option (Option (Expr × String × Nat)))) :=
  Meta.forallTelescope ctorType fun xs _ => do
    let mut out := #[]
    let mut dataXs := #[]
    for x in xs do
      -- Not the `autoParam` wrapper: it names the tactic that fills the proof in Lean, not the condition.
      let t := (← Meta.inferType x).cleanupAnnotations
      if ← Meta.isProp t then
        let fn ← try checkFn t dataXs catch _ => pure none
        out := out.push (some (fn.map (·, ← propText t, dataXs.size)))
      else
        dataXs := dataXs.push x
        out := out.push none
    return out

def rubyPath (mod : Name) : String := "::".intercalate (mod.components.map (·.toString))

def natValue? (e : Expr) : MetaM (Option Nat) := do
  if let .lit (.natVal n) ← Meta.whnf e then return some n
  -- Not whnf alone: it stops at `Nat.succ 4` without folding it.
  Meta.evalNat e

def intValue? (e : Expr) : MetaM (Option Int) := do
  match_expr ← Meta.whnf e with
  | Int.ofNat a => return (← natValue? a).map Int.ofNat
  | Int.negSucc a => return (← natValue? a).map Int.negSucc
  | _ => return none

-- Not plain `String.quote`: Ruby interpolates `#{` inside double quotes.
def rubyStr (s : String) : String := s.quote.replace "#" "\\#"

-- Not any map of size 0: one made with its own capacity has more buckets, which changes the order of what is added to it.
def emptyTable (ty : Expr) (empty : Name) (e : Expr) : MetaM Bool := do
  Meta.isDefEq e (← Meta.mkAppOptM empty (ty.getAppArgs.map some |>.push (some (mkNatLit 8))))

-- Not evaluating arbitrary terms: only a default that reduces to a literal has an obvious Ruby spelling.
mutual
partial def rubyLiteral (structs : Array PubStruct) (pt : PubType) (e : Expr) (depth := 8) : MetaM (Option String) := do
  -- Not failing the compile: a default that cannot be reduced (too large, too slow) just stays required.
  -- Not `try`: it lets the recursion and time limits through.
  -- Not the whole budget: a default is a small literal or stays required, and the rest of the run needs time.
  tryCatchRuntimeEx (withTheReader Core.Context ({ · with maxHeartbeats := 10000 * 1000 }) <| withCurrHeartbeats do
    match pt with
    | .nat => return (← natValue? e).map toString
    | .uint l _ => return (← natValue? (mkApp (mkConst (.str (.mkSimple l) "toNat")) e)).map toString
    | .fin _ => return (← natValue? (← Meta.mkAppM ``Fin.val #[e])).map toString
    | .bitvec _ => return (← natValue? (← Meta.mkAppM ``BitVec.toNat #[e])).map toString
    | .sint l b =>
      -- Not `toInt`: it does not reduce to a literal; the bits as a Nat do.
      let u := if l == "ISize" then "USize" else "U" ++ l
      let bits := mkApp (mkConst (.str (.mkSimple l) s!"to{u}")) e
      let some n ← natValue? (mkApp (mkConst (.str (.mkSimple u) "toNat")) bits) | return none
      return some (toString (if n < 2 ^ (b - 1) then (n : Int) else (n : Int) - 2 ^ b))
    | .int => return (← intValue? e).map toString
    | .rat =>
      -- Not the default transparency: the decimal `0.1` is an irreducible definition.
      Meta.withTransparency .all do
        let some n ← intValue? (mkApp (mkConst ``Rat.num) e) | return none
        let some d ← natValue? (mkApp (mkConst ``Rat.den) e) | return none
        return some (if d == 1 then s!"{n}r" else s!"{n}/{d}r")
    | .bool =>
      let e ← Meta.whnf e
      return if e.isConstOf ``true then some "true" else if e.isConstOf ``false then some "false" else none
    | .enum _ syms =>
      let .const c _ ← Meta.whnf e | return none
      let some (.ctorInfo ci) := (← getEnv).find? c | return none
      return syms[ci.cidx]?.map (":" ++ ·)
    | .option t =>
      match_expr ← Meta.whnf e with
      | Option.none _ => return some "nil"
      | Option.some _ a => rubyLiteral structs t a depth
      | _ => return none
    | .unit => return if (← Meta.whnf e).isConstOf ``PUnit.unit then some "nil" else none
    | .string =>
      let .lit (.strVal v) ← Meta.whnf e | return none
      return some (rubyStr v)
    | .char => return (← natValue? (mkApp (mkConst ``Char.toNat) e)).map fun n => rubyStr (String.singleton (Char.ofNat n))
    -- Not a non-empty literal: its elements would need their own conversion; an empty one is by far the common default.
    | .list _ => return if (← natValue? (← Meta.mkAppM ``List.length #[e])) == some 0 then some "[]" else none
    | .array _ => return if (← natValue? (← Meta.mkAppM ``Array.size #[e])) == some 0 then some "[]" else none
    | .map .. =>
      let ty ← Meta.whnfR (← Meta.inferType e)
      let empty ← if ty.isAppOf ``Std.TreeMap then pure ((← natValue? (← Meta.mkAppM ``Std.TreeMap.size #[e])) == some 0)
        else emptyTable ty ``Std.HashMap.emptyWithCapacity e
      return if empty then some "{}" else none
    | .set .. =>
      let ty ← Meta.whnfR (← Meta.inferType e)
      let empty ← if ty.isAppOf ``Std.TreeSet then pure ((← natValue? (← Meta.mkAppM ``Std.TreeSet.size #[e])) == some 0)
        else emptyTable ty ``Std.HashSet.emptyWithCapacity e
      return if empty then some "::Set.new" else none
    | .struct r => structLiteral structs (structIdent r) r e depth
    | .generic r id .. => structLiteral structs id r e depth
    | .float | .float32 | .date | .time | .bytes | .slice | .prod .. | .subtype .. | .param _ | .vector .. => return none) fun _ => return none

partial def structLiteral (structs : Array PubStruct) (ident ruby : String) (e : Expr) (depth : Nat) : MetaM (Option String) := do
  -- Not any depth or length: Ruby fails to load a file with a literal nested thousands deep.
  let depth + 1 := depth | return none
  let v ← Meta.whnf e
  let .const c _ := v.getAppFn | return none
  let some (.ctorInfo ci) := (← getEnv).find? c | return none
  let .str _ short := c | return none
  let whole := isStructure (← getEnv) ci.induct
  let ruby := if whole then ruby else s!"{ruby}::{short.capitalize}"
  if ci.numFields == 0 then return some s!"{ruby}.new"
  let some s := structs.find? (·.ident == if whole then ident else s!"{ident}_{short.capitalize}") | return none
  let some fields ← fieldLiterals structs s v depth | return none
  -- Not the fields that `new` fills in with the same value.
  let given := fields.filter fun (f, l) => f.default != some l
  let literal := s!"{ruby}.new{if given.isEmpty then "" else s!"({", ".intercalate (given.map fun (f, l) => s!"{f.name}: {l}").toList})"}"
  return if literal.length ≤ 1000 then some literal else none

partial def fieldLiterals (structs : Array PubStruct) (s : PubStruct) (v : Expr) (depth : Nat) : MetaM (Option (Array (PubField × String))) := do
  let .const c _ := v.getAppFn | return none
  let some (.ctorInfo ci) := (← getEnv).find? c | return none
  let data ← (v.getAppArgs.extract ci.numParams v.getAppNumArgs).filterM fun a => return !(← Meta.isProof a)
  unless data.size == s.fields.size do return none
  let mut out := #[]
  for f in s.fields, a in data do
    if f.inherited.isEmpty then
      let some l ← rubyLiteral structs f.ty a depth | return none
      out := out.push (f, l)
    else
      let .struct r := f.ty | return none
      let some parent := structs.find? (·.ident == structIdent r) | return none
      let some ls ← fieldLiterals structs parent (← Meta.whnf a) depth | return none
      -- Not the parent's own fields: `extends` may have given them other defaults.
      out := out ++ f.inherited.filterMap fun g => (ls.find? (·.1.name == g.name)).map fun (_, l) => (g, l)
  return some out
end

-- Not `mkConst d` alone: a parameterized structure's default takes the type parameters first.
def fieldDefault (structs : Array PubStruct) (pt : PubType) (d : Name) : MetaM (Option String) := do
  let c ← mkConstWithLevelParams d
  Meta.forallTelescope (← Meta.inferType c) fun xs _ => rubyLiteral structs pt (mkAppN c xs)

-- Not `whnf`: only an `abbrev` is another name for its type; a plain `def` is meant to hide it.
def unfoldAbbrev (ty : Expr) : PubM Expr := (Meta.whnfR ty).run'

-- Not the type as written: `Shop.Qty` for `abbrev Qty := Fin maxQty` would hide the `Fin 7` a caller has to meet.
partial def spellType (ty : Expr) : MetaM Expr :=
  Meta.transform ty (pre := fun e => do
    let t ← Meta.whnfR (← Meta.inferType e)
    if t.isConstOf ``Nat then return .done ((← natValue? e).map mkNatLit |>.getD e)
    -- Not inside a condition: `n > 0` is itself an abbreviation, of `0 < n`.
    unless t.isSort && !t.isProp do return .done e
    if e.isConstOf ``Unit then return .done e
    -- Not the first argument alone: Lean prints the type that the condition's binder has.
    if let .app (.app s@(.const ``Subtype _) base) (.lam x _ p bi) := e then
      let base ← spellType base
      return .done (mkApp2 s base (.lam x base p bi))
    let unfolded ← Meta.whnfR e
    return if unfolded == e then .continue else .visit unfolded)

-- Not the parameter's plain name: a definition of the module may have it.
def paramConst (name : String) : Expr := mkConst (.num (.mkSimple name) 0)

-- Not the text yet: only `--json` shows it, and its cost must not count against the definition being read.
def leanTypeOf (ty : Expr) : PubM Expr := do
  let params := (← get).typeParams
  return ty.cleanupAnnotations.replaceFVars (params.map (·.1)) (params.map (paramConst ·.2))

def leanText (params : Array String) (ty : Expr) : MetaM String := do
  let decls : Array (Name × (Array Expr → MetaM Expr)) := params.map fun n => (.mkSimple n, fun _ => pure (mkSort 1))
  -- Not the default options: they print a subtype without the type it restricts.
  withOptions (·.setBool `pp.funBinderTypes true) <| Meta.withLocalDeclsD decls fun xs => do
    let ty := ty.replace fun e => (params.findIdx? (paramConst · == e)).map (xs[·]!)
    -- Not failing the compile, nor `try`: a size that takes too long to compute stays as written.
    tryCatchRuntimeEx
      ((withTheReader Core.Context ({ · with maxHeartbeats := 10000 * 1000 }) <| withCurrHeartbeats do propText (← spellType ty)) : MetaM _)
      fun _ => withCurrHeartbeats <| propText ty

-- Not a Data per constructor: an inductive whose constructors carry no fields is a plain set of
-- names, which Ruby spells as Symbols.
def pubEnum (env : Environment) (n : Name) : Option PubType := do
  let .inductInfo i ← env.find? n | none
  guard (i.numParams == 0 && i.numIndices == 0 && !i.isRec && !i.ctors.isEmpty && i.type != .sort .zero)
  let syms ← i.ctors.mapM fun c => do
    let .ctorInfo ci ← env.find? c | none
    let .str _ short := c | none
    let sym := snakeCase short
    guard (ci.numFields == 0 && isMethodName sym && !sym.endsWith "?" && !sym.endsWith "!")
    pure sym
  guard (syms.eraseDups.length == syms.length)
  pure (.enum n.toString syms)

def slotOf (info : Compiler.LCNF.CtorInfo) : Compiler.LCNF.CtorFieldInfo → Option Slot
  | .object i _ => some (.obj i)
  | .scalar _ off _ => some (.scalar ((info.size + info.usize) * 8 + off))
  | .usize i => some (.scalar (i * 8))
  | _ => none

-- Not `v[0]`, `v.each` or `v.map`, but `[*v]` and `(t0, t1)`: an Array may define its own methods, and the conversion
-- would see other elements than the check.
def PubType.tupleParam (t : PubType) : String :=
  s!"({", ".intercalate ((List.range t.arity).map (s!"t{·}"))})"

-- Not `|e|` for a tuple: taking it apart in the parameter needs no copy. The position (`tail`) says its names are bound.
def PubType.elemParam (e : PubType) : String × Option Nat :=
  if e.reprBase matches .prod .. then (e.reprBase.tupleParam, some 0) else ("e", none)

-- Not keeping the caller's Array or String in a Data: changing it later would get past the checks
-- in `initialize`.
def PubType.frozen (t : PubType) (v : String) (tail : Option Nat := none) (decoded := false) : String :=
  match t, v with
  -- Not a second copy of what `decode` built: at every level of a deep value it would take quadratic time.
  | .generic _ _ _ copy _, v => if decoded then v else v ++ copy
  -- Not the String in its own encoding: a kept Data comes back from Lean as it is, and results are UTF-8.
  | .string, v | .char, v | .slice, v =>
    if decoded then s!"-{v}" else s!"-({v}.encoding == ::Encoding::UTF_8 ? Lydite.bare({v}) : {v}.encode(::Encoding::UTF_8))"
  | .bytes, v => s!"{v}.b.freeze"
  -- Not the caller's object: a Data rebuilt from Lean's result would differ from it in calendar, zone and precision.
  | .date, v => if decoded then s!"{v}.freeze" else s!"Lydite.gregorian({v}).freeze"
  | .time, v => if decoded then s!"{v}.freeze" else s!"Lydite.utc({v}).freeze"
  | .list e, v | .array e, v | .vector e _, v =>
    let (arg, tail) := e.elemParam
    let x := e.frozen "e" tail decoded
    (if x == "e" then s!"::Array.new({v})" else s!"{if decoded then v else s!"[*{v}]"}.map \{ |{arg}| {x} }") ++ ".freeze"
  -- Not a plain `to_h`: an identity Hash would lose the keys it holds twice.
  -- Not `{v}` again inside the block: a field named like the block variable would be compared with itself.
  | .map k e .., v =>
    let entry := s!"\{ |k, e| [{k.frozen "k" none decoded}, {e.frozen "e" none decoded}] }"
    let (from_, copy, size) := if decoded then (v, s!"m.to_h {entry}", "c.size") else
      (s!"Lydite.contents({v})", s!"Lydite.pairs(m) {entry}.to_h", "c.size * 2")
    s!"{from_}.then \{ |m| {copy}.tap \{ |c| " ++
      s!"raise ::ArgumentError, \"Hash has keys that are distinct in Ruby but equal in Lean\" if {size} != m.size } }.freeze"
  | .set e .., v => s!"{if decoded then v else s!"Lydite.contents({v})"}.then \{ |m| ::Set.new(m) \{ |e| {e.frozen "e" none decoded} }.tap \{ |c| " ++
    "raise ::ArgumentError, \"Set has elements that are distinct in Ruby but equal in Lean\" if c.size != m.size } }.freeze"
  | .option e, v => let x := e.frozen v none decoded; if x == v then v else s!"(nil.equal?({v}) ? nil : {x})"
  | .subtype b .., v => b.frozen v tail decoded
  | .prod a b, v =>
    let k := tail.getD 0
    let rest := if b matches .prod .. then b.frozen v (some (k + 1)) decoded else b.frozen s!"t{k + 1}" none decoded
    let els := s!"{a.frozen s!"t{k}" none decoded}, {rest}"
    match tail with
    | none => s!"{if decoded then v else s!"[*{v}]"}.then \{ |{t.tupleParam}| [{els}].freeze }"
    | some 0 => s!"[{els}].freeze"
    | _ => els
  | _, v => v


-- Not the collection alone: keys distinct in Ruby may be equal in Lean (an identity Hash, Float32 rounding,
-- a custom comparator), and building it would drop entries silently; `none` says so.
def distinct (ty xs c : Expr) (size : Name) : MetaM Expr :=
  Meta.withLetDecl `c ty c fun v => do
    let same ← Meta.mkAppM ``BEq.beq #[← Meta.mkAppM size #[v], ← Meta.mkAppM ``Array.size #[xs]]
    let body ← Meta.mkAppM ``cond #[same, ← Meta.mkAppM ``Option.some #[v], ← Meta.mkAppOptM ``Option.none #[ty]]
    Meta.mkLetFVars #[v] body

-- Not `ofList`: it starts at 8 and hashes every key again each time the table grows.
-- Not first to last: an insert puts its entry first in its bucket, so the order would turn around on each trip through
-- Ruby. It can still change for a table made with its own capacity, or after entries were removed.
def ofHashed (ty : Expr) (empty insertMany : Name) (xs : Expr) : MetaM Expr := do
  -- Not less than 8: that is what an empty map starts with, and the order of the entries depends on it.
  let size ← Meta.mkAppM ``max #[← Meta.mkAppM ``Array.size #[xs], mkNatLit 8]
  let table ← Meta.mkAppOptM empty (ty.getAppArgs.map some |>.push (some size))
  Meta.mkAppM insertMany #[table, ← Meta.mkAppM ``Array.reverse #[xs]]

-- Not the instances of the key's type: the map may have a hash of its own.
-- Not a bare insert: it puts the key first in its bucket, where a new conversion puts the last key last.
-- Not for a table that grew: that turns its buckets around.
-- Not for a long bucket: a poor hash would make each added key take quadratic time.
-- Not for a map of another size than the Hash: two of its keys are equal in Lean.
-- Not `fresh` for a map of the old size: it makes and frees a table, which takes as long as the update.
def updateHashed (beq hashable : Expr) (fresh : MetaM Expr) : Elab.TermElabM (TSyntax `term) := do
  let fresh ← Elab.Term.exprToSyntax (← fresh)
  let beq ← Elab.Term.exprToSyntax beq
  let hashable ← Elab.Term.exprToSyntax hashable
  `(letI := $beq; letI := $hashable; fun m removed changed added =>
  let old := m
  let m := Array.foldl (fun m k => Std.HashMap.erase m k) m removed
  let m := Std.HashMap.insertMany m changed
  let m := Array.foldl (fun m e => Option.bind m fun m =>
    let buckets := m.inner.inner.buckets
    let mates := dite (LT.lt 0 buckets.size)
      (fun h =>
        let i := Std.DHashMap.Internal.mkIdx buckets.size h (hash e.1)
        Std.DHashMap.Internal.AssocList.toList (Array.uget buckets i.1 i.2))
      (fun _ => List.nil)
    cond (Nat.ble (List.length mates) 8)
      (Option.some (List.foldl (fun m x => Std.HashMap.insert (Std.HashMap.erase m x.1) x.1 x.2) (Std.HashMap.insert m e.1 e.2) (List.reverse mates)))
      Option.none) (Option.some m) added
  Option.bind m fun m => cond (and (Nat.beq (Nat.add m.size removed.size) (Nat.add old.size added.size))
      (and (Nat.beq (Std.HashMap.Internal.numBuckets m) (Std.HashMap.Internal.numBuckets old))
        (or (Nat.beq m.size old.size) ($fresh m))))
    (Option.some m) Option.none)

def updateTree : Elab.TermElabM (TSyntax `term) := `(fun m removed changed added =>
  let size := Nat.add m.size added.size
  let m := Std.TreeMap.insertMany (Std.TreeMap.insertMany (Std.TreeMap.eraseMany m removed) changed) added
  cond (Nat.beq (Nat.add m.size removed.size) size) (Option.some m) Option.none)

-- Not for keys compared in a way of their own: an insert might add an entry, or replace another one.
def updated (ty α β : Expr) (update : Elab.TermElabM (TSyntax `term)) (laws : List Name) (eq : Expr) : MetaM (Option (MetaM Expr)) := do
  for law in laws do
    let some lawful ← try Meta.synthInstance? (← Meta.mkAppOptM law #[α, eq]) catch _ => pure none | return none
    -- Not trusting laws proved by `sorry`: an update relies on them, and a wrong one gives another result.
    let trusted ← (← axiomsOf (← instantiateMVars lawful).getUsedConstants).allM fun ax => return (← checkAxiom ax) == .trusted
    unless trusted do return none
  return some do
    let pairs ← Meta.mkAppM ``Array #[← Meta.mkAppM ``Prod #[α, β]]
    let type ← mkArrow ty <| ← mkArrow (← Meta.mkAppM ``Array #[α]) <| ← mkArrow pairs <| ← mkArrow pairs (← Meta.mkAppM ``Option #[ty])
    Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
      let e ← Elab.Term.elabTermEnsuringType (← update) type
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e

-- Not true after an erase, or with a capacity of its own: Ruby's copy would give a smaller table, in another order.
def freshHashed (ty : Expr) (empty size buckets : Name) : MetaM Expr :=
  Meta.withLocalDeclD `m ty fun m => do
    let capacity ← Meta.mkAppM ``max #[← Meta.mkAppM size #[m], mkNatLit 8]
    let table ← Meta.mkAppOptM empty (ty.getAppArgs.map some |>.push (some capacity))
    Meta.mkLambdaFVars #[m] (← Meta.mkAppM ``Nat.beq #[← Meta.mkAppM buckets #[m], ← Meta.mkAppM buckets #[table]])

-- Not an update of its own: a set is a map to `Unit`, with the same buckets.
def updatedSet (ty α beq hashable : Expr) : MetaM (Option (MetaM Expr)) := do
  let map ← Meta.mkAppOptM ``Std.HashMap #[α, mkConst ``Unit, beq, hashable]
  let fresh := freshHashed map ``Std.HashMap.emptyWithCapacity ``Std.HashMap.size ``Std.HashMap.Internal.numBuckets
  let some update ← updated map α (mkConst ``Unit) (updateHashed beq hashable fresh) [``LawfulBEq] beq | return none
  return some do
    let elems ← Meta.mkAppM ``Array #[α]
    let type ← mkArrow ty <| ← mkArrow elems <| ← mkArrow elems (← Meta.mkAppM ``Option #[ty])
    Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
      let update ← Elab.Term.exprToSyntax (← update)
      let beq ← Elab.Term.exprToSyntax beq
      let hashable ← Elab.Term.exprToSyntax hashable
      let e ← Elab.Term.elabTermEnsuringType (← `(letI := $beq; letI := $hashable; fun s removed added =>
        Option.map Std.HashSet.mk ($update s.inner removed Array.empty (Array.map (fun x => (x, Unit.unit)) added)))) type
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e

def updatedTreeSet (ty α cmp : Expr) : MetaM (Option (MetaM Expr)) := do
  let map ← Meta.mkAppOptM ``Std.TreeMap #[α, mkConst ``Unit, cmp]
  let some update ← updated map α (mkConst ``Unit) updateTree [``Std.TransCmp, ``Std.LawfulEqCmp] cmp | return none
  return some do
    let elems ← Meta.mkAppM ``Array #[α]
    let type ← mkArrow ty <| ← mkArrow elems <| ← mkArrow elems (← Meta.mkAppM ``Option #[ty])
    Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
      let update ← Elab.Term.exprToSyntax (← update)
      let e ← Elab.Term.elabTermEnsuringType (← `(fun s removed added =>
        Option.map Std.TreeSet.mk ($update s.inner removed Array.empty (Array.map (fun x => (x, Unit.unit)) added)))) type
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e

-- Not always `A`, `B`: in RBS a parameter `A` would hide a type of the module that is also named `A`.
def typeParamNames (n : Nat) : PubM (List String) := do
  let env ← getEnv
  let mod := (← get).mod
  let isType (c : String) := [mod, .anonymous].any fun p => [c, c.toLower].any fun x =>
    env.isNamespace (.str p x) || env.find? (.str p x) matches some (.inductInfo _)
  let letters := (List.range 26).map fun k => String.singleton (Char.ofNat (65 + k))
  let numbered := (List.range (n + 26)).map (s!"T{·}")
  return (letters ++ numbered).filter (!isType ·) |>.take n

def genericRbs (path : List String) (args : Array PubType) : String :=
  s!"{"::".intercalate path}[{", ".intercalate (args.map PubType.rbs).toList}]"

def PubType.tupleEnds : PubType → List String
  | .prod a b => a.tupleEnds ++ match b with | .param n => [n] | _ => b.tupleEnds
  | .option e | .list e | .array e | .vector e _ | .set e .. | .subtype e .. => e.tupleEnds
  | .map k e .. => k.tupleEnds ++ e.tupleEnds
  | .generic _ _ _ _ ends => ends
  | _ => []

-- Not `α × β` with a tuple for `β`: Ruby sees `[a, b, c]`, and the class's RBS promises `[A, B]`.
def flattens (names : List String) (args : Array PubType) (decl : PubStruct) : Bool :=
  let tuples := names.zip args.toList |>.filterMap fun (n, t) => if t matches .prod .. then some n else none
  decl.fields.any fun f => f.ty.tupleEnds.any tuples.contains

mutual
partial def pubType (ty : Expr) : PubM (Option PubType) := do
  match ty with
  | .const ``Nat [] => return some .nat
  | .const ``Int [] => return some .int
  | .const ``String [] => return some .string
  | .const ``String.Slice [] => return some .slice
  | .const ``ByteArray [] => return some .bytes
  -- Not a class of its own: inside generated code a FloatArray is already an Array of Floats.
  | .const ``FloatArray [] => return some (.array .float)
  | .const ``Char [] => return some .char
  | .const ``UInt8 [] => return some (.uint "UInt8" 8)
  | .const ``UInt16 [] => return some (.uint "UInt16" 16)
  | .const ``UInt32 [] => return some (.uint "UInt32" 32)
  | .const ``UInt64 [] => return some (.uint "UInt64" 64)
  | .const ``USize [] => return some (.uint "USize" 64)
  | .const ``Int8 [] => return some (.sint "Int8" 8)
  | .const ``Int16 [] => return some (.sint "Int16" 16)
  | .const ``Int32 [] => return some (.sint "Int32" 32)
  | .const ``Int64 [] => return some (.sint "Int64" 64)
  | .const ``ISize [] => return some (.sint "ISize" 64)
  | .const ``Bool [] => return some .bool
  | .const ``Float [] => return some .float
  | .const ``Rat [] => return some .rat
  | .const ``Std.Time.PlainDate [] => return some .date
  | .const ``Std.Time.Timestamp [] => return some .time
  | .const ``Float32 [] => return some .float32
  -- Not a bound that depends on an argument: the entry check needs a number known at compile time.
  | .app (.const ``Fin _) n => return (← try (natValue? n).run' catch _ => pure none).map .fin
  | .app (.const ``BitVec _) n => return (← try (natValue? n).run' catch _ => pure none).map .bitvec
  | .const ``Unit [] | .const ``PUnit _ => return some .unit
  | .app (.app (.const ``optParam _) t) _ => pubType t
  | .app (.const ``List _) t => return (← pubType t).map .list
  | .app (.const ``Array _) t => return (← pubType t).map .array
  | .app (.app (.const ``Vector _) t) n =>
    let some n ← try (natValue? n).run' catch _ => pure none | return none
    return (← pubType t).map (.vector · n)
  | .app (.app (.app (.app (.const ``Std.HashMap _) α) β) beq) hashable => pubMap ty α β (ofHashed ty ``Std.HashMap.emptyWithCapacity ``Std.HashMap.insertMany) ``Std.HashMap.toArray ``Std.HashMap.size (← (updated ty α β (updateHashed beq hashable (freshHashed ty ``Std.HashMap.emptyWithCapacity ``Std.HashMap.size ``Std.HashMap.Internal.numBuckets)) [``LawfulBEq] beq).run') (freshHashed ty ``Std.HashMap.emptyWithCapacity ``Std.HashMap.size ``Std.HashMap.Internal.numBuckets)
  | .app (.app (.app (.const ``Std.TreeMap _) α) β) cmp => pubMap ty α β (fun xs => do Meta.mkAppM ``Std.TreeMap.ofList #[← Meta.mkAppM ``Array.toList #[xs], cmp]) ``Std.TreeMap.toArray ``Std.TreeMap.size (← (updated ty α β updateTree [``Std.TransCmp, ``Std.LawfulEqCmp] cmp).run')
  | .app (.app (.app (.const ``Std.HashSet _) α) beq) hashable => pubSet ty α (ofHashed ty ``Std.HashSet.emptyWithCapacity ``Std.HashSet.insertMany) ``Std.HashSet.toArray ``Std.HashSet.size (← (updatedSet ty α beq hashable).run') (freshHashed ty ``Std.HashSet.emptyWithCapacity ``Std.HashSet.size ``Std.HashSet.Internal.numBuckets)
  | .app (.app (.const ``Std.TreeSet _) α) cmp => pubSet ty α (fun xs => do Meta.mkAppM ``Std.TreeSet.ofList #[← Meta.mkAppM ``Array.toList #[xs], cmp]) ``Std.TreeSet.toArray ``Std.TreeSet.size (← (updatedTreeSet ty α cmp).run')
  | .app (.app (.const ``Subtype _) α) p =>
    let some base ← pubType α | return none
    let some (check, prop) ← pubCheck ty α p | return none
    return some (.subtype base check prop)
  | .app (.app (.const ``Prod _) a) b =>
    let some a ← pubType a | return none
    return (← pubType b).map (.prod a)
  | .app (.const ``Option _) t =>
    -- Not nesting, and not `Option Unit`: `nil` could not tell `none` from `some none` or `some ()`.
    return (← pubType t).bind fun e => match e.reprBase with | .option _ | .unit => none | _ => some (.option e)
  | .const n [] =>
    if let some s ← pubStruct n then return some (.struct s.ruby)
    if let some e := pubEnum (← getEnv) n then
      unless (← get).enums.any (·.decl == n) do
        let doc ← docOf n
        modify fun a => { a with enums := a.enums.push { decl := n, ty := e, doc } }
      return some e
    if let some v ← pubVariant n then return some (.struct v)
    pubAlias ty
  | .fvar _ => return ((← get).typeParams.find? (·.1 == ty)).map (.param ·.2)
  | _ =>
    if let some g ← pubGeneric ty then return some g
    pubAlias ty

partial def pubArgs (args : Array Expr) : PubM (Option (Array PubType)) := do
  let mut out := #[]
  for a in args do
    let some t ← pubType a | return none
    out := out.push t
  return some out

-- Not a class per instance (`BoxNat`): Ruby callers expect one `Box`, as RBS's `Box[Integer]`.
partial def pubGeneric (ty : Expr) : PubM (Option PubType) := do
  if let some (_, t) := (← get).generics.find? (·.1 == ty) then return some t
  let .const n _ := ty.getAppFn | return none
  let args := ty.getAppArgs
  let env ← getEnv
  let some (.inductInfo i) := env.find? n | return none
  unless !args.isEmpty && i.numParams == args.size && i.numIndices == 0 do return none
  -- Not an instance inside a class's own declaration: it needs only the RBS name, and two types that
  -- refer to each other would declare one another without end.
  let params := (← get).typeParams
  if ty.hasAnyFVar (fun f => params.any (·.1 == .fvar f)) then
    let some path ← constPath n | return none
    let some argTypes ← pubArgs args | return none
    return some (.generic ("::".intercalate path) "" (genericRbs path argTypes) "" (argTypes.toList.flatMap PubType.tupleEnds))
  unless i.ctors.length == 1 && isStructure env n do return ← pubGenericVariant ty i args
  let [c] := i.ctors | return none
  if i.isRec then return none
  let some path ← constPath n | return none
  let some argTypes ← pubArgs args | return none
  let ruby := "::".intercalate path
  let trivial := (← Compiler.LCNF.hasTrivialImpureStructure? n).isSome
  -- Not the instance's field types: the class is declared once, over its type parameters.
  let names ← typeParamNames args.size
  let fvars ← args.mapM fun _ => return Expr.fvar (← mkFreshFVarId)
  let saved ← get
  modify fun a => { a with typeParams := fvars.zip names.toArray }
  let decl? ← pubCtor n c path trivial none fvars (some ("", (names, #[])))
  -- Not the whole state: a condition compiled meanwhile stays in the environment under its name.
  set { saved with checks := (← get).checks }
  let some decl := decl? | return none
  if flattens names argTypes decl then return none
  let ident := s!"g{saved.genericCount}_{structIdent ruby}"
  modify fun a => { a with genericCount := a.genericCount + 1 }
  let some s ← pubCtor n c path trivial none args (some (ident, (names, decl.fields.map fun f => (f.ty.rbs, f.leanType)))) | return none
  -- Not the caller's object in a Data: its Arrays and Strings could change after the check.
  let copies := s.fields.filterMap fun f =>
    let v := s!"g.{f.name}"
    let c := f.ty.frozen v
    if c == v then none else some s!"{f.name}: {c}"
  let copy := if copies.isEmpty then "" else s!".then \{ |g| g.with({", ".intercalate copies.toList}) }"
  let t := PubType.generic ruby s.ident (genericRbs path argTypes) copy
  modify fun a => { a with generics := a.generics.push (ty, t) }
  return some t

-- Not a guard against endless instances: Lean keeps the parameters fixed in every recursive use,
-- and a type that changes them (`Nest (α × α)`) takes them as indices.
partial def pubGenericVariant (ty : Expr) (i : InductiveVal) (args : Array Expr) : PubM (Option PubType) := do
  if i.ctors.isEmpty || i.type.getForallBody == .sort .zero then return none
  let some path ← constPath i.name | return none
  let some argTypes ← pubArgs args | return none
  let ruby := "::".intercalate path
  if let some other := (← get).variants.find? fun v => v.ruby == ruby && v.decl != i.name then
    nameClash m!"`{i.name}` and `{other.decl}` both become the Ruby module `{ruby}`"
  if let some other := (← get).structs.find? (·.ruby == ruby) then
    nameClash m!"`{i.name}` and `{other.decl}` both become the Ruby constant `{ruby}`"
  checkHelperName i.name ruby
  let trivial ← if i.ctors.length == 1 then pure (← Compiler.LCNF.hasTrivialImpureStructure? i.name).isSome else pure false
  let names ← typeParamNames args.size
  let levels := ty.getAppFn.constLevels!
  let ctorPath (c : Name) := path ++ [c.getString!.capitalize]
  let saved ← get
  -- Not keeping what a failed instance added: another type may have found it before it failed.
  let undo : PubM Unit := modify fun a => { saved with checks := a.checks, clash := a.clash }
  let fvars ← args.mapM fun _ => return Expr.fvar (← mkFreshFVarId)
  modify fun a => { a with typeParams := fvars.zip names.toArray }
  let mut types := #[]
  for c in i.ctors do
    let some s ← pubCtor i.name c (ctorPath c) trivial (some ruby) fvars (some ("", (names, #[]))) levels | undo; return none
    if flattens names argTypes s then undo; return none
    types := types.push (s.fields.map fun f => (f.ty.rbs, f.leanType))
  undo
  let ident := s!"g{saved.genericCount}_{structIdent ruby}"
  let t := PubType.generic ruby ident (genericRbs path argTypes)
    s!".then \{ |g| ::{rubyPath saved.mod}.instance_exec \{ copy_{ident}(g) } }"
  -- Not after the constructors: a recursive field has to find its own type already there.
  let doc ← docOf i.name
  modify fun a => { a with
    genericCount := a.genericCount + 1, generics := a.generics.push (ty, t)
    variants := a.variants.push { decl := i.name, ruby, ctors := #[], ident, generic := some names, doc } }
  let mut ctors := #[]
  for c in i.ctors, fields in types do
    let id := s!"{ident}_{c.getString!.capitalize}"
    let some s ← pubCtor i.name c (ctorPath c) trivial (some ruby) args (some (id, (names, fields))) levels | undo; return none
    ctors := ctors.push (s.ruby, id)
  modify fun a => { a with variants := a.variants.map fun v => if v.ident == ident then { v with ctors } else v }
  return some t

partial def pubMap (ty α β : Expr) (ofArray : Expr → MetaM Expr) (toArray size : Name) (update : Option (MetaM Expr)) (fresh : Option (MetaM Expr) := none) : PubM (Option PubType) := do
  let some key ← pubType α | return none
  let some val ← pubType β | return none
  let params := (← get).typeParams
  -- Not compiling conversions over a class's type parameters: they are open terms, and the declaration needs only the RBS.
  if ty.hasAnyFVar (fun f => params.any (·.1 == .fvar f)) then return some (.map key val .anonymous .anonymous)
  -- Not real terms: they only tell the conversions of one map type apart in `checks`.
  let keys := #[mkApp (mkConst `ofPairs) ty, mkApp (mkConst `toPairs) ty]
  let checks := (← get).checks
  let found := keys.filterMap fun k => (checks.find? (·.1 == k)).map (·.2)
  let known (kind : Name) := (checks.find? (·.1 == mkApp (mkConst kind) ty)).map (·.2)
  if let #[a, b] := found then return some (.map key val a b (known `update) (known `fresh))
  let values ← try
      (do
        let pairs ← Meta.mkAppM ``Array #[← Meta.mkAppM ``Prod #[α, β]]
        let ofPairs ← Meta.withLocalDeclD `xs pairs fun xs => do
          let m ← ofArray xs
          -- Not any instances: the map must be the type in the signature, hashed and compared its way.
          unless ← Meta.isDefEq (← Meta.inferType m) ty do throwError "instances differ"
          Meta.mkLambdaFVars #[xs] (← distinct ty xs m size)
        let toPairs ← Meta.withLocalDeclD `m ty fun m => do Meta.mkLambdaFVars #[m] (← Meta.mkAppM toArray #[m])
        return some (← instantiateMVars ofPairs, ← instantiateMVars toPairs) : MetaM _).run'
    catch _ => pure none
  let some (ofPairs, toPairs) := values | return none
  let some a ← addCheck keys[0]! ofPairs | return none
  let some b ← addCheck keys[1]! toPairs | return none
  return some (.map key val a b (← addExtra `update ty update) (← addExtra `fresh ty fresh))

-- Not a Hash of `true`s: Ruby's own `Set` says what the value is, and checks each element once.
partial def pubSet (ty α : Expr) (ofArray : Expr → MetaM Expr) (toArray size : Name) (update : Option (MetaM Expr)) (fresh : Option (MetaM Expr) := none) : PubM (Option PubType) := do
  let some elem ← pubType α | return none
  let params := (← get).typeParams
  if ty.hasAnyFVar (fun f => params.any (·.1 == .fvar f)) then return some (.set elem .anonymous .anonymous)
  -- Not real terms: they only tell the two conversions of one set type apart in `checks`.
  let keys := #[mkApp (mkConst `ofElems) ty, mkApp (mkConst `toElems) ty]
  let checks := (← get).checks
  let found := keys.filterMap fun k => (checks.find? (·.1 == k)).map (·.2)
  let known (kind : Name) := (checks.find? (·.1 == mkApp (mkConst kind) ty)).map (·.2)
  if let #[a, b] := found then return some (.set elem a b (known `update) (known `fresh))
  let values ← try
      (do
        let ofElems ← Meta.withLocalDeclD `xs (← Meta.mkAppM ``Array #[α]) fun xs => do
          let s ← ofArray xs
          -- Not any instances: the set must be the type in the signature, hashed and compared its way.
          unless ← Meta.isDefEq (← Meta.inferType s) ty do throwError "instances differ"
          Meta.mkLambdaFVars #[xs] (← distinct ty xs s size)
        let toElems ← Meta.withLocalDeclD `s ty fun s => do Meta.mkLambdaFVars #[s] (← Meta.mkAppM toArray #[s])
        return some (← instantiateMVars ofElems, ← instantiateMVars toElems) : MetaM _).run'
    catch _ => pure none
  let some (ofElems, toElems) := values | return none
  let some a ← addCheck keys[0]! ofElems | return none
  let some b ← addCheck keys[1]! toElems | return none
  return some (.set elem a b (← addExtra `update ty update) (← addExtra `fresh ty fresh))

partial def addExtra (kind : Name) (ty : Expr) (value : Option (MetaM Expr)) : PubM (Option Name) := do
  let some value := value | return none
  let some value ← try some <$> (do instantiateMVars (← value) : MetaM _).run' catch _ => pure none | return none
  addCheck (mkApp (mkConst kind) ty) value

partial def pubCheck (ty α p : Expr) : PubM (Option (Name × String)) := do
  let binder := if let .lam n .. := p then n.eraseMacroScopes else `x
  let (fn?, prop) ← (Meta.withLocalDeclD binder α fun x => do
    let prop := (mkApp p x).headBeta
    return (← try checkFn prop #[x] catch _ => pure none, ← propText prop)).run'
  if let some (_, name) := (← get).checks.find? (·.1 == ty) then return some (name, prop)
  let some value := fn? | return none
  return (← addCheck ty value).map (·, prop)

partial def addCheck (key value : Expr) : PubM (Option Name) := do
  -- Not a name a user can declare: a numeric component cannot be written in source.
  let name := Name.mkNum ((← get).mod ++ `lyditeCheck) (← get).checks.size
  let type ← (Meta.inferType value).run'
  -- Not keeping a condition that did not compile (a noncomputable instance): its name would stay
  -- taken for the next one, and the emitter would find no code for it.
  let saved ← getEnv
  let ok ← try
      addAndCompile (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
      pure (IR.findEnvDecl (← getEnv) name).isSome
    catch _ => pure false
  unless ok do
    setEnv saved
    return none
  modify fun a => { a with checks := a.checks.push (key, name) }
  return some name

-- Not unfolding first: a type matched above keeps its mapping even when it is an abbreviation (`Unit`).
partial def pubAlias (ty : Expr) : PubM (Option PubType) := do
  let unfolded ← unfoldAbbrev ty
  if unfolded == ty then return none else pubType unfolded

-- Not exposing parameterized structures yet: they need their own Ruby mapping.
partial def pubStruct (n : Name) : PubM (Option PubStruct) := do
  if let some s := (← get).structs.find? (·.decl == n) then return some s
  let env ← getEnv
  let some (.inductInfo i) := env.find? n | return none
  let [c] := i.ctors | return none
  unless i.numParams == 0 && i.numIndices == 0 && !i.isRec && isStructure env n do return none
  let some path ← constPath n | return none
  let trivial := (← Compiler.LCNF.hasTrivialImpureStructure? n).isSome
  pubCtor n c path trivial none

-- Not one Data with optional fields: each constructor has its own fields, so each is its own class
-- under a module named after the type. Not a plain Data for one constructor either: an inductive that
-- is not a structure (`Rose.node (kids : List Rose)`) keeps the module, as its other uses do.
partial def pubVariant (n : Name) : PubM (Option String) := do
  if let some v := (← get).variants.find? (·.decl == n) then return some v.ruby
  let env ← getEnv
  let some (.inductInfo i) := env.find? n | return none
  unless i.numParams == 0 && i.numIndices == 0 && !i.ctors.isEmpty && i.type != .sort .zero do
    return none
  unless i.ctors.length > 1 || !isStructure env n do return none
  let trivial ← if i.ctors.length == 1 then pure (← Compiler.LCNF.hasTrivialImpureStructure? n).isSome else pure false
  let some path ← constPath n | return none
  let ruby := "::".intercalate path
  if let some other := (← get).variants.find? (·.ruby == ruby) then
    nameClash m!"`{n}` and `{other.decl}` both become the Ruby module `{ruby}`"
  if let some other := (← get).structs.find? (·.ruby == ruby) then
    nameClash m!"`{n}` and `{other.decl}` both become the Ruby constant `{ruby}`"
  checkHelperName n ruby
  -- Not after the constructors: a recursive field has to find its own type already there.
  let doc ← docOf n
  modify fun a => { a with variants := a.variants.push { decl := n, ruby, ctors := #[], ident := structIdent ruby, doc } }
  let mut ctors := #[]
  for c in i.ctors do
    let .str _ short := c | return none
    let some s ← pubCtor n c (path ++ [short.capitalize]) trivial (some ruby) | return none
    ctors := ctors.push (s.ruby, s.ident)
  modify fun a =>
    { a with variants := a.variants.map fun v => if v.decl == n then { v with ctors } else v }
  return some ruby

partial def pubCtor (n c : Name) (path : List String) (trivial : Bool) (variant : Option String)
    (args : Array Expr := #[]) (generic : Option (String × List String × Array (String × Expr)) := none) (levels : List Level := []) :
    PubM (Option PubStruct) := do
  let ruby := "::".intercalate path
  let decl := if variant.isSome then c else n
  let some (.ctorInfo ci) := (← getEnv).find? c | return none
  let layout ← Compiler.LCNF.getCtorLayout c
  let mut fields := #[]
  let mut leanNames : Array (String × Name) := #[]
  let mut ty := if levels.isEmpty then ci.type else ci.instantiateTypeLevelParams levels
  for a in args do
    let .forallE _ _ body _ := ty | return none
    ty := body.instantiate1 a
  -- Not conditions on a parameterized structure: `new` cannot tell which instance it builds.
  let proofs? ← if args.isEmpty then (try some <$> (fieldConditions ty).run' catch _ => pure none)
    else pure (some (layout.fieldInfo.map fun _ => none))
  let some proofs := proofs? | return none
  let mut conditions := #[]
  for f in layout.fieldInfo, proof in proofs do
    let .forallE b t body _ := ty | return none
    ty := body
    if let some cond := proof then
      let some (value, prop, arity) := cond | return none
      let some check ← addCheck value value | return none
      conditions := conditions.push (check, prop, arity)
      continue
    unless !t.hasLooseBVars do return none
    -- Not skipping a constructor with unnamed fields (`| node : Tree → Tree`): they are common in
    -- inductives, and a structure's fields are always named.
    let b := if b.hasMacroScopes && variant.isSome then Name.mkSimple s!"arg{fields.size}" else b
    unless !b.hasMacroScopes do return none
    let some fty ← pubType t | return none
    let name := snakeCase b.toString
    let env ← getEnv
    let inherited ← match isSubobjectField? env n b, fty with
      | some _, .struct pr => do
        let some ps := (← get).structs.find? (·.ruby == pr) | pure #[]
        if generic.isSome || ps.generic.isSome then pure #[] else
        -- Not the parent's defaults alone: `extends` may give an inherited field another one.
        ps.fields.flatMap (·.flat) |>.mapM fun (g : PubField) => do
          match getEffectiveDefaultFnForField? env n g.lean with
          | some d => return { g with default := ← (fieldDefault (← get).structs g.ty d).run' }
          | none => return g
      | _, _ => pure #[]
    -- Not the subobject's own name: Ruby sees only the fields it lends.
    for (rn, ln) in if inherited.isEmpty then #[(name, b)] else inherited.map fun g => (g.name, g.lean) do
      unless isIdent rn do nameClash m!"`{decl}`: field `{ln}` cannot be a Ruby name (`{rn}`); rename it"
      if let some (_, other) := leanNames.find? (·.1 == rn) then
        nameClash m!"`{decl}`: fields `{other}` and `{ln}` both become the Ruby field `{rn}`"
      if dataMethods.contains rn then
        nameClash m!"`{decl}`: field `{ln}` would replace Data's `{rn}` method in Ruby; rename it"
      leanNames := leanNames.push (rn, ln)
    let slot ← if trivial then pure (.obj 0) else
      match slotOf layout.ctorInfo f with
      | some s => pure s
      | none => return none
    -- Not a default that reads other fields or type parameters: only a closed literal has a Ruby spelling.
    let default ← match if variant.isNone then getEffectiveDefaultFnForField? env n b else none with
      | some d => (fieldDefault (← get).structs fty d).run'
      | none => pure none
    fields := fields.push { name, ty := fty, slot, default, inherited, lean := b, leanType := ← leanTypeOf t, doc := ← docOf (n ++ b) }
  unless path.all isConstName do nameClash m!"`{decl}` cannot be a Ruby constant name (`{ruby}`); rename it"
  let sameClass := (← get).structs.any fun o => o.ruby == ruby && o.decl == decl && generic.isSome
  if let some other := (← get).structs.find? fun o => o.ruby == ruby && !sameClass then
    nameClash m!"`{decl}` and `{other.decl}` both become the Ruby constant `{ruby}`"
  if let some other := (← get).variants.find? (·.ruby == ruby) then
    nameClash m!"`{decl}` and `{other.decl}` both become the Ruby constant `{ruby}`"
  unless sameClass do checkHelperName decl ruby
  -- Not `toPos.n` in a message: Ruby callers know the inherited field as `n`.
  let subs := fields.filter (fun (f : PubField) => !f.inherited.isEmpty) |>.map fun f => s!"{f.lean}."
  conditions := conditions.map fun (c, prop, k) => (c, subs.foldl (fun p x => p.replace x "") prop, k)
  let s : PubStruct :=
    { decl, doc := ← docOf decl, ruby, fields, trivial, tag := ci.cidx, variant, conditions,
      ident := (generic.map (·.1)).getD (structIdent ruby), generic := generic.map (·.2),
      emitClass := !sameClass }
  modify fun a => { a with structs := a.structs.push s }
  return some s
end

-- Not changing the state or the environment: probing a part must not add classes or checks to the generated Ruby.
-- Not failing on a part that throws (a bad field name): it is reported when used, and only a warning is being built.
def probeType (ty : Expr) : PubM (Except Exception (Option PubType)) := do
  let saved ← get
  let env ← getEnv
  let r ← try pure (.ok (← pubType ty)) catch e => pure (.error e)
  set saved
  setEnv env
  return r

def probePublic (ty : Expr) : PubM Bool := do
  return match ← probeType ty with | .ok t => t.isSome | .error _ => true

def monads : List Name := [``StateT, ``StateM, ``ReaderT, ``ReaderM, ``ExceptT, ``OptionT, ``EStateM, ``StateRefT']

-- Not a bare "not public": a reader, human or agent, needs the reason and what to write instead.
partial def whyNot (ty : Expr) (seen : List Name := []) : PubM (Option String) := do
  if ty.isForall then return some "a function cannot cross to Ruby; take and return plain values"
  match ty.getAppFn, ty.getAppArgs with
  | .const ``Option _, #[t] =>
    -- Not matching `t` by name alone: an abbreviation (`abbrev MaybeNat := Option Nat`) hides the same clash.
    match ((← probeType t).map (·.map PubType.reprBase) : Except Exception (Option PubType)) with
    | .ok (some (.option _)) => return some "`none` and `some none` would both be Ruby `nil`; use an inductive with named constructors"
    | .ok (some .unit) => return some "`none` and `some ()` would both be Ruby `nil`; return `Bool`"
    | _ => pure ()
  | .const n _, _ =>
    if n == ``Except || n == ``EIO || n == ``BaseIO || n == ``IO then
      return some s!"`{n}` is public only as a function's whole result, where an error raises in Ruby"
    if monads.contains n then
      return some "a monadic action; expose a function that runs it (e.g. `(act x).run s`) and returns plain values"
    let env ← getEnv
    if let some (.inductInfo i) := env.find? n then
      if i.numParams > 0 && (← constPath n).isSome then
        let args := ty.getAppArgs
        for a in args.extract 0 i.numParams do
          unless ← (do return (← Meta.whnf (← Meta.inferType a)).isSort : MetaM Bool).run' do
            return some s!"`{n}` is {if isStructure env n then "a structure" else "an inductive"} with a value parameter, which has no Ruby class; define it for the concrete value"
          if ← probePublic a then continue
          return ← whyNot a seen
        if i.numIndices > 0 then return some s!"`{n}` is an inductive family (its type depends on an index), which has no Ruby class"
        if seen.contains n then return none
        if isStructure env n && i.isRec then return some s!"`{n}` is a recursive structure; write it as an `inductive` instead"
        for c in i.ctors do
          let ct ← (do Meta.instantiateForall (← Meta.inferType (.const c ty.getAppFn.constLevels!)) args : MetaM Expr).run'
          let fields ← (Meta.forallTelescopeReducing ct fun xs _ =>
            xs.mapM fun (x : Expr) => return ((← x.fvarId!.getUserName), ← Meta.inferType x, ← Meta.isProp (← Meta.inferType x))).run'
          for (f, t, proof) in fields do
            if proof then return some s!"`{c}` has a proof field, which a type with parameters cannot check; define `{n}` for the concrete type"
            if t.hasFVar || (← probePublic t) then continue
            let some reason ← whyNot t (n :: seen) | continue
            let f := if f.hasMacroScopes then "a field" else s!"field `{f}`"
            return some s!"in `{c}`, {f} has type `{← (Meta.ppExpr t).run'}`: {reason}"
        let flat ← (i.ctors.anyM fun c => do
          Meta.forallTelescopeReducing (← Meta.inferType (.const c ty.getAppFn.constLevels!)) fun xs _ => do
            let tuples ← (xs.zip args).filterMapM fun (x, a) => return if (← Meta.whnfR a).isAppOf ``Prod then some x else none
            (xs.extract args.size xs.size).anyM fun x =>
              return ((← Meta.inferType x).find? fun e => e.isAppOfArity ``Prod 2 && tuples.contains e.appArg!).isSome : MetaM Bool).run'
        if flat then
          return some s!"Ruby would see the tuple given to `{n}` as part of a longer one; use a structure instead of the tuple"
    if ty.getAppArgs.isEmpty && (env.find? n matches some (.inductInfo _)) && (← constPath n).isNone then
      if let some m := libraryModule env (← get).library n then
        return some s!"`{n}` is a type of Lean's library (`{m}`), which has no Ruby class; convert it to plain values, e.g. a `String`"
      return some s!"`{n}` is private or compiler-internal, so it has no Ruby name; make it a plain declaration"
    if ty.getAppArgs.isEmpty && isStructure env n && !seen.contains n then
      if let some (.inductInfo i) := env.find? n then
        if i.isRec then return some s!"`{n}` is a recursive structure; write it as an `inductive` instead"
      let some (.ctorInfo c) := env.find? (getStructureCtor env n).name | return none
      let fields ← (Meta.forallTelescopeReducing c.type fun xs _ =>
        xs.mapM fun (x : Expr) => return ((← x.fvarId!.getUserName), ← Meta.inferType x)).run'
      for (f, t) in fields do
        if t.hasFVar || (← Meta.isProp t |>.run') || (← probePublic t) then continue
        let reason := (← whyNot t (n :: seen)).map (": " ++ ·) |>.getD ""
        return some s!"in `{n}`, field `{f}` has type `{← (Meta.ppExpr t).run'}`{reason}"
  | _, _ => pure ()
  for a in ty.getAppArgs do
    if a.hasLooseBVars || (← probePublic a) then continue
    if let some r ← whyNot a seen then return some r
  return none

def notPublic (what : String) (ty : Expr) : PubM String := do
  let reason := (← try whyNot ty catch _ => pure none).map (": " ++ ·) |>.getD ""
  return s!"{what} `{← (Meta.ppExpr ty).run'}` is not a public type yet{reason}"

-- Not every default: Ruby allows omitting only trailing arguments here, so an earlier default stays required.
def trailingDefaults (ps : Array PubParam) : Array PubParam :=
  let keep := (ps.reverse.takeWhile (·.default.isSome)).size
  ps.mapIdx fun i p => if i + keep < ps.size then { p with default := none } else p

-- Not keeping a default that mentions an earlier parameter (`(b : Nat := a)`): it has no literal
-- value, and left in place it would make the whole type look dependent.
def dropDependentDefaults (ty : Expr) : Expr :=
  ty.replace fun e =>
    if e.isAppOfArity ``optParam 2 && e.appArg!.hasLooseBVars then some e.appFn!.appArg! else none

partial def signature (ty : Expr) (params : Array PubParam := #[]) :
    PubM (Except String (Array PubParam × PubType × Option PubType × Effect)) := do
  match ty with
  | .forallE n t b bi =>
    let n' := n.eraseMacroScopes
    if bi.isInstImplicit then
      return .error s!"parameter `{n'}` is a type class instance `[{← (Meta.ppExpr t).run'}]`; expose a wrapper for a concrete type"
    unless bi.isExplicit do return .error s!"parameter `{n'}` is implicit; expose a wrapper for a concrete type"
    if b.hasLooseBVars then return .error s!"its type depends on parameter `{n'}`"
    let some pt ← pubType t | return .error (← notPublic s!"parameter `{n'}` of type" t)
    let default ← match t with
      | .app (.app (.const ``optParam _) _) v => (rubyLiteral (← get).structs pt v).run'
      | _ => pure none
    signature b (params.push { name := paramName n params.size (params.map (·.name)), ty := pt, leanType := ← leanTypeOf t, default })
  | .app (.app (.const ``Except _) e) t =>
    let some error ← pubType e | return .error (← notPublic "error type" e)
    let some result ← pubType t | return .error (← notPublic "result type" t)
    return .ok (trailingDefaults params, result, some error, .pure)
  | .app (.const ``BaseIO _) t =>
    let some result ← pubType t | return .error (← notPublic "result type" t)
    return .ok (trailingDefaults params, result, none, .base)
  | .app (.app (.const ``EIO _) e) t =>
    let some result ← pubType t | return .error (← notPublic "result type" t)
    -- Not a public `IO.Error`: Ruby has `IOError` for it, raised with Lean's message.
    if e.isConstOf ``IO.Error then return .ok (trailingDefaults params, result, none, .io)
    let some error ← pubType e | return .error (← notPublic "error type" e)
    return .ok (trailingDefaults params, result, some error, .eio)
  | t =>
    -- Not `pubType` alone: an abbreviation may stand for `Except ε α` or for more parameters.
    let unfolded ← unfoldAbbrev t
    if unfolded != t && (unfolded.isForall || unfolded.isAppOfArity ``Except 2 || unfolded.isAppOfArity ``EIO 2 ||
        unfolded.isAppOfArity ``BaseIO 1) then
      return ← signature unfolded params
    let some result ← pubType t | return .error (← notPublic "result type" t)
    return .ok (trailingDefaults params, result, none, .pure)

-- Not every definition of the module: Lean adds projections, recursors and instance helpers of its
-- own, which have no source position or share their parent's. Not types or proofs: they are erased.
def moduleRoots (mod : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | return #[]
  let mut found : Array (Position × Name) := #[]
  for n in env.header.moduleData[idx]!.constNames do
    let some info := env.find? n | continue
    unless info matches .defnInfo _ | .opaqueInfo _ do continue
    if n.isInternalDetail || isPrivateName n || Meta.isInstanceCore env n || env.isProjectionFn n then continue
    -- Not `syntax`/`notation` parsers or `initialize` refs: only Lean code uses them, so they are not left-out functions.
    if info.type.isConstOf ``ParserDescr || info.type.isConstOf ``TrailingParserDescr then continue
    if (getInitFnNameFor? env n).isSome && (info.type.isAppOf ``IO.Ref || info.type.isAppOf ``ST.Ref) then continue
    if ← Meta.forallTelescopeReducing info.type fun _ b => return b.isSort || (← Meta.isProp b) then continue
    let some range ← findDeclarationRanges? n | continue
    let pos := range.selectionRange.pos
    -- Not a prefix from another module: its position in another file says nothing about this one.
    if env.getModuleIdxFor? n.getPrefix == some idx && (← findDeclarationRanges? n.getPrefix).any (·.selectionRange.pos == pos) then continue
    -- Not `where` and `let rec` functions: they are steps of the definition they are written in, which Ruby calls instead.
    if env.getModuleIdxFor? n.getPrefix == some idx && (env.find? n.getPrefix matches some (.defnInfo _) | some (.opaqueInfo _)) &&
      (← findDeclarationRanges? n.getPrefix).any (fun r => r.range.pos.lt pos && pos.lt r.range.endPos) then continue
    found := found.push (pos, n)
  return (found.qsort fun a b => a.1.lt b.1).map (·.2)

-- Not every theorem of the module: Lean adds its own, without a source position. Not by name: a user may
-- call a theorem `eq_1`, and in a file with `module` each one without `public` is private.
def moduleTheorems (mod : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | return #[]
  let mut found : Array (Position × Name) := #[]
  for n in env.header.moduleData[idx]!.constNames do
    let some info := env.find? n | continue
    -- Not `theorem` alone: an `axiom` or a `def` can state a proposition too. Not constructors and recursors.
    unless info matches .thmInfo _ | .axiomInfo _ | .defnInfo _ | .opaqueInfo _ do continue
    if env.isProjectionFn n || isAuxRecursor env n then continue
    let some range ← findDeclarationRanges? n | continue
    if info matches .axiomInfo _ && (← builtAxiom n) then continue
    unless ← Meta.isProp info.type do continue
    found := found.push (range.selectionRange.pos, n)
  return (found.qsort fun a b => a.1.lt b.1).map (·.2)

-- Not the proofs themselves: Ruby has none to give. Each proof parameter leaves the type, with its
-- position and condition, unless a later type mentions it.
-- Not `Fin e` or `Vector α e` itself: at runtime they are a Nat and an Array, which Ruby passes,
-- and `i < e` or `v.size = e` becomes a check.
def runtimeType (t : Expr) : Option Expr :=
  if t.isAppOfArity ``Fin 1 then some (mkConst ``Nat [])
  else if t.isAppOfArity ``Vector 2 then some (mkApp (mkConst ``Array [t.getAppFn.constLevels!.head!]) t.appFn!.appArg!)
  else none

-- Not deeper than one `Option`: `none` skips the check, and one layer covers an optional input.
def runtimeTypeM (t : Expr) : MetaM (Option Expr) := do
  let u ← Meta.whnfR t
  if let some rt := runtimeType u then return some rt
  unless u.isAppOfArity ``Option 1 do return none
  return (runtimeType (← Meta.whnfR u.appArg!)).map (mkApp (mkConst ``Option u.getAppFn.constLevels!) ·)

partial def boundProp (t y : Expr) : MetaM Expr := do
  let u ← Meta.whnfR t
  if u.isAppOfArity ``Option 1 then
    let inner ← Meta.whnfR u.appArg!
    let some rt := runtimeType inner | throwError "not a bound"
    return ← Meta.withLocalDeclD `x rt fun x => do
      Meta.withLocalDeclD `h (← Meta.mkAppM ``Membership.mem #[y, x]) fun h => do
        Meta.mkForallFVars #[x, h] (← boundProp inner x)
  if u.isAppOfArity ``Fin 1 then Meta.mkAppM ``LT.lt #[y, u.appArg!]
  else Meta.mkEq (← Meta.mkAppM ``Array.size #[y]) u.appArg!

-- Not `Expr.replace` with `runtimeType`: it stops at the Vector, leaving `Vector (Fin n) n` as `Array (Fin n)`,
-- and it would not see through `abbrev Row (n : Nat) := Vector Nat n` inside an `Option`.
partial def eraseBounds (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    unless e.hasFVar do return .done e
    let u ← Meta.whnfR e
    if u.isAppOfArity ``Vector 2 then
      return .done (mkApp (mkConst ``Array [u.getAppFn.constLevels!.head!]) (← eraseBounds u.appFn!.appArg!))
    if u.isAppOfArity ``Fin 1 then return .done (mkConst ``Nat)
    if u == e || u.isForall then return .continue
    -- Not every unfolding: `IO α` would turn into a form the signature no longer recognizes.
    let erased ← eraseBounds u
    return if erased != u then .done erased else .continue)

def setBinders (e : Expr) (ks : Array (Nat × Expr)) (k : Nat := 0) : Expr :=
  match e with
  | .forallE n t b bi => .forallE n ((ks.find? (·.1 == k)).map (·.2) |>.getD t) (setBinders b ks (k + 1)) bi
  | e => e

def stripProofs (ty : Expr) :
    MetaM (Option (Expr × Array (Nat × Option (Expr × String × Nat)) × Array (Option (Expr × String × Nat)))) :=
  Meta.forallTelescope ty fun xs body => do
    let mut data := #[]
    let mut proofs := #[]
    let mut bounds := #[]
    let mut swaps := #[]
    for x in xs, i in [0:xs.size] do
      let t := (← Meta.inferType x).cleanupAnnotations
      if ← Meta.isProp t then
        let fn ← try checkFn t data catch _ => pure none
        let text ← propText t
        proofs := proofs.push (i, fn.map (·, text, data.size))
      else
        -- Not a bound that later types mention: they would need the `Fin` or `Vector` itself.
        -- Not the written type alone: `abbrev Row (n : Nat) := Vector Nat n` names the same thing.
        if let some rt ← runtimeTypeM t then
          if (← Meta.whnfR t).appArg!.hasFVar then
            let later ← (xs.extract (i + 1) xs.size).anyM fun y => return (← Meta.inferType y).containsFVar x.fvarId!
            unless later || body.containsFVar x.fvarId! do
              let cond ← Meta.withLocalDeclD (← x.fvarId!.getUserName) rt fun y => do
                let prop ← boundProp t y
                let fn ← try checkFn prop (data.push y) catch _ => pure none
                return fn.map (·, s!"{← propText prop}", data.size + 1)
              bounds := bounds.push cond
              -- Not the bare runtime type: a `none` default of the parameter would be lost.
              let raw ← Meta.inferType x
              let none? ← if raw.isAppOfArity ``optParam 2 && rt.isAppOfArity ``Option 1 then
                  pure ((← Meta.whnf raw.appArg!).isAppOf ``Option.none) else pure false
              let rt := if none? then mkApp2 (mkConst ``optParam [1]) rt
                  (mkApp (mkConst ``Option.none rt.getAppFn.constLevels!) rt.appArg!) else rt
              swaps := swaps.push (data.size, rt)
        data := data.push x
    -- Not checked: a result's size or bound is Lean's own promise, so Ruby gets the plain value.
    -- Not behind an abbreviation that unfolds to a function: its argument would lose the check.
    let body' ← if (← Meta.whnfR body).isForall then pure body else eraseBounds body
    if proofs.isEmpty && bounds.isEmpty && body' == body then return none
    let stripped := setBinders (← Meta.mkForallFVars data body') swaps
    return if stripped.hasFVar then none else some (stripped, proofs, bounds)

mutual

partial def Api.typeChecks (a : Api) : PubType → StateM (Array String × Array Name) Unit
  | .subtype b check _ => do modify (fun (seen, cs) => (seen, cs.push check)); a.typeChecks b
  | .map k v ofPairs _ update fresh => do
    modify fun (seen, cs) => (seen, cs.push ofPairs ++ update.toArray ++ fresh.toArray)
    a.typeChecks k
    a.typeChecks v
  | .set e ofElems _ update fresh => do
    modify fun (seen, cs) => (seen, cs.push ofElems ++ update.toArray ++ fresh.toArray)
    a.typeChecks e
  | .option e | .list e | .array e | .vector e _ => a.typeChecks e
  | .prod x y => do a.typeChecks x; a.typeChecks y
  | .struct ruby => a.dataChecks (structIdent ruby)
  | .generic _ ident .. => a.dataChecks ident
  | .nat | .int | .bool | .string | .char | .unit | .float | .float32 | .rat | .date | .time | .slice | .bytes
  | .uint .. | .sint .. | .fin _ | .bitvec _ | .enum .. | .param _ => pure ()

partial def Api.dataChecks (a : Api) (ident : String) : StateM (Array String × Array Name) Unit := do
  if (← get).1.contains ident then return
  modify fun (seen, cs) => (seen.push ident, cs)
  if let some s := a.structs.find? (·.ident == ident) then
    modify fun (seen, cs) => (seen, cs ++ s.conditions.map (·.1))
    s.fields.forM (a.typeChecks ·.ty)
  if let some v := a.variants.find? (·.ident == ident) then v.ctors.forM (a.dataChecks ·.2)

end

-- Not the result's checks: Ruby runs none of them.
def Api.checksOf (a : Api) (f : PubFn) : Array Name :=
  f.proofs.map (·.2.1) ++ f.bounds.map (·.1) ++ ((f.params.forM (a.typeChecks ·.ty)).run (#[], #[])).2.2

-- Not the function alone: a condition checked for it may rest on a `Decidable` instance with a `sorry`.
def Api.fnAxioms (a : Api) (f : PubFn) : CoreM (Array Name) := do
  let roots := #[f.decl] ++ a.checksOf f
  let hidden := ((roots.forM (hiddenCode (← getEnv) a.library)).run ({}, #[])).2.2
  axiomsOf (roots ++ hidden)

def Api.findUnproved (a : Api) : CoreM (Array Unproved) := do
  let found ← a.fns.mapM fun f => return (f.decl, ← a.fnAxioms f)
  -- Not once per function: checking an axiom runs what it states.
  let checks ← (found.foldl (fun s (_, axs) => axs.foldl NameSet.insert s) ({} : NameSet)).toArray.mapM fun ax => return (ax, ← checkAxiom ax)
  let having (c : AxiomCheck) := (checks.filter (·.2 == c)).map (·.1)
  return found.filterMap fun (decl, axs) =>
    let axioms := axs.filter (!(having .trusted).contains ·)
    if axioms.isEmpty then none else some { decl, axioms, timedOut := axs.filter (having .timedOut).contains }

def unprovedTheorems (mod : Name) : MetaM (Array Unproved) := do
  (← moduleTheorems mod).filterMapM fun t => do
    let axioms ← (← collectAxioms t).filterM fun ax => return !(← builtAxiom ax)
    return if axioms.isEmpty then none else some { decl := t, axioms }

def Api.spellTypes (a : Api) : MetaM (Std.HashMap Expr String) := do
  let inFns := a.fns.flatMap (·.params.map fun p => (#[], p.leanType))
  let inStructs := a.structs.filter (·.emitClass) |>.flatMap fun s => match s.generic with
    | some (params, types) => types.map fun (_, t) => (params.toArray, t)
    | none => s.flat.map fun f => (#[], f.leanType)
  (inFns ++ inStructs).foldlM (init := {}) fun texts (params, t) => do
    if texts.contains t then return texts
    return texts.insert t (← leanText params t)

-- Not throwing for a skipped root: `none` adds it, `some why` leaves it out.
def addFn (mod r : Name) (info : ConstantInfo) (lenient : Bool) : PubM (Option (SkipKind × String)) := do
  let reject (why : MessageData) : PubM (Option (SkipKind × String)) := do
    unless lenient do throwError "`{r}` {why}; rename it"
    return some (.badName, ← why.toString)
  let (ty, proofs, bounds) := (← (stripProofs info.type).run').getD (info.type, #[], #[])
  let mut checks := #[]
  for (i, cond) in proofs do
    let some (value, prop, arity) := cond | return some (.uncheckedCondition, s!"a proof parameter cannot be checked (no Decidable instance, or it mentions another proof)")
    let some check ← addCheck value value | return some (.uncheckedCondition, s!"the condition `{prop}` did not compile")
    checks := checks.push (i, check, prop, arity)
  let mut limits := #[]
  for cond in bounds do
    let some (value, prop, arity) := cond | return some (.uncheckedCondition, s!"a `Fin` or `Vector` bound over the parameters cannot be checked (it mentions a proof)")
    let some check ← addCheck value value | return some (.uncheckedCondition, s!"the condition `{prop}` did not compile")
    limits := limits.push (check, prop, arity)
  let before ← get
  let (params, result, error, effect) ← match ← signature (dropDependentDefaults ty) with
    | .ok sig => pure sig
    | .error why => return some (.unsupportedType, why)
  for s in (← get).structs.extract before.structs.size do
    if s.variant.isNone then checkReserved s.decl s.ruby
  for v in (← get).variants.extract before.variants.size do checkReserved v.decl v.ruby
  if let some m := (← get).clash then throwError m
  let rel := if mod.isPrefixOf r then r.replacePrefix mod .anonymous else r
  let name := "_".intercalate (rel.components.map (snakeCase ·.toString))
  unless isMethodName name && !isNumbered name do return ← reject m!"cannot be a Ruby method name (`{name}`)"
  if moduleMethods.contains name then return ← reject m!"would replace the module's `{name}` method in Ruby"
  if let some other := (← get).fns.find? (·.name == name) then
    unless lenient do throwError "`{r}` and `{other.decl}` both become the Ruby method `{name}`"
    return some (.badName, s!"`{other.decl}` already is the Ruby method `{name}`")
  let doc ← docOf r
  modify fun a => { a with fns := a.fns.push { decl := r, doc, name, params, result, error, effect, proofs := checks, bounds := limits } }
  return none

-- Not the Api alone: the compiled conditions live in the environment it was built in.
-- Not always failing on a root Ruby cannot take: in a whole module nobody asked for that function.
-- `accept` sees the root with the checks it added, so code the emitter rejects skips only that root.
def publicApi (mod : Name) (roots : Array Name) (library : NameSet) (lenient := false) (spell := false)
    (accept : Environment → Array Name → Except String Unit := fun _ _ => .ok ()) :
    CoreM (Api × Environment) := do
  let run : PubM Unit := do
    for r in roots do
      let some info := (← getEnv).find? r | continue
      let saved ← get
      let env ← getEnv
      let why? ← if lenient then
          -- Not another kind: what throws while building the signature is a Ruby name clash.
          try withCurrHeartbeats (addFn mod r info lenient) catch e => pure (some (.badName, ← e.toMessageData.toString))
        else withCurrHeartbeats (addFn mod r info lenient)
      let why? ← match why? with
        | some why => pure (some why)
        | none =>
          let added := ((← get).checks.extract saved.checks.size).map (·.2)
          match accept (← getEnv) (#[r] ++ added) with
          | .ok () => pure none
          | .error why =>
            let kind := if (IR.findEnvDecl (← getEnv) r).isNone then .noCode else .unsupportedCode
            pure (some (kind, why))
      if let some (kind, why) := why? then
        -- Not keeping the environment: a check compiled for a skipped root would take its name from the next one.
        setEnv env
        set { saved with skipped := saved.skipped.push { decl := r, kind, why } }
    let api ← get
    set { api with unproved := ← api.findUnproved, leanTexts := ← if spell then api.spellTypes.run' else pure {} }
  return ((← run.run { mod, library }).2, ← getEnv)

-- Not only the listed roots: a raised `IO.Error` is turned into its message by Lean's own function.
def Api.roots (a : Api) : Array Name :=
  a.checks.map (·.2) ++ if a.fns.any (·.effect == .io) then #[``IO.Error.toString] else #[]

-- Not accepting other encodings with non-ASCII text: converting them is the caller's call, not a guess.
def utf8 (v : String) : String :=
  s!"({v}.encoding == ::Encoding::UTF_8 || {v}.ascii_only?) && {v}.valid_encoding?"

def symbolList (syms : List String) : String := ", ".intercalate (syms.map (":" ++ ·))

inductive Source where
  | table | contents | converted

def contentsOf (v : String) (source : Source) : String :=
  if source matches .table then s!"Lydite.contents({v})" else v

def mapPairs (k e v : String) (source : Source) : String :=
  s!"Lydite.pairs({contentsOf v source}) \{ |k, e| {newCtor "0" [k, if source matches .converted then "e" else e]} }"

-- Not handing the caller's Array to Lean, nor Lean's to the caller: either side may change it in place.
-- Not always copying the text of a Data (`held`): `new` left it frozen and plain, unless the Ruby variable `held` is false.
def PubType.toLean (t : PubType) (v : String) (tail : Option Nat := none) (source : Source := .table)
    (held := false) : String :=
  match t, v with
  | .nat, v | .int, v | .uint .., v | .fin _, v | .bitvec _, v | .float, v => v
  -- Not rejecting a Float that single precision cannot hold: C rounds it the same way when it converts.
  | .float32, v => s!"[{v}.abs < 3.4028235677973366e38 ? {v}.clamp(-3.4028234663852886e38, 3.4028234663852886e38) : {v}].pack(\"f\").unpack1(\"f\")"
  -- Not passing an ASCII-only String in another encoding through: results would inherit that encoding.
  -- Not the caller's String: generated code freezes a value it shares and appends to one it owns.
  | .string, v => if held then s!"Lydite.held_text({v}, held)" else s!"Lydite.text({v})"
  -- Not `v.b`: a String may define its own.
  | .bytes, v => s!"\"#\{{v}}\".force_encoding(::Encoding::BINARY)"
  | .rat, v => newCtor "0" [s!"{v}.numerator", s!"{v}.denominator"]
  | .date, v => s!"Lydite.lean_date({v})"
  | .time, v => s!"Lydite.lean_time({v})"
  | .slice, v => s!"Lydite.text({v}).then \{ |s| {newCtor "0" ["s", "0", "s.bytesize"]} }"
  -- Not the Integer itself: generated code holds a signed value as its two's complement bits.
  | .sint _ b, v => s!"({v} & (2**{b} - 1))"
  | .char, v => s!"\"#\{{v}}\".ord"
  | .bool, v => s!"{v} ? 1 : 0"
  | .unit, _ => "0"
  | .struct r, v => s!"encode_{structIdent r}({v})"
  | .generic _ id .., v => s!"encode_{id}({v})"
  | .param _, v => v
  | .subtype b .., v => b.toLean v tail (held := held)
  | .enum _ syms, v => s!"[{symbolList syms}].freeze.index({v})"
  -- Not `v.nil?`: a String may define its own.
  | .option e, v => s!"(nil.equal?({v}) ? 0 : {newCtor "1" [e.toLean v (held := held)]})"
  -- Not `dup`: it keeps an Array subclass, which the generated code does not treat as an Array.
  | .array e, v | .vector e _, v =>
    let (arg, tail) := e.elemParam
    let x := e.toLean "e" tail (held := held)
    if x == "e" then s!"::Array.new({v})" else s!"[*{v}].map \{ |{arg}| {x} }"
  | .map k e f .., v =>
    s!"(Lydite.some({methodName f}({mapPairs (k.toLean "k" (held := held)) (e.toLean "e" (held := held)) v source})) || " ++
    "raise(::ArgumentError, \"Hash has keys that are distinct in Ruby but equal in Lean\"))"
  | .set e f .., v => s!"(Lydite.some({methodName f}({contentsOf v source}.map \{ |e| {e.toLean "e" (held := held)} })) || " ++
    "raise(::ArgumentError, \"Set has elements that are distinct in Ruby but equal in Lean\"))"
  | .list e, v =>
    let (arg, tail) := e.elemParam
    let x := e.toLean "e" tail (held := held)
    s!"Lydite.list_of([*{v}]{if x == "e" then "" else s!".map \{ |{arg}| {x} }"})"
  | .prod a b, v =>
    let k := tail.getD 0
    let rest := if b matches .prod .. then b.toLean v (some (k + 1)) (held := held) else b.toLean s!"t{k + 1}" (held := held)
    let c := newCtor "0" [a.toLean s!"t{k}" (held := held), rest]
    if tail.isSome then c else s!"[*{v}].then \{ |{t.tupleParam}| {c} }"

-- Not `contents` again for an argument that is a `snapshot`: its `each` is Ruby's own and makes no copy.
def PubType.check (mod : Name) (t : PubType) (v : String) (ind : String) (label := v) (depth := 0)
    (orNil := false) (tail : Option Nat := none) (snapshot := false) : String :=
  let fail (cond what : String) :=
    let (cond, what) := if orNil then (s!"nil.equal?({v}) || ({cond})", what ++ " or nil") else (cond, what)
    s!"{ind}raise ::ArgumentError, \"{label} must be {what}, got #\{{v}.inspect}\" unless {cond}\n"
  let x := s!"e{depth}"
  -- Not always the same name: it would hide a parameter or field `i0` that is the Array itself.
  let i := if v == s!"i{depth}" then s!"i{depth}_" else s!"i{depth}"
  -- Not `each_with_index`: YJIT does not inline it, and the check took as long as converting the elements.
  -- Not a plain local for the index: a parameter or a field may have its name.
  let each (elem : String) :=
    s!"{ind}0.then do |{i}|\n{ind}  [*{v}].each do |{x}|\n{elem}{ind}    {i} += 1\n{ind}  end\n{ind}end\n"
  let unlessNil := if orNil then s!" unless nil.equal?({v})" else ""
  match t with
  | .nat => fail s!"{v}.is_a?(::Integer) && {v} >= 0" "a non-negative Integer (Nat)"
  | .int => fail s!"{v}.is_a?(::Integer)" "an Integer (Int)"
  | .string | .slice => fail s!"{v}.is_a?(::String) && {utf8 v}" "a valid UTF-8 String"
  | .char => fail s!"{v}.is_a?(::String) && {utf8 v} && {v}.length == 1" "a one-character UTF-8 String (Char)"
  | .uint l b => fail s!"{v}.is_a?(::Integer) && {v} >= 0 && {v} < 2**{b}" s!"an Integer in 0...2**{b} ({l})"
  | .sint l b => fail s!"{v}.is_a?(::Integer) && {v} >= -2**{b - 1} && {v} < 2**{b - 1}" s!"an Integer in -2**{b - 1}...2**{b - 1} ({l})"
  | .fin n => fail s!"{v}.is_a?(::Integer) && {v} >= 0 && {v} < {n}" s!"an Integer in 0...{n} (Fin {n})"
  -- Not `{v} < 2**{n}`: a wide BitVec would build a huge bound on every call.
  | .bitvec n => fail s!"{v}.is_a?(::Integer) && {v} >= 0 && {v}.bit_length <= {n}" s!"an Integer in 0...2**{n} (BitVec {n})"
  | .bool => fail s!"{v} == true || {v} == false" "true or false (Bool)"
  | .unit => fail s!"nil.equal?({v})" "nil (Unit)"
  -- Not an Integer too: RBS says Float, and `1` for `1.0` is caught here instead of in a type check.
  | .float => fail s!"{v}.is_a?(::Float)" "a Float"
  | .float32 => fail s!"{v}.is_a?(::Float)" "a Float (Float32)"
  -- Not an Integer too: `1` and `1r` are different Hash keys, and a field would keep what it was given.
  | .rat => fail s!"{v}.is_a?(::Rational)" "a Rational (Rat)"
  -- Not a DateTime or `date + 0.5`, though both are Dates: Lean would lose the time of day.
  | .date => fail s!"{v}.is_a?(::Date) && !{v}.is_a?(::DateTime) && {v}.day_fraction == 0" "a Date without a time of day (PlainDate)"
  | .time => fail s!"{v}.is_a?(::Time)" "a Time (Timestamp)"
  -- Not only binary Strings: a ByteArray is the bytes of whatever String is given.
  | .bytes => fail s!"{v}.is_a?(::String)" "a String (ByteArray)"
  | .struct r => fail s!"{v}.is_a?({r})" s!"a {rubyPath mod}::{r}"
  | .generic r id .. =>
    fail s!"{v}.is_a?({r})" s!"a {rubyPath mod}::{r}" ++
      s!"{ind}check_{id}({v}, \"{label}\"){unlessNil}\n"
  | .param _ => ""
  -- Not the converted argument itself: the condition may take ownership of what it is given.
  | .subtype b c prop =>
    b.check mod v ind label depth orNil (snapshot := snapshot) ++
      s!"{ind}raise ::ArgumentError, \"{label} must satisfy {((rubyStr prop).drop 1).dropEnd 1}, got #\{{v}.inspect}\" unless {if orNil then s!"nil.equal?({v}) || " else ""}{methodName c}({b.toLean v}) == 1\n"
  | .enum l syms => fail s!"[{symbolList syms}].freeze.include?({v})" s!"one of {symbolList syms} ({l})"
  | .option e => e.check mod v ind label depth true (snapshot := snapshot)
  | .list e => fail s!"::Array === {v}" "an Array (List)" ++ each (e.check mod x (ind ++ "    ") s!"{label}[#\{{i}}]" (depth + 1))
  | .array e => fail s!"::Array === {v}" "an Array" ++ each (e.check mod x (ind ++ "    ") s!"{label}[#\{{i}}]" (depth + 1))
  | .vector e n =>
    fail s!"::Array === {v} && [*{v}].size == {n}" s!"an Array of size {n} (Vector)" ++
      each (e.check mod x (ind ++ "    ") s!"{label}[#\{{i}}]" (depth + 1))
  | .set e .. =>
    fail s!"::Set === {v}" "a Set" ++
      s!"{ind}{if snapshot then v else s!"Lydite.contents({v})"}.each do |{x}|\n" ++
      e.check mod x (ind ++ "  ") s!"{label} element" (depth + 1) ++ s!"{ind}end{unlessNil}\n"
  | .map k e .. =>
    let key := s!"k{depth}"
    fail s!"::Hash === {v}" "a Hash" ++
      s!"{ind}{if snapshot then s!"{v}.each" else s!"Lydite.pairs(Lydite.contents({v}))"} do |{key}, {x}|\n" ++
      k.check mod key (ind ++ "  ") s!"{label} key" (depth + 1) ++
      e.check mod x (ind ++ "  ") s!"{label}[#\{{key}.inspect}]" (depth + 1) ++ s!"{ind}end{unlessNil}\n"
  | .prod a b =>
    let k := tail.getD 0
    let pad := if orNil then ind ++ "    " else ind ++ "  "
    let name (i : Nat) := let n := s!"t{depth}_{i}"; if v == n then n ++ "_" else n
    let rest := match b with
      | .prod .. => b.check mod v ind label depth orNil (some (k + 1))
      | _ => b.check mod (name (k + 1)) pad s!"{label}[{k + 1}]" (depth + 1)
    let elems := a.check mod (name k) pad s!"{label}[{k}]" (depth + 1) ++ rest
    if tail.isSome then elems else
      let names := ", ".intercalate ((List.range t.arity).map name)
      fail s!"::Array === {v} && [*{v}].size == {t.arity}" s!"an Array of {t.arity} elements" ++
        let body := fun ind => s!"{ind}0.then do |;{names}|\n{ind}  {names} = {v}\n{elems}{ind}end\n"
        if orNil then s!"{ind}unless nil.equal?({v})\n{body (ind ++ "  ")}{ind}end\n" else body ind

def PubType.ofLean (t : PubType) (v : String) (tail := false) : String :=
  match t, v with
  | .nat, v | .int, v | .uint .., v | .fin _, v | .bitvec _, v | .float, v | .float32, v => v
  -- Not the String itself: a shared container or constant may still hold it, and the caller may
  -- change what it gets.
  | .string, v | .bytes, v => s!"{v}.dup"
  | .slice, v => s!"Lydite.slice_text({v})"
  | .rat, v => s!"{v}.then \{ |q| ::Kernel.Rational(q.f0, q.f1) }"
  | .date, v => s!"Lydite.ruby_date({v})"
  | .time, v => s!"Lydite.ruby_time({v})"
  | .sint _ b, v => s!"(({v} ^ 2**{b - 1}) - 2**{b - 1})"
  | .char, v => s!"[{v}].pack(\"U\")"
  | .bool, v => s!"{v} == 1"
  | .unit, _ => "nil"
  | .struct r, v => s!"decode_{structIdent r}({v})"
  | .generic _ id .., v => s!"decode_{id}({v})"
  | .param _, v => v
  | .subtype b .., v => b.ofLean v
  | .enum _ syms, v => s!"[{symbolList syms}].freeze[{v}]"
  | .option e, v =>
    let x := e.ofLean "e"
    s!"Lydite.some({v})" ++ if x == "e" then "" else s!"&.then \{ |e| {x} }"
  -- Not `dup`: it would copy the internal holder count to the caller's Array.
  | .array e, v | .vector e _, v => let x := e.ofLean "e"; if x == "e" then s!"::Array.new({v})" else s!"{v}.map \{ |e| {x} }"
  -- Not a silent `to_h`: keys distinct in Lean can be equal in Ruby (`0.0` and `-0.0` under a bitwise order).
  | .map k e _ g .., v =>
    s!"{methodName g}({v}).then \{ |a| a.to_h \{ |t| [{k.ofLean "t.f0"}, {e.ofLean "t.f1"}] }" ++
      ".tap { |h| raise ::RangeError, \"map has keys that are distinct in Lean but equal in Ruby\" if h.size != a.size } }"
  | .set e _ g .., v =>
    s!"{methodName g}({v}).then \{ |a| ::Set.new(a) \{ |e| {e.ofLean "e"} }" ++
      ".tap { |s| raise ::RangeError, \"set has elements that are distinct in Lean but equal in Ruby\" if s.size != a.size } }"
  | .list e, v =>
    let x := e.ofLean "e"
    s!"Lydite.array_of({v})" ++ if x == "e" then "" else s!".map \{ |e| {x} }"
  | .prod a b, v =>
    let c := if tail then v else "t"
    let els := s!"{a.ofLean s!"{c}.f0"}, {b.ofLean s!"{c}.f1" (b matches .prod ..)}"
    if tail then els else s!"{v}.then \{ |t| [{els}] }"

def PubType.helpers : PubType → List Helper
  | .option e => [.ctor, .some] ++ e.helpers
  | .list e => [.listOf, .arrayOf] ++ e.helpers
  | .array e | .vector e _ => e.helpers
  | .map k e .. => .ctor :: .some :: .tables :: k.helpers ++ e.helpers
  | .set e .. => .some :: .tables :: e.helpers
  | .prod a b => .ctor :: a.helpers ++ b.helpers
  | .subtype b .. => b.helpers
  | .string => [.text, .heldText, .bare]
  | .slice => [.ctor, .sliceText, .text, .bare]
  | .char => [.bare]
  | .rat => [.ctor]
  | .date => [.date]
  | .time => [.time]
  | _ => []

def PubType.hasText : PubType → Bool
  | .string => true
  | .option e | .list e | .array e | .vector e _ | .set e .. | .subtype e .. => e.hasText
  | .prod a b | .map a b .. => a.hasText || b.hasText
  | _ => false

def PubType.hasCondition : PubType → Bool
  -- Not only subtypes: the field checks of a parameterized structure are a method of the module too.
  | .subtype .. | .generic .. => true
  | .option e | .list e | .array e | .vector e _ | .set e .. => e.hasCondition
  | .prod a b | .map a b .. => a.hasCondition || b.hasCondition
  | _ => false

def PubField.keyword (f : PubField) : String := s!"{f.name}:{(f.default.map (" " ++ ·)).getD ""}"

def PubField.parentNew (f : PubField) (v : String) : String :=
  let r := match f.ty with | .struct r => r | _ => ""
  s!"{r}.new({", ".intercalate (f.inherited.map fun g => s!"{g.name}: {v}{g.name}").toList})"

def PubField.parentBuild (f : PubField) (v : String) : String :=
  let r := match f.ty with | .struct r => r | _ => ""
  s!"Lydite.build({r}, \{ {", ".intercalate (f.inherited.map fun g => s!"{g.name}: {v}{g.name}").toList} })"

-- Not Ruby's own message: it names neither what ran nor the setting that helps.
def stackRescue (error what ind : String) : String :=
  s!"{ind}rescue ::SystemStackError\n{ind}  raise {error}, \"{what} ran out of Ruby's stack (deep recursion or deeply nested data); " ++
    "set RUBY_THREAD_VM_STACK_SIZE (bytes), or RUBY_FIBER_VM_STACK_SIZE in a Fiber, to raise the limit\"\n"

-- Not every type: Lean may give back another value than Ruby passed (a Float32 rounded, a map in its own order),
-- and a parameterized structure's class does not freeze its fields.
-- Not an Array, though it is safe: a kept value counts as shared, so Lean would copy the Array on its first write.
def PubType.keeps (kept : List String) (slices : Bool) : PubType → Bool
  | .slice => slices
  | .float32 | .array _ | .vector .. | .map .. | .set .. | .generic .. | .param _ => false
  | .struct r => kept.contains r
  | .option e | .list e | .subtype e .. => e.keeps kept slices
  | .prod a b => a.keeps kept slices && b.keeps kept slices
  | _ => true

-- Not a Float: `0.0` and `-0.0` are equal in Ruby but not in Lean. Not a Slice: it has hidden text around it.
def PubType.plain : PubType → Bool
  | .nat | .int | .bool | .string | .char | .unit | .uint .. | .sint .. | .fin _ | .bitvec _ | .enum .. | .bytes => true
  | .option e | .subtype e .. => e.plain
  | _ => false

-- Not a Data that is built anew on the way out: a result would never be found again.
def PubType.keptData (kept : List String) : PubType → Bool
  | .struct r => kept.contains r
  | .option e | .subtype e .. => e.keptData kept
  | _ => false

def PubType.shape (t : PubType) (tail := false) : String :=
  match t with
  | .list e | .array e | .vector e _ => s!"[::Array, {e.shape}]"
  | .set e .. => s!"[::Set, {e.shape}]"
  | .map k e .. => s!"[::Hash, {k.shape}, {e.shape}]"
  | .prod a b =>
    let parts := s!"{a.shape}, {b.shape (b matches .prod ..)}"
    if tail then parts else s!"[::Array, {parts}]"
  | .option e | .subtype e .. => e.shape
  | _ => "nil"

structure Table where
  name : String
  -- Tells whether a result may be remembered.
  fresh : Option Name
  -- The values are Data, or `nil`.
  data : Option PubType := none
  update : Option String := none

-- How a map or set is remembered.
-- Not with a Data as a key or element: it is found again only as the same object, and apps build keys anew.
def PubType.table (kept : List String) : PubType → Option Table
  | .map k e f _ update fresh =>
    let put (source : Source) := update.map fun f =>
      let key := k.toLean "k"
      let removed := if key == "k" then "r" else s!"r.map \{ |k| {key} }"
      s!"->(c, r, *m; a) \{ m, a = m.map \{ |m| {mapPairs key (e.toLean "e") "m" source} }; Lydite.some({methodName f}(c, {removed}, m, a)) }"
    if !k.plain then none
    else if e.plain then some { name := methodName f, fresh, update := put .contents }
    else if e.keptData kept then some { name := methodName f, fresh, data := some e, update := put .converted }
    else none
  | .set e f _ update fresh =>
    let elems (v : String) := let x := e.toLean "e"; if x == "e" then v else s!"{v}.map \{ |e| {x} }"
    let put := update.map fun f => s!"->(c, r, a) \{ Lydite.some({methodName f}(c, {elems "r"}, {elems "a"})) }"
    if e.plain then some { name := methodName f, fresh, update := put } else none
  | _ => none

def PubType.flat (known : List String) : PubType → Bool
  | .list _ => false
  | .struct r => known.contains r
  | .option e | .subtype e .. => e.flat known
  | .prod a b => a.flat known && b.flat known
  | _ => true

def Api.kept (a : Api) (slices := true) : List String := Id.run do
  let mut kept := (a.structs.filter (·.generic.isNone)).toList.map (·.ruby) ++ a.variants.toList.map (·.ruby)
  repeat
    let next := kept.filter fun r =>
      a.structs.all (fun s => s.ruby != r || s.fields.all (·.ty.keeps kept slices)) &&
      a.variants.all (fun v => v.ruby != r || v.ctors.all (kept.contains ·.1))
    if next.length == kept.length then break
    kept := next
  return kept

-- Not every type: finding a small value again costs as much as converting it.
-- Not a type holding a Slice: a result's Slice still has the text around it, which Ruby never sees, so a call would
-- depend on whether its argument was remembered.
def Api.recalled (a : Api) : List String := Id.run do
  let kept := a.kept (slices := false)
  let mut flat : List String := []
  repeat
    let next := kept.filter fun r =>
      a.structs.all (fun s => s.ruby != r || s.fields.all (·.ty.flat flat)) &&
      a.variants.all (fun v => v.ruby != r || v.ctors.all (flat.contains ·.1))
    if next.length == flat.length then break
    flat := next
  let taken := a.fns.toList.flatMap fun f => f.params.toList.filterMap fun p =>
    match p.ty with | .struct r => some r | _ => none
  return kept.filter (fun r => !flat.contains r && taken.contains r) ++
    (a.fns.toList.flatMap fun f => f.params.toList.filterMap (·.ty.table kept |>.map (·.name))).eraseDups

-- Not Ruby's own dump of a Data: loading it skips `new`, and fails once the class has another field.
-- Not `to_h` itself: an app may give the class another one, as for JSON.
-- Not `to_h` at once: if the stack runs out there, Ruby ends the process; in a block call it raises SystemStackError.
def marshalMethods : String :=
  "    private def marshal_dump = [nil].each { } && ::Data.instance_method(:to_h).bind_call(self)\n" ++
  "    private def marshal_load(fields) = initialize(**fields)\n"

def PubStruct.ruby' (s : PubStruct) (mod : Name) (kept : Bool) : String := Id.run do
  let r := s.ruby
  let id := s.ident
  let names := s.flat.map (·.name)
  let mut out := ""
  let incl := (s.variant.elim "" fun v => s!"    include {v}\n") ++ marshalMethods
  if s.generic.isSome then
    -- Not checking in `new`: the class does not know which instance it holds, so each function
    -- that takes one checks its fields.
    if s.emitClass then
      let body := incl ++ if s.fields.any (·.default.isSome) then
        s!"    def initialize({", ".intercalate (s.fields.map PubField.keyword).toList}) = super\n" else ""
      out := s!"  {r} = ::Data.define{if names.isEmpty then "" else s!"({", ".intercalate (names.map (":" ++ ·)).toList})"} do\n{body}  end\n\n"
    let checks := String.join (s.fields.map fun f => f.ty.check mod s!"v.{f.name}" "    " s!"#\{label}.{f.name}").toList
    out := out ++ s!"  private def check_{id}(v, label)\n{checks}  end\n"
    if s.variant.isSome then
      let copies := s.fields.map fun f => s!"{f.name}: {f.ty.frozen s!"v.{f.name}"}"
      out := out ++ s!"\n  private def copy_{id}(v) = {if copies.isEmpty then "v" else s!"{r}.new({", ".intercalate copies.toList})"}\n"
  else if names.isEmpty then
    out := s!"  {r} = ::Data.define do\n{incl}  end\n"
  else
    out := s!"  {r} = ::Data.define({", ".intercalate (names.map (":" ++ ·)).toList}) do\n{incl}"
    out := out ++ s!"    def initialize({", ".intercalate (s.flat.map PubField.keyword).toList})\n"
    for f in s.fields do
      -- Not checking inherited fields here: the parent's `new` checks them and runs its conditions.
      if !f.inherited.isEmpty then
        -- Not the bare subobject name: a field of the structure may have it.
        out := out ++ s!"      __{f.name} = {f.parentNew ""}\n" ++
          String.join (f.inherited.map fun g => s!"      {g.name} = __{f.name}.{g.name}\n").toList
        continue
      -- Not in the Data itself: a condition is a method of the module, where conversions are private.
      out := out ++ if f.ty.hasCondition then
        s!"      ::{rubyPath mod}.instance_exec do\n{f.ty.check mod f.name "        "}      end\n"
      else f.ty.check mod f.name "      "
    for (check, prop, arity) in s.conditions do
      let args := ", ".intercalate ((s.fields.extract 0 arity).map fun f =>
        f.ty.toLean (if f.inherited.isEmpty then f.name else s!"__{f.name}")).toList
      out := out ++ s!"      ::{rubyPath mod}.instance_exec do\n        raise ::ArgumentError, \"{r} must satisfy {((rubyStr prop).drop 1).dropEnd 1}\" unless {methodName check}({args}) == 1\n      end\n"
    for f in s.fields.filter (·.inherited.isEmpty) do
      let copy := f.ty.frozen f.name
      if copy != f.name then out := out ++ s!"      {f.name} = {copy}\n"
    out := out ++ "      super\n"
    -- Not only in the module's methods: a condition is compiled Lean and may recurse as deep as the data.
    if !s.conditions.isEmpty || s.fields.any (·.ty.hasCondition) then
      out := out ++ stackRescue s!"::{rubyPath mod}::Lydite::StackOverflow" s!"`{r}.new`" "    "
    out := out ++ "    end\n  end\n"
  let read (f : PubField) : String := match f.slot with
    | .obj i => if s.trivial then "c" else fieldOf "c" i
    | .scalar k => s!"c.scalars[{k}]"
  -- Not left to `new`: a result is built without it, and a parameterized structure's `new` does not freeze.
  let decoded (f : PubField) :=
    let v := f.ty.ofLean (read f)
    -- Not `v` in place: these convert `v` once per use.
    if f.ty.reprBase matches .option _ | .prod .. then
      let z := f.ty.frozen "z" none true
      if z == "z" then v else s!"{v}.then \{ |z| {z} }"
    else f.ty.frozen v none true
  let decodeArgs := ", ".intercalate (s.fields.map fun f =>
    if f.inherited.isEmpty then s!"{f.name}: {decoded f}" else s!"**{decoded f}.to_h").toList
  out := out ++ s!"\n  private def decode_{id}(c) = {if names.isEmpty then s!"{r}.new"
    else if s.generic.isSome then s!"{r}.new({decodeArgs})"
    else if kept && !s.trivial then s!"(v = c.origin).is_a?({r}) ? v : c.adopt(Lydite.build({r}, \{ {decodeArgs} }))"
    else s!"Lydite.build({r}, \{ {decodeArgs} })"}\n"
  let useHeld := s.generic.isNone && s.fields.any fun f => !f.inherited.isEmpty || f.ty.hasText
  let field (f : PubField) :=
    let v := if f.inherited.isEmpty then s!"v.{f.name}"
      -- Not always `new`: the parent's fields were checked when `v` was made.
      else if useHeld then s!"(held ? {f.parentBuild "v."} : {f.parentNew "v."})"
      else f.parentNew "v."
    f.ty.toLean v (held := useHeld)
  let shareable := if kept && !s.trivial then "fixed" else "::Ractor.shareable?(v)"
  -- Not a subclass: its readers may return any String.
  -- Not one that can still change, such as one from `YAML.unsafe_load`: it may have been given other Strings since.
  let held := if useHeld then s!"    held = {shareable} && v.instance_of?({r})\n" else ""
  if s.trivial then
    let value := field s.fields[0]!
    return out ++ if useHeld then s!"\n  private def encode_{id}(v)\n{held}    {value}\n  end\n"
      else s!"\n  private def encode_{id}(v) = {value}\n"
  let objs := s.fields.filterMap fun f => match f.slot with | .obj i => some (i, field f) | _ => none
  let objs := objs.qsort (·.1 < ·.1) |>.map (·.2)
  let scalars := s.fields.filterMap fun f => match f.slot with | .scalar k => some (k, field f) | _ => none
  if objs.isEmpty && scalars.isEmpty then
    return out ++ s!"\n  private def encode_{id}(_v) = {s.tag}\n"
  let ctor := newCtor (toString s.tag) objs.toList
  if scalars.isEmpty && !kept && !useHeld then
    return out ++ s!"\n  private def encode_{id}(v) = {ctor}\n"
  -- Not kept if it can still change, such as one from `YAML.unsafe_load`: a result would change with it.
  -- Not checked after reading the fields: another thread may change it and then freeze it.
  let fixed := if kept then "    fixed = ::Ractor.shareable?(v)\n" else ""
  out := out ++ s!"\n  private def encode_{id}(v)\n{fixed}{held}    c = {ctor}\n"
  for (k, e) in scalars do
    out := out ++ s!"    c.scalars![{k}] = {e}\n"
  return out ++ s!"    {if kept then "fixed ? c.keep(v) : c" else "c"}\n  end\n"

def PubVariant.ruby' (v : PubVariant) (mod : Name) : String :=
  let id := v.ident
  let each (helper arg : String) := String.join (v.ctors.map fun (c, cid) => s!"    when {c} then {helper}_{cid}({arg})\n").toList
  let decode := String.join (v.ctors.mapIdx fun i (_, cid) => s!"    when {i} then decode_{cid}(c)\n").toList
  -- Not reading the tag of a lone constructor: Lean may hold it as its only field, with no tag.
  let decode := match v.ctors with
    | #[(_, cid)] => s!"  private def decode_{id}(c) = decode_{cid}(c)\n\n"
    | _ => s!"  private def decode_{id}(c)\n    case Lydite.tag(c)\n{decode}    end\n  end\n\n"
  let generic := if v.generic.isNone then "" else
    -- Not the whole path to a deep value: the labels of a long chain would take quadratic space.
    s!"  private def check_{id}(v, label)\n    label = \"#\{label[0, 60]}...\" if label.size > 80\n    case v\n{each "check" "v, label"}" ++
    s!"    else raise ::ArgumentError, \"#\{label} must be a {rubyPath mod}::{v.ruby}, got #\{v.inspect}\"\n    end\n  end\n\n" ++
    s!"  private def copy_{id}(v)\n    case v\n{each "copy" "v"}    end\n  end\n\n"
  generic ++ decode ++
    -- Not trusting `is_a?`: a caller's own class can include the module without being a constructor.
    s!"  private def encode_{id}(v)\n    case v\n{each "encode" "v"}" ++
    s!"    else raise ::ArgumentError, \"#\{v.inspect} is not a constructor of {v.ruby}\"\n    end\n  end\n"

-- Not through a List or a structure: only an argument that is itself a table is read by its own `each`.
def PubType.tableClass : PubType → Option String
  | .map .. => some "::Hash"
  | .set .. => some "::Set"
  | .option e | .subtype e .. => e.tableClass
  | _ => none

def Api.helpers (a : Api) : List Helper :=
  let kept := a.kept (slices := false)
  let types := a.structs.flatMap (·.fields.map (·.ty)) ++
    a.fns.flatMap fun f => f.params.map (·.ty) ++ f.error.toArray |>.push f.result
  (if a.structs.any (fun s => !s.trivial && !s.fields.isEmpty) then [.ctor] else []) ++
    (if a.variants.isEmpty then [] else [.tag]) ++
    (if a.fns.any (·.error.isSome) then [.error] else []) ++
    (if a.fns.isEmpty then [] else [.trace]) ++
    (if a.structs.any (fun s => s.generic.isNone && !s.flat.isEmpty) then [.build] else []) ++
    (if a.recalled.isEmpty then [] else [.recall]) ++
    (if a.fns.any (fun f => f.params.any (·.ty.table kept |>.isSome)) then [.recallTable] else []) ++
    (if a.fns.any (fun f => f.params.any (·.ty.tableClass.isSome)) then [.snapshot] else []) ++
    types.toList.flatMap (·.helpers)

def PubFn.ruby (f : PubFn) (mod : Name) (kept recalled : List String) : String :=
  let name (t : PubType) := match t with | .struct r => if recalled.contains r then some r else none | _ => none
  let checks := String.join (f.params.map fun p =>
    (p.ty.tableClass.elim "" fun c => s!"    {p.name} = Lydite.snapshot({p.name}, {c}) \{ {p.ty.shape} }\n") ++
      p.ty.check mod p.name "    " (snapshot := p.ty.tableClass.isSome)).toList
  -- Not a fixed name: a parameter may have it.
  let memo := (List.range (f.params.size + 1)).map ("memo" ++ "".pushn '_' ·) |>.find? (fun m => f.params.all (·.name != m)) |>.getD "memo"
  let table (t : PubType) := t.table kept |>.filter (recalled.contains ·.name)
  let usesMemo := (name f.result).isSome || (table f.result).any (·.fresh.isSome) ||
    f.params.any fun p => (name p.ty).isSome || (table p.ty).isSome
  let lean := f.params.map fun p => match name p.ty with
    | some r => s!"Lydite.recall({memo}, :\"{r}\", {p.name}) \{ {p.ty.toLean p.name} }"
    | none => match table p.ty with
      -- Not `p.name` in the block: another thread may change the Hash after its contents were noted.
      | some { name, data, update, .. } =>
        let source := if data.isSome then Source.converted else .contents
        let arg := (data.elim "" fun e => s!", convert: ->(e) \{ {e.toLean "e"} }") ++ (update.elim "" (", update: " ++ ·))
        s!"Lydite.recall_table({memo}, :{name}, {p.name}{arg}) \{ |{p.name}| {p.ty.toLean p.name (source := source)} }"
      | none => p.ty.toLean p.name
  let result (v : String) := match name f.result with
    | some r => s!"{v}.then \{ |c| Lydite.remember({memo}, :\"{r}\", c) \{ {f.result.ofLean "c"} } }"
    | none => match table f.result with
      | some { name, fresh := some fresh, .. } =>
        s!"{v}.then \{ |c| Lydite.remember_table({memo}, :{name}, c.freeze, {methodName fresh}(c)) \{ {f.result.ofLean "c"} } }"
      | _ => f.result.ofLean v
  let conds := f.bounds ++ f.proofs.map (·.2)
  let checks := conds.foldl (init := checks) fun out (check, prop, arity) =>
    out ++ s!"    raise ::ArgumentError, \"arguments must satisfy {((rubyStr prop).drop 1).dropEnd 1}\" unless {methodName check}({", ".intercalate (lean.extract 0 arity).toList}) == 1\n"
  let args := f.proofs.foldl (init := lean) fun as (i, _) => as.insertIdxIfInBounds i "nil"
  -- Not without the world: an `IO` function takes it as its last argument.
  let world := if f.effect == .pure then #[] else #["nil"]
  let call := s!"{f.decl.mangle}({", ".intercalate (args ++ world).toList})"
  let unit (v : String) := if f.result.reprBase matches .unit then "nil" else result v
  let ps := f.params.map fun p => match p.default with | some v => s!"{p.name} = {v}" | none => p.name
  let body := match f.effect, f.error with
    -- Not a bare `IOError`: a structure of the module may have that name.
    | .io, _ =>
      s!"    {call}.then do |r|\n      raise ::IOError, {(``IO.Error.toString).mangle}(r.f0) if r.tag == 1\n\n      {unit "r.f0"}\n    end\n"
    | .eio, some e =>
      s!"    {call}.then do |r|\n      raise Lydite::Error, {e.ofLean "r.f0"} if r.tag == 1\n\n      {unit "r.f0"}\n    end\n"
    -- Not `nil` alone: the call that yields the unit still has to run.
    | _, none => if f.result.reprBase matches .unit then s!"    {call}\n    nil\n" else s!"    {result call}\n"
    | _, some e =>
      -- Not a local variable: it could take the name of a parameter.
      s!"    {call}.then do |r|\n      raise Lydite::Error, {e.ofLean "r.f0"} if r.tag == 0\n\n" ++
        s!"      {result "r.f0"}\n    end\n"
  let deep := stackRescue "Lydite::StackOverflow" s!"`{f.decl}`" "  "
  s!"  def {f.name}({", ".intercalate ps.toList})\n{if usesMemo then s!"    {memo} = Lydite.take_memo\n" else ""}{checks}{body}{deep}" ++
    (if usesMemo then s!"  ensure\n    Lydite.put_memo({memo})\n" else "") ++ "  end\n"

-- Not the line as it is: Ruby obeys a `shareable_constant_value: literal` comment anywhere in a file.
def commentLine (l : String) : String :=
  if (l.toLower.replace "-" "_").contains "shareable_constant_value" then l.replace ":" "\\:" else l

def comment (doc : Option String) (ind : String) : String :=
  match doc with
  | none => ""
  | some d => String.join (d.splitOn "\n" |>.map fun l => s!"{ind}# {commentLine l}".trimAsciiEnd.toString ++ "\n")

def PubStruct.path (s : PubStruct) : List String := s.ruby.splitOn "::"

-- Not definition order: `Shop::Account = ...` needs `Shop` first, so shorter paths go first.
def Api.sortedStructs (a : Api) : Array PubStruct :=
  a.structs.insertionSort (·.path.length < ·.path.length)

-- Not a module for every prefix: a prefix that is itself a structure is already a Data class.
def Api.containers (a : Api) : List String :=
  let all := a.sortedStructs.toList.flatMap fun s =>
    (List.range s.path.length).drop 1 |>.map fun n => "::".intercalate (s.path.take n)
  all.eraseDups.filter fun c => !a.structs.any (·.ruby == c)

def Api.containerDoc (a : Api) (c : String) : Option String := a.variants.find? (·.ruby == c) |>.bind (·.doc)

def Api.containerParams (a : Api) (c : String) : String :=
  match a.variants.find? (·.ruby == c) |>.bind (·.generic) with
  | some ps => s!"[{", ".intercalate ps}]"
  | none => ""

-- Not all containers first: `module Account::Billing` needs the `Account` class above it, so both go by depth.
def Api.ruby (a : Api) : String :=
  let kept := a.kept
  let known := a.kept (slices := false)
  let recalled := a.recalled
  let items := (a.containers.map fun c => ((c.splitOn "::").length, "\n" ++ comment (a.containerDoc c) "  " ++ s!"  module {c}; end\n")).toArray ++
    a.sortedStructs.map fun s => (s.path.length, "\n" ++ comment (if s.emitClass then s.doc else none) "  " ++ s.ruby' a.mod (kept.contains s.ruby))
  String.join (items.insertionSort (·.1 < ·.1) |>.map (·.2)).toList ++
    String.join (a.variants.map (fun v => "\n" ++ v.ruby' a.mod)).toList ++
    String.join (a.fns.map (fun f => "\n" ++ comment f.doc "  " ++ f.ruby a.mod known recalled)).toList

-- Not every default by position: Ruby fills positional arguments from the first field on.
def PubStruct.optionalAt (s : PubStruct) (i : Nat) : String :=
  if i + (s.flat.reverse.takeWhile (·.default.isSome)).size < s.flat.size then "" else "?"

def PubStruct.rbs (s : PubStruct) (ind : String) : String := Id.run do
  if let some (params, types) := s.generic then
    unless s.emitClass do return ""
    let ps := s!"[{", ".intercalate params}]"
    let fields := s.fields.zip (types.map (·.1))
    let pos := ", ".intercalate (fields.mapIdx fun i (f, t) => s!"{s.optionalAt i}{t} {f.name}").toList
    let kw := ", ".intercalate (fields.map fun (f, t) => s!"{if f.default.isSome then "?" else ""}{f.name}: {t}").toList
    let incl := match s.variant with | some v => s!"{ind}  include {v}{ps}\n" | none => ""
    let kwNew := if fields.isEmpty then "" else s!"{ind}              | {ps} ({kw}) -> {s.ruby}{ps}\n"
    return comment s.doc ind ++ s!"{ind}class {s.ruby}{ps} < ::Data\n" ++ incl ++
      String.join (fields.map fun (f, t) => comment f.doc (ind ++ "  ") ++ s!"{ind}  attr_reader {f.name}: {t}\n").toList ++
      s!"{ind}  def self.new: {ps} ({pos}) -> {s.ruby}{ps}\n{kwNew}{ind}end\n"
  let mut out := comment s.doc ind ++ s!"{ind}class {s.ruby} < ::Data\n"
  if let some v := s.variant then out := out ++ s!"{ind}  include {v}\n"
  for f in s.flat do
    out := out ++ comment f.doc (ind ++ "  ") ++ s!"{ind}  attr_reader {f.name}: {f.ty.rbs}\n"
  let pos := ", ".intercalate (s.flat.mapIdx fun i f => s!"{s.optionalAt i}{f.ty.rbs} {f.name}").toList
  let kw := ", ".intercalate (s.flat.map fun f => s!"{if f.default.isSome then "?" else ""}{f.name}: {f.ty.rbs}").toList
  out := out ++ s!"{ind}  def self.new: ({pos}) -> instance\n"
  unless s.flat.isEmpty do
    out := out ++ s!"{ind}              | ({kw}) -> instance\n"
  return out ++ s!"{ind}end\n"

-- Not the structure's own conditions alone: its `new` also runs those of the parents it `extends`.
partial def Api.conditionsOf (a : Api) (s : PubStruct) : Array String :=
  let parents := s.fields.filterMap fun f => if f.inherited.isEmpty then none else a.structs.find? (.struct ·.ruby == f.ty)
  parents.flatMap a.conditionsOf ++ s.conditions.map (·.2.1)

def PubFn.rbs (f : PubFn) (ind : String) : String :=
  let ps := ", ".intercalate (f.params.map fun p => s!"{if p.default.isSome then "?" else ""}{p.ty.rbs} {p.name}").toList
  comment f.doc ind ++ s!"{ind}def self.{f.name}: ({ps}) -> {f.result.rbs}\n"

def emitRbs (api : Api) : String := Id.run do
  let mod := api.mod
  let parts := mod.components.map (·.toString)
  let mut out := s!"# Generated by Lydite from {mod}. Do not edit.\n\n"
  let mut ind := ""
  for p in parts do
    out := out ++ s!"{ind}module {p}\n"
    ind := ind ++ "  "
  for c in api.containers do
    out := out ++ comment (api.containerDoc c) ind ++ s!"{ind}module {c}{api.containerParams c}\n{ind}end\n"
  for s in api.sortedStructs do
    out := out ++ s.rbs ind
  -- Not `untyped`: the value is one of the error types of the functions that raise.
  let errors := (api.fns.filterMap (·.error)).map (·.rbs) |>.toList.eraseDups
  unless api.fns.isEmpty do
    out := out ++ s!"{ind}LEAN_NAMES: ::Hash[::String, ::String]\n{ind}module Lydite\n" ++
      s!"{ind}  class StackOverflow < ::StandardError\n{ind}  end\n" ++
      s!"{ind}  def self.backtrace: (::Exception e) -> ::Array[::String]\n"
    unless errors.isEmpty do
      out := out ++ s!"{ind}  class Error < ::StandardError\n" ++
        s!"{ind}    attr_reader value: {" | ".intercalate errors}\n{ind}  end\n"
    out := out ++ s!"{ind}end\n"
  for f in api.fns do
    out := out ++ f.rbs ind
  for _ in parts do
    ind := ind.drop 2 |>.toString
    out := out ++ s!"{ind}end\n"
  return out

end Lydite
