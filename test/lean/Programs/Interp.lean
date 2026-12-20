import Std.Data.HashMap

namespace Programs.Interp

inductive Tok where
  | num (n : Nat)
  | ident (s : String)
  | sym (c : Char)
  deriving BEq, Repr, Inhabited

partial def tokenize (s : String) : List Tok :=
  go s.toList []
where
  go : List Char → List Tok → List Tok
    | [], acc => acc.reverse
    | c :: cs, acc =>
      if c.isWhitespace then go cs acc
      else if c.isDigit then
        let ds := (c :: cs).takeWhile Char.isDigit
        go ((c :: cs).drop ds.length) (.num (String.ofList ds).toNat! :: acc)
      else if c.isAlpha then
        let ds := (c :: cs).takeWhile Char.isAlphanum
        go ((c :: cs).drop ds.length) (.ident (String.ofList ds) :: acc)
      else go cs (.sym c :: acc)

inductive Expr where
  | lit (n : Int)
  | var (x : String)
  | bin (op : Char) (a b : Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | assign (x : String) (e : Expr)
  | print (e : Expr)
  deriving Repr, Inhabited

abbrev Parser := StateT (List Tok) (Except String)

private def peek : Parser (Option Tok) := return (← get).head?
private def advance : Parser Unit := modify List.tail

mutual
  private partial def atom : Parser Expr := do
    match ← peek with
    | some (.num n) => advance; return .lit n
    | some (.ident x) => advance; return .var x
    | some (.sym '(') =>
      advance
      let e ← expr
      unless (← peek) == some (.sym ')') do throw "expected )"
      advance
      return e
    | t => throw s!"unexpected {repr t}"
  private partial def term : Parser Expr := do
    let mut e ← atom
    repeat
      match ← peek with
      | some (.sym c) =>
        if c == '*' || c == '/' || c == '%' then advance; e := .bin c e (← atom) else break
      | _ => break
    return e
  private partial def expr : Parser Expr := do
    let mut e ← term
    repeat
      match ← peek with
      | some (.sym c) =>
        if c == '+' || c == '-' then advance; e := .bin c e (← term) else break
      | _ => break
    return e
end

private partial def stmts : Parser (List Stmt) := do
  let mut out := #[]
  repeat
    match ← peek with
    | none => break
    | some (.ident "print") => advance; out := out.push (.print (← expr))
    | some (.ident x) =>
      advance
      unless (← peek) == some (.sym '=') do throw s!"expected = after {x}"
      advance
      out := out.push (.assign x (← expr))
    | some t => throw s!"unexpected {repr t}"
    if (← peek) == some (.sym ';') then advance
  return out.toList

def eval (env : Std.HashMap String Int) : Expr → Except String Int
  | .lit n => pure n
  | .var x => match env[x]? with | some v => pure v | none => throw s!"unbound {x}"
  | .bin op a b => do
    let x ← eval env a
    let y ← eval env b
    match op with
    | '+' => pure (x + y)
    | '-' => pure (x - y)
    | '*' => pure (x * y)
    | '/' => if y == 0 then throw "division by zero" else pure (x / y)
    | _ => if y == 0 then throw "division by zero" else pure (x % y)

def run (src : String) : Except String (List Int) := do
  let (prog, _) ← stmts.run (tokenize src)
  let (_, out) ← prog.foldlM (init := ((∅ : Std.HashMap String Int), #[])) fun (env, out) s =>
    match s with
    | .assign x e => return (env.insert x (← eval env e), out)
    | .print e => return (env, out.push (← eval env e))
  return out.toList

private def source (n : Nat) : String :=
  let body := (List.range n).map fun i => s!"x{i % 10} = (x{(i + 3) % 10} * {i % 7 + 1} + {i}) % 1000003; "
  "".intercalate ((List.range 10).map fun i => s!"x{i} = {i}; ") ++ "".intercalate body ++ "print x0 + x5 * 2; print (x9 - x1) / 3"

def program (n : Nat) : String :=
  match run (source n) with
  | .ok out => toString out
  | .error e => s!"error: {e}"

def errors (_ : Nat) : String :=
  toString (["print 1 / 0", "print y", "x = (1 + 2", "print 2 * (3 + 4) - 5 % 3"].map fun s =>
    match run s with | .ok v => toString v | .error e => e)

end Programs.Interp
