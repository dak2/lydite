import Std.Data.HashMap
import Std.Data.TreeMap
namespace Shop
open Std

inductive Category where
  | food | tool | toy
  deriving Repr, Hashable, DecidableEq, Ord, Inhabited

def Category.name : Category → String
  | .food => "food" | .tool => "tool" | .toy => "toy"

structure Product where
  sku : String
  name : String
  price : Nat
  category : Category := .tool
  tags : List String := []
  deriving Repr, BEq, Inhabited

structure Line where
  product : Product
  qty : Nat := 1
  deriving Repr, BEq

inductive Discount where
  | none
  | percent (p : Nat)
  | flat (amount : Nat)
  | buyNGetOne (n : Nat)
  deriving Repr, BEq

structure Order where
  id : Nat
  customer : String
  lines : Array Line
  discount : Discount := .none
  deriving Repr, BEq

inductive OrderError where
  | empty
  | unknownSku (sku : String)
  | tooMany (sku : String) (qty : Nat)
  | badQty (sku qty : String)
  deriving Repr, BEq

instance : ToString OrderError where
  toString
    | .empty => "order is empty"
    | .unknownSku s => s!"unknown sku {s}"
    | .tooMany s q => s!"too many of {s}: {q}"
    | .badQty s q => s!"bad quantity for {s}: {q}"

def Line.subtotal (l : Line) : Nat := l.product.price * l.qty

def Order.subtotal (o : Order) : Nat := o.lines.foldl (· + ·.subtotal) 0

def Discount.apply (d : Discount) (o : Order) : Nat :=
  let sub := o.subtotal
  match d with
  | .none => sub
  | .percent p => sub - sub * (min p 100) / 100
  | .flat a => sub - a
  | .buyNGetOne n =>
    o.lines.foldl (fun acc l => acc + l.product.price * (l.qty - l.qty / (n + 1))) 0

def Order.total (o : Order) : Nat := o.discount.apply o

def catalog : List Product :=
  [ { sku := "A1", name := "Apple", price := 120, category := .food, tags := ["fruit", "fresh"] },
    { sku := "H7", name := "Hammer", price := 1500 },
    { sku := "R2", name := "Robot", price := 4200, category := .toy, tags := ["gift"] },
    { sku := "B3", name := "Bread", price := 260, category := .food } ]

def findProduct (sku : String) : Option Product := catalog.find? (·.sku == sku)

def parseLine (s : String) : Except OrderError Line := do
  let (sku, q) ← match s.splitOn " x " |>.map (·.trimAscii.copy) with
    | [sku, q] => pure (sku, some q)
    | [sku] => pure (sku, none)
    | _ => throw (.unknownSku s.trimAscii.copy)
  let some p := findProduct sku | throw (.unknownSku sku)
  let some q := q | return { product := p }
  let some qty := q.toNat? | throw (.badQty sku q)
  if qty == 0 then throw (.badQty sku q)
  if qty > 99 then throw (.tooMany sku qty)
  return { product := p, qty }

def parseOrder (id : Nat) (customer text : String) : Except OrderError Order := do
  let parts := (text.splitOn ",").filter (!·.trimAscii.copy.isEmpty)
  if parts.isEmpty then throw .empty
  let lines ← parts.mapM parseLine
  return { id, customer, lines := lines.toArray }

def byCategory (o : Order) : HashMap Category Nat :=
  o.lines.foldl (fun m l => m.insert l.product.category (m.getD l.product.category 0 + l.subtotal)) {}

def categoryReport (o : Order) : List (String × Nat) :=
  let m := byCategory o
  [Category.food, .tool, .toy].filterMap fun c => (m.get? c).map fun v => (c.name, v)

def tagIndex (ps : List Product) : List (String × List String) :=
  let m : TreeMap String (List String) := ps.foldl (fun m p =>
    p.tags.foldl (fun m t => m.insert t (p.sku :: (m.getD t []))) m) {}
  m.toList

def receipt (o : Order) : String := Id.run do
  let mut out := s!"Order #{o.id} for {o.customer}\n"
  for l in o.lines, i in [1:o.lines.size + 1] do
    let name := l.product.name
    let pad := String.ofList (List.replicate (10 - name.length) ' ')
    out := out ++ s!"{i}. {name}{pad}x{l.qty} {l.subtotal}\n"
  let total := o.total
  if total != o.subtotal then out := out ++ s!"discount: -{o.subtotal - total}\n"
  return out ++ s!"total: {total}"

def topLines (o : Order) (n : Nat := 2) : Array String :=
  (o.lines.qsort (fun a b => a.subtotal > b.subtotal)).extract 0 n |>.map (·.product.name)

def Order.merge (a b : Order) : Order :=
  let add (ls : Array Line) (l : Line) : Array Line :=
    match ls.findIdx? (·.product.sku == l.product.sku) with
    | some i => ls.modify i fun x => { x with qty := x.qty + l.qty }
    | none => ls.push l
  { a with lines := b.lines.foldl add a.lines }

structure Stats where
  count : Nat
  mean : Float
  max : Nat
  deriving Repr

def stats (os : List Order) : Option Stats :=
  match os.map (·.total) with
  | [] => none
  | ts@(t :: rest) => some { count := ts.length, mean := ts.sum.toFloat / ts.length.toFloat, max := rest.foldl Nat.max t }

def cheapestIn (c : Category) : Option Product :=
  (catalog.filter (·.category == c)).foldl (fun b p => match b with
    | some q => if q.price ≤ p.price then some q else some p
    | none => some p) none

def compareOrders (a b : Order) : Ordering := compare a.total b.total |>.then (compare a.id b.id)

private def squeeze : List Char → List Char
  | '-' :: '-' :: rest => squeeze ('-' :: rest)
  | c :: rest => c :: squeeze rest
  | [] => []

def slug (s : String) : String :=
  let cs := squeeze (s.toList.map fun c => if c.isAlphanum then c.toLower else '-')
  String.ofList (cs.dropWhile (· == '-') |>.reverse.dropWhile (· == '-') |>.reverse)

def priceHistogram (bucket : Nat := 1000) : List (Nat × Nat) :=
  let m : TreeMap Nat Nat := catalog.foldl (fun m p => m.alter (p.price / bucket) fun v => some (v.getD 0 + 1)) {}
  m.toList

private def counter : StateM Nat Nat := modifyGet fun n => (n, n + 1)
def numberLines (ls : List String) : List String :=
  (ls.mapM (fun l => do let i ← counter; pure s!"{i}: {l}")).run' 1

def sample : Order :=
  { id := 7, customer := "ann", discount := .percent 10,
    lines := #[{ product := catalog[0]!, qty := 3 }, { product := catalog[2]! }] }

end Shop
