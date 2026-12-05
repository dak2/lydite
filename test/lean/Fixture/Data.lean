import Fixture.Basic

namespace Fixture

inductive Color where
  | red | green | blue

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red

def Color.code : Color → Nat
  | .red => 1
  | .green => 20
  | .blue => 300

structure Point where
  x : Nat
  y : Nat

def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩
def Point.norm1 (p : Point) : Nat := p.x + p.y
def Point.scale (k : Nat) (p : Point) : Point := { p with x := k * p.x, y := k * p.y }
def points (n : Nat) : List Point := (List.range n).map fun i => ⟨i, i * i⟩

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | dot

def Shape.area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h
  | .dot => 0

def Shape.grow : Shape → Shape
  | .circle r => .circle (r + 1)
  | .rect w h => .rect (w + 1) (h + 1)
  | .dot => .circle 1

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

def Tree.insert (t : Tree) (x : Nat) : Tree :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (l.insert x) v r else .node l v (r.insert x)

def Tree.toList : Tree → List Nat
  | .leaf => []
  | .node l v r => l.toList ++ [v] ++ r.toList

def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def treeOf (xs : List Nat) : Tree := xs.foldl Tree.insert .leaf
def sortList (xs : List Nat) : List Nat := (treeOf xs).toList

end Fixture
