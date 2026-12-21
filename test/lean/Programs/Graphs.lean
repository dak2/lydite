import Std

namespace Programs.Graphs

structure Edge where
  dst : Nat
  cost : Nat := 1
  deriving BEq, Repr

abbrev Network := Array (Array Edge)

structure Entry where
  distance : Nat
  vertex : Nat
  deriving Ord, BEq, Inhabited, Repr

private def insertHeap (heap : Array Entry) (e : Entry) : Array Entry := Id.run do
  let mut a := heap.push e
  let mut i := heap.size
  while i > 0 do
    let p := (i - 1) / 2
    if compare a[i]! a[p]! != .lt then break
    a := a.swapIfInBounds i p
    i := p
  return a

private def popHeap (heap : Array Entry) : Array Entry := Id.run do
  let mut a := (heap.swapIfInBounds 0 (heap.size - 1)).pop
  let mut i := 0
  while 2*i + 1 < a.size do
    let l := 2*i + 1
    let r := l + 1
    let j := if r < a.size && compare a[r]! a[l]! == .lt then r else l
    if compare a[j]! a[i]! != .lt then break
    a := a.swapIfInBounds i j
    i := j
  return a

def shortest (g : Network) (src : Nat := 0) : Except String (Array (Option Nat)) := do
  if src >= g.size then throw "bad source"
  for row in g do
    for e in row do
      if e.dst >= g.size then throw "bad edge"
  let mut dist := (Array.replicate g.size (none : Option Nat)).set! src (some 0)
  let mut heap : Array Entry := #[⟨0, src⟩]
  while !heap.isEmpty do
    let ⟨d, u⟩ := heap[0]!
    heap := popHeap heap
    if dist[u]! != some d then continue
    for e in g[u]! do
      let next := d + e.cost
      if let some old := dist[e.dst]! then
        if old <= next then continue
      dist := dist.set! e.dst (some next)
      heap := insertHeap heap ⟨next, e.dst⟩
  return dist

def topo (g : Network) : Except String (Array Nat) := do
  let mut degree := Array.replicate g.size 0
  for row in g do
    for e in row do
      if e.dst >= g.size then throw "bad edge"
      degree := degree.modify e.dst (· + 1)
  let mut queue := (Array.range g.size).filter fun i => degree[i]! == 0
  let mut head := 0
  while head < queue.size do
    for e in g[queue[head]!]! do
      degree := degree.modify e.dst (· - 1)
      if degree[e.dst]! == 0 then queue := queue.push e.dst
    head := head + 1
  if head != g.size then throw "cycle"
  return queue

def report (n : Nat) : String := Id.run do
  let mut g : Network := Array.replicate n #[]
  for i in [1:n] do
    g := g.modify 0 (·.push ⟨i, 3*n-i⟩)
    g := g.modify (i-1) (·.push ⟨i, i%3⟩)
  let ring := g.modify (n-1) (·.push ⟨0, 0⟩)
  let order := match topo g with
    | .ok xs => toString (xs == Array.range n)
    | .error e => e
  let cycle := match topo ring with
    | .ok _ => "acyclic"
    | .error e => e
  let bad : Network := #[#[⟨1, 0⟩]]
  return s!"dist={summary ring} topo={order}/{cycle} isolated={summary #[#[], #[]]} invalid={summary bad}"
where
  summary (g : Network) : String :=
    match shortest g with
    | .error e => e
    | .ok ds =>
      let reached := ds.toList.filterMap id
      s!"{reached.length}/{reached.sum}"

end Programs.Graphs
