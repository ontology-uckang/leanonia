import M9Sketch

open Leanonia M9

namespace Bench

abbrev O := PlantM9.ontology
abbrev S := PlantM9.Base.schema

def e (i : Nat) : IRI := Plant.ex s!"e{i}"
def a (i : Nat) : IRI := Plant.ex s!"a{i}"

def equipment (i : Nat) (parent : Option Nat) : Entry S :=
  node (e i) [.equipment]
    ([has (S := S) .label s!"E{i}"] ++ (parent.map fun k => has (S := S) .partOf (e k)).toList)

def anomaly (equipments i : Nat) : Entry S :=
  node (a i) [.anomaly]
    [has .onEquipment (e (i * 7919 % equipments)), has .temperature ⟨⟨i % 1000, 1⟩, Plant.degC⟩]

def loops (equipments anomalies size : Nat) : Records O :=
  { base := (List.range equipments).map (fun i => equipment i (some (i - i % size + (i + 1) % size)))
      ++ (List.range anomalies).map (anomaly equipments) }

def chain (n : Nat) : Records O :=
  { base := (List.range n).map fun i => equipment i (if i + 1 < n then some (i + 1) else none) }

def ring (n : Nat) : Records O :=
  { base := (List.range n).map fun i => equipment i (some ((i + 1) % n)) }

def query (select : List String) (pattern : List (M9.Query.Atom S))
    (h : ∀ x ∈ select, x ∈ pattern.flatMap M9.Query.Atom.vars := by decide) : M9.Query O :=
  { name := "bench", context := .base, select, pattern, selected := h }

def join2 : M9.Query O := query ["a", "e", "l"]
  [.fact (.var "a") .onEquipment (.var "e"), .fact (.var "e") .label (.var "l")]

def allPairs : M9.Query O :=
  query ["x", "y"] [.path (.var "x") (.plus (.prop .partOf)) (.var "y")]

def fromStart : M9.Query O :=
  query ["y"] [.path (.node (e 0)) (.plus (.prop .partOf)) (.var "y")]

def toStart : M9.Query O :=
  query ["x"] [.path (.var "x") (.plus (.prop .partOf)) (.node (e 0))]

def rowArray (g : Graph S) (p : S.Property) : Array (NodeId × Cell) :=
  ((g.facts.filter (·.prop == p)).map fun f => (f.subject, f.slot.map id (S.range f.prop).encode)).toArray

def naiveJoin (left right : Array (NodeId × Cell)) : Array (List (Value NodeId)) := Id.run do
  let mut out := #[]
  for (x, c) in left do
    match c with
    | .filled (.node y) =>
      for (y', d) in right do
        if y == y' then
          match d with
          | .filled l => out := out.push [.node x, .node y, l]
          | _ => pure ()
    | _ => pure ()
  return out

def naiveReach (rows : Array (NodeId × Cell)) (s : NodeId) : Array NodeId := Id.run do
  let mut seen : Std.HashSet NodeId := {}
  let mut out := #[]
  let mut frontier := #[s]
  while !frontier.isEmpty do
    let mut next := #[]
    for x in frontier do
      for (x', c) in rows do
        if x == x' then
          match c with
          | .filled (.node y) =>
            if !seen.contains y then
              seen := seen.insert y
              next := next.push y
              out := out.push y
          | _ => pure ()
    frontier := next
  return out

def naivePairs (rows : Array (NodeId × Cell)) : Array (List (Value NodeId)) :=
  (Util.dedup (rows.toList.map (·.1))).toArray.flatMap fun s =>
    (naiveReach rows s).map fun y => [.node s, .node y]

def naiveTo (rows : Array (NodeId × Cell)) (t : NodeId) : Array (List (Value NodeId)) :=
  (Util.dedup (rows.toList.map (·.1))).toArray.filterMap fun s =>
    if (naiveReach rows s).contains t then some [.node s] else none

@[noinline] def pick {α : Type} (x : α) (run : Nat) : α := if run == 1000000 then x else x

def ms (ns : Nat) : String :=
  let tenths := (ns + 50000) / 100000
  s!"{tenths / 10}.{tenths % 10}"

def us (ns : Nat) : String :=
  let tenths := (ns + 50) / 100
  s!"{tenths / 10}.{tenths % 10}"

def median (xs : Array Nat) : Nat := (xs.qsort (· < ·))[xs.size / 2]!

def spread (fmt : Nat → String) (xs : Array Nat) : String :=
  let s := xs.qsort (· < ·)
  s!"{fmt s[0]!}..{fmt s[s.size - 1]!}"

def timed {α : Type} (work : Nat → α) (run : Nat) : IO (Nat × α) := do
  let t0 ← IO.monoNanosNow
  let r := work run
  let t1 ← IO.monoNanosNow
  return (t1 - t0, r)

def one {α : Type} (label : String) (runs : Nat) (size : α → Nat) (work : Nat → α) : IO Unit := do
  let mut ts := #[]
  let mut k := 0
  for i in [0:runs] do
    let (t, r) ← timed work i
    ts := ts.push t
    k := size r
  IO.println s!"{label}: median {ms (median ts)} ms, range {spread ms ts} ms, {runs} runs, {k} rows"

def pair (label : String) (runs : Nat) (indexed : Nat → List (List (Value NodeId)))
    (naive : Nat → Array (List (Value NodeId))) : IO Unit := do
  let mut ti := #[]
  let mut tn := #[]
  let mut ri := []
  let mut rn := #[]
  for i in [0:runs] do
    let (t, r) ← timed indexed i
    ti := ti.push t
    ri := r
    let (t, r) ← timed naive i
    tn := tn.push t
    rn := r
  let set : Std.HashSet (List (Value NodeId)) := Std.HashSet.ofList rn.toList
  let agree := ri.length == set.size && rn.size == set.size && ri.all set.contains
  IO.println s!"{label} indexed: median {ms (median ti)} ms, range {spread ms ti} ms, {ri.length} rows"
  IO.println s!"{label} naive: median {ms (median tn)} ms, range {spread ms tn} ms, {rn.size} rows"
  IO.println s!"{label} row sets equal: {agree}"

def rowsOf (q : M9.Query O) (d : Dataset O) (g : Graph (O.schemaOf q.context)) :
    List (List (Value NodeId)) :=
  g.rows (q.finder d) q.pattern q.select

def perCall {O : Ontology} (label : String) (runs reps : Nat) (q : M9.Query O) (d : Dataset O) :
    IO Unit := do
  let mut ts := #[]
  let mut bytes := 0
  for i in [0:runs] do
    let t0 ← IO.monoNanosNow
    let mut acc := 0
    for j in [0:reps] do
      acc := acc + (q.csv (pick d (i * reps + j))).utf8ByteSize
    let t1 ← IO.monoNanosNow
    ts := ts.push ((t1 - t0) / reps)
    bytes := acc / reps
  IO.println
    s!"{label}: median {us (median ts)} us per call, range {spread us ts} us, {runs} runs of {reps} calls, {bytes} CSV bytes"

def examples {O : Ontology} (name : String) (runs : Nat) (app : M9.App O) : IO Unit := do
  let d := app.data.build
  for (q, k) in app.queries.zipIdx do
    perCall s!"{name} {k + 1} {q.name}" runs 200 q d

def loopsPart (runs : Nat) : IO Unit := do
  let d := (loops 10000 40000 5).build
  IO.println s!"loops: {d.names.size} entities, {d.view.base.facts.length} base facts"
  one "loops view" runs (·.facts.length) fun i => (pick d i).view.base
  let g := d.view.base
  one "loops index build" runs (·.subjects.length) fun i => Check.Index.build (pick g i)
  let onEq := rowArray g .onEquipment
  let labels := rowArray g .label
  let partOf := rowArray g .partOf
  pair "join ?a onEquipment ?e . ?e label ?l" runs
    (fun i => rowsOf join2 d (pick g i)) (fun i => naiveJoin (pick onEq i) labels)
  one "join run (view, index, solve, IRIs, dedup)" runs List.length fun i => join2.run (pick d i)
  one "join CSV text" runs String.length fun i => join2.csv (pick d i)
  pair "?x partOf+ ?y on rings of 5" runs
    (fun i => rowsOf allPairs d (pick g i)) (fun i => naivePairs (pick partOf i))
  one "?x partOf+ ?y CSV text" runs String.length fun i => allPairs.csv (pick d i)

def chainPart (runs n : Nat) : IO Unit := do
  let d := (chain n).build
  let g := d.view.base
  let rows := rowArray g .partOf
  let some s := d.find? (e 0) | throw (.userError "no e0")
  pair s!"<e0> partOf+ ?y on a chain of {n}" runs
    (fun i => rowsOf fromStart d (pick g i))
    (fun i => (naiveReach (pick rows i) s).toList.toArray.map fun y => [.node y])

def ringPart (runs n : Nat) : IO Unit := do
  let d := (ring n).build
  let g := d.view.base
  let rows := rowArray g .partOf
  let some s := d.find? (e 0) | throw (.userError "no e0")
  pair s!"<e0> partOf+ ?y on a ring of {n}" runs
    (fun i => rowsOf fromStart d (pick g i))
    (fun i => (naiveReach (pick rows i) s).map fun y => [.node y])
  one s!"?x partOf+ <e0> on a ring of {n}" runs List.length fun i => rowsOf toStart d (pick g i)

def freeChainPart (runs : Nat) (sizes : List Nat) (naiveUpTo : Nat) : IO Unit := do
  for n in sizes do
    let d := (chain n).build
    let g := d.view.base
    if n ≤ naiveUpTo then
      let rows := rowArray g .partOf
      pair s!"?x partOf+ ?y on a chain of {n}" runs
        (fun i => rowsOf allPairs d (pick g i)) (fun i => naivePairs (pick rows i))
    else
      one s!"?x partOf+ ?y on a chain of {n} indexed" runs List.length
        fun i => rowsOf allPairs d (pick g i)

def main (args : List String) : IO UInt32 := do
  let runs := 5
  let part := args.headD "all"
  if part == "examples" || part == "all" then
    examples "library" runs Library.queryApp
    examples "plant" runs PlantM9.app
    examples "caffeine" runs Caffeine.queryApp
  if part == "loops" || part == "all" then loopsPart runs
  if part == "chain" || part == "all" then chainPart runs 50000
  if part == "ring" || part == "all" then ringPart runs 50000
  if part == "free" || part == "all" then freeChainPart runs [1000, 2000, 4000] 1000
  return 0

end Bench

def main (args : List String) : IO UInt32 := Bench.main args
