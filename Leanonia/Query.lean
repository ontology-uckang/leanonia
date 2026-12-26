import Leanonia.Report

namespace Leanonia

namespace Query

-- ANCHOR: query
inductive Term where
  | var (name : String)
  | node (iri : IRI)
  | lit (l : Literal)
  deriving DecidableEq, Repr

inductive Atom (S : Schema) where
  | path (subject : Term) (path : Path S.Property) (object : Term)
  | isA (subject : Term) (cls : S.Class)

def Atom.fact {S : Schema} (subject : Term) (p : S.Property) (object : Term) : Atom S :=
  .path subject (.prop p) object

def Term.vars : Term → List String
  | .var x => [x]
  | _ => []

def Term.iris : Term → List IRI
  | .node i => [i]
  | _ => []

def Atom.vars {S : Schema} : Atom S → List String
  | .path s _ o => s.vars ++ o.vars
  | .isA t _ => t.vars

def Atom.iris {S : Schema} : Atom S → List IRI
  | .path s _ o => s.iris ++ o.iris
  | .isA t _ => t.iris

end Query

structure Query (O : Ontology) where
  name : String
  context : Context O.Aspect
  select : List String
  pattern : List (Query.Atom (O.schemaOf context))
  selected : ∀ x ∈ select, x ∈ pattern.flatMap Query.Atom.vars := by decide
-- ANCHOR_END: query

namespace Query

abbrev Assignment := String → Option (Value NodeId)

def Term.value? (find : IRI → Option NodeId) (σ : Assignment) : Term → Option (Value NodeId)
  | .var x => σ x
  | .node i => (find i).map .node
  | .lit l => some (.lit l)

end Query

-- ANCHOR: sat
def Graph.Occurs {S : Schema} (g : Graph S) (v : Value NodeId) : Prop :=
  (∃ n, v = .node n ∧ g.Entity n) ∨ ∃ x p, Slot.filled v ∈ g.cells x p

def Graph.Sat {S : Schema} (g : Graph S) (find : IRI → Option NodeId)
    (σ : Query.Assignment) : Query.Atom S → Prop
  | .path s p o => ∃ v w, s.value? find σ = some v ∧ o.value? find σ = some w ∧
      g.Occurs v ∧ g.Reach p v (.filled w)
  | .isA t c => ∃ n, t.value? find σ = some (.node n) ∧ g.hasType n c = true
-- ANCHOR_END: sat

def Graph.Answers {S : Schema} (g : Graph S) (find : IRI → Option NodeId)
    (pattern : List (Query.Atom S)) (select : List String) (row : List (Value NodeId)) : Prop :=
  ∃ σ : Query.Assignment, (∀ a ∈ pattern, g.Sat find σ a) ∧ select.mapM σ = some row

def Query.Answers {O : Ontology} (q : Query O) (d : Dataset O) (row : List (Value IRI)) :
    Prop :=
  ∃ r, (d.view.get q.context).Answers d.find? q.pattern q.select r ∧
    row = r.map (Value.map d.iri)

namespace Query

abbrev Solution := List (String × Value NodeId)

def Solution.assignment (β : Solution) : Assignment := fun x => β.lookup x

def Term.bind (find : IRI → Option NodeId) (β : Solution) (t : Term) (v : Value NodeId) :
    Option Solution :=
  match t.value? find β.assignment with
  | some u => if u = v then some β else none
  | none => match t with
    | .var x => some ((x, v) :: β)
    | _ => none

def starts {S : Schema} (idx : Check.Index S) : List (Value NodeId) :=
  Util.dedup (idx.subjects.map .node ++ idx.holders.keys)

def occurs {S : Schema} (idx : Check.Index S) (v : Value NodeId) : Bool :=
  idx.holders.contains v || match v with
    | .node n => idx.cells.contains n || idx.classes.contains n
    | .lit _ => false

def ends {S : Schema} (idx : Check.Index S) (p : Path S.Property) (v : Value NodeId) :
    List (Value NodeId × Value NodeId) :=
  (idx.follow p v).filterMap fun c => c.filled?.map (v, ·)

def pairs {S : Schema} (idx : Check.Index S) (find : IRI → Option NodeId) (β : Solution)
    (s : Term) (p : Path S.Property) (o : Term) : List (Value NodeId × Value NodeId) :=
  match s.value? find β.assignment, o.value? find β.assignment with
  | some v, _ => if occurs idx v then ends idx p v else []
  | none, some w =>
    ((ends idx p.reverse w).map fun (w, v) => (v, w)).filter fun pair => occurs idx pair.1
  | none, none => (starts idx).flatMap (ends idx p)

def members {S : Schema} (idx : Check.Index S) (find : IRI → Option NodeId) (β : Solution)
    (t : Term) (c : S.Class) : List (Value NodeId) :=
  let candidates := match t.value? find β.assignment with
    | some v => [v]
    | none => idx.subjects.map .node
  candidates.filter fun
    | .node n => idx.hasType n c
    | .lit _ => false

def step {S : Schema} (idx : Check.Index S) (find : IRI → Option NodeId) (β : Solution) :
    Atom S → List Solution
  | .path s p o => (pairs idx find β s p o).filterMap fun (v, w) =>
      (s.bind find β v).bind (o.bind find · w)
  | .isA t c => (members idx find β t c).filterMap (t.bind find β)

def solve {S : Schema} (idx : Check.Index S) (find : IRI → Option NodeId) :
    List (Atom S) → Solution → List Solution
  | [], β => [β]
  | a :: rest, β => (step idx find β a).flatMap (solve idx find rest)

end Query

def Graph.rows {S : Schema} (g : Graph S) (find : IRI → Option NodeId)
    (pattern : List (Query.Atom S)) (select : List String) : List (List (Value NodeId)) :=
  (Query.solve (Check.Index.build g) find pattern []).filterMap fun β =>
    select.mapM β.assignment

def Query.finder {O : Ontology} (q : Query O) (d : Dataset O) : IRI → Option NodeId :=
  let table := (q.pattern.flatMap Query.Atom.iris).map fun i => (i, d.find? i)
  fun i => (table.lookup i).getD (d.find? i)

def Query.run {O : Ontology} (q : Query O) (d : Dataset O) : List (List (Value IRI)) :=
  Util.dedup (((d.view.get q.context).rows (q.finder d) q.pattern q.select).map
    (·.map (Value.map d.iri)))

def Util.csvQuote (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""

def Util.csvField (s : String) : String :=
  if s.any (fun ch => ch == ',' || ch == '"' || ch == '\n' || ch == '\r') then Util.csvQuote s
  else s

def Literal.csv : Literal → String
  | .string s => Util.csvQuote s
  | .langString s l => Util.csvQuote s ++ "@" ++ l
  | .boolean b => toString b
  | .integer i => toString i
  | .decimal d => toString d
  | .date d => toString d
  | .dateTime t => t.lexical
  | .quantity q => s!"{q.value} {q.unit.val}"
  | .raw lexical datatype => Util.csvQuote lexical ++ "^^" ++ datatype.val
  | l@(.rawQuantity _ _) => Util.csvQuote l.show

def Value.csv : Value IRI → String
  | .node i => Util.csvField i.val
  | .lit l => l.csv

def Query.line (row : List (Value IRI)) : String := ",".intercalate (row.map Value.csv)

def Query.lines {O : Ontology} (q : Query O) (d : Dataset O) : List String :=
  (Util.dedup ((q.run d).map Query.line)).mergeSort fun a b => compare a b != .gt

def Query.csv {O : Ontology} (q : Query O) (d : Dataset O) : String :=
  "\n".intercalate (",".intercalate (q.select.map Util.csvField) :: q.lines d) ++ "\n"

def Query.Term.show : Query.Term → String
  | .var x => "?" ++ x
  | .node i => "<" ++ i.val ++ ">"
  | .lit l => l.show

def Query.Atom.show (S : Schema) : Query.Atom S → String
  | .path s p o => s!"{s.show} {Path.show S p} {o.show}"
  | .isA t c => s!"{t.show} a {S.className c}"

def Query.Atom.isPath {S : Schema} : Query.Atom S → Bool
  | .path _ (.prop _) _ => false
  | .path _ _ _ => true
  | .isA _ _ => false

def Query.show {O : Ontology} (q : Query O) : String :=
  " . ".intercalate (q.pattern.map (Query.Atom.show (O.schemaOf q.context)))

def Query.kind {O : Ontology} (q : Query O) : String :=
  if q.pattern.any Query.Atom.isPath then "path" else "pattern"

end Leanonia
