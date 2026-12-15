import Leanonia.Ontology

namespace Leanonia

inductive Stmt (S : Schema) where
  | slot (p : S.Property) (s : Slot IRI ((S.range p).El IRI))
  | raw (p : S.Property) (s : Slot IRI (Value IRI))

inductive Entry (S : Schema) where
  | node (subject : IRI) (types : List S.Class) (stmts : List (Stmt S))
  | accepts (void : IRI) (classes : List S.Class)

structure Event (Ref : Type) where
  id : Ref
  fills : List (Ref × Value Ref) := []
  begins : List Ref := []
  ends : List Ref := []

inductive Status where
  | committed
  | aborted
  deriving DecidableEq, Repr

structure Records (O : Ontology) where
  base : List (Entry O.base) := []
  aspects : (a : O.Aspect) → List (Entry (O.schema a)) := fun _ => []
  events : List (Event IRI) := []
  statuses : List (IRI × Status) := []

def has {S : Schema} (p : S.Property) (x : (S.range p).El IRI) : Stmt S := .slot p (.filled x)
def unknown {S : Schema} (p : S.Property) : Stmt S := .slot p (.unknown none)
def absent {S : Schema} (p : S.Property) : Stmt S := .slot p .absent
def void {S : Schema} (p : S.Property) (v : IRI) : Stmt S := .slot p (.void v)
def node {S : Schema} (subject : IRI) (types : List S.Class) (stmts : List (Stmt S) := []) :
    Entry S :=
  .node subject types stmts
def accepts {S : Schema} (v : IRI) (classes : List S.Class) : Entry S := .accepts v classes

def Stmt.iris {S : Schema} : Stmt S → List IRI
  | .slot p s => s.refs ((S.range p).refs)
  | .raw _ s => s.refs Value.refs

def Entry.iris {S : Schema} : Entry S → List IRI
  | .node s _ stmts => s :: stmts.flatMap Stmt.iris
  | .accepts v _ => [v]

def Event.map {A B : Type} (f : A → B) (ev : Event A) : Event B :=
  { id := f ev.id, fills := ev.fills.map (fun (v, x) => (f v, x.map f)),
    begins := ev.begins.map f, ends := ev.ends.map f }

def Event.iris (ev : Event IRI) : List IRI :=
  ev.id :: ev.fills.flatMap (fun (v, x) => v :: x.refs) ++ ev.begins ++ ev.ends

def Records.iris {O : Ontology} (r : Records O) : List IRI :=
  r.base.flatMap Entry.iris ++ O.aspects.flatMap (fun a => (r.aspects a).flatMap Entry.iris) ++
  r.events.flatMap Event.iris ++ r.statuses.map (·.1)

end Leanonia
