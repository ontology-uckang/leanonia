import Leanonia.Dataset

namespace Leanonia

abbrev Args := List (String × Value IRI)

def Args.value (args : Args) (name : String) : Except String (Value IRI) :=
  match args.lookup name with
  | some v => .ok v
  | none => .error s!"missing argument {name}"

def Args.iri (args : Args) (name : String) : Except String IRI := do
  match ← args.value name with
  | .node i => pure i
  | .lit _ => throw s!"argument {name} is not an IRI"

def Args.date (args : Args) (name : String) : Except String Date := do
  match ← args.value name with
  | .lit (.date d) => pure d
  | _ => throw s!"argument {name} is not a date"

structure Action (O : Ontology) where
  name : String
  params : List (String × Range O.base.Class) := []
  run : Dataset O → Args → Except String (Records O)

end Leanonia
