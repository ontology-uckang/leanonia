import Leanonia.Schema

namespace Leanonia

inductive Context (A : Type) where
  | base
  | aspect (a : A)
  deriving DecidableEq, Repr

-- ANCHOR: binding
structure Binding (B : Schema) (A : Type) (schema : A → Schema) where
  left : A
  leftClass : (schema left).Class
  right : A
  rightClass : (schema right).Class
  when : Condition B.Class B.Property := .always
-- ANCHOR_END: binding

def Binding.name {B : Schema} {A : Type} {schema : A → Schema} (b : Binding B A schema) :
    String :=
  s!"binding({(schema b.left).className b.leftClass} ~ {(schema b.right).className b.rightClass})"

-- ANCHOR: ontology
structure Ontology where
  name : String
  base : Schema
  Aspect : Type
  [aspectEq : DecidableEq Aspect]
  aspects : List Aspect
  aspects_complete : ∀ a : Aspect, a ∈ aspects := by intro a; cases a <;> decide
  schema : Aspect → Schema
  graphIri : Aspect → IRI
  bindings : List (Binding base Aspect schema) := []
  prefixes : List (String × String) := []
-- ANCHOR_END: ontology

attribute [instance] Ontology.aspectEq

abbrev Ontology.single (name : String) (base : Schema)
    (prefixes : List (String × String) := []) : Ontology where
  name := name
  base := base
  Aspect := Empty
  aspects := []
  schema := fun a => nomatch a
  graphIri := fun a => nomatch a
  prefixes := prefixes

namespace Ontology
variable (O : Ontology)

@[reducible] def schemaOf : Context O.Aspect → Schema
  | .base => O.base
  | .aspect a => O.schema a

def contexts : List (Context O.Aspect) := .base :: O.aspects.map .aspect

def contextName (c : Context O.Aspect) : String := (O.schemaOf c).name

def vocabulary : List (String × String × IRI) :=
  O.contexts.flatMap fun c =>
    let S := O.schemaOf c
    S.classes.map (fun k => (O.contextName c, "class", S.classIri k)) ++
    S.properties.map (fun p => (O.contextName c, "property", S.propertyIri p))

def problems : List String :=
  (O.contexts.flatMap fun c => (O.schemaOf c).problems.map (s!"{O.contextName c}: {·}")) ++
  (Util.duplicates (O.contexts.map O.contextName)).map (s!"duplicate context name {·}") ++
  (Util.duplicates (O.contexts.map (O.schemaOf · |>.shapeNamespace))).map
    (s!"duplicate shape namespace {·}") ++
  (Util.duplicates (O.aspects.map O.graphIri)).map (s!"duplicate graph IRI {·}") ++
  (Util.duplicates (O.bindings.map Binding.name)).map (s!"duplicate binding {·}")

end Ontology

end Leanonia
