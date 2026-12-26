import Leanonia.Schema

namespace Leanonia

-- ANCHOR: extension
structure Extension (B : Schema) where
  Class : Type
  Property : Type
  [classEq : DecidableEq Class]
  [propertyEq : DecidableEq Property]
  classes : List Class
  properties : List Property
  classes_complete : ∀ c : Class, c ∈ classes := by
    intro c; cases c <;> (set_option maxRecDepth 100000 in decide)
  properties_complete : ∀ p : Property, p ∈ properties := by
    intro p; cases p <;> (set_option maxRecDepth 100000 in decide)
  classIri : Class → IRI
  propertyIri : Property → IRI
  className : Class → String := fun c => (classIri c).localName
  propertyName : Property → String := fun p => (propertyIri p).localName
  parents : Class → List (B.Class ⊕ Class) := fun _ => []
  range : Property → Range (B.Class ⊕ Class)
  slots : B.Class ⊕ Class → List Property := fun _ => []
  rules : List (Rule (B.Class ⊕ Class) (B.Property ⊕ Property)) := []
  defs : List (Definition (B.Class ⊕ Class) (B.Property ⊕ Property)) := []
-- ANCHOR_END: extension

attribute [instance] Extension.classEq Extension.propertyEq

theorem mem_sum {α β : Type} {xs : List α} {ys : List β} (hx : ∀ a, a ∈ xs) (hy : ∀ b, b ∈ ys) :
    ∀ s : α ⊕ β, s ∈ xs.map .inl ++ ys.map .inr
  | .inl a => List.mem_append_left _ (List.mem_map_of_mem (hx a))
  | .inr b => List.mem_append_right _ (List.mem_map_of_mem (hy b))

@[reducible] def Extension.also {B : Schema} (X Y : Extension B) : Extension B where
  Class := X.Class ⊕ Y.Class
  Property := X.Property ⊕ Y.Property
  classes := X.classes.map .inl ++ Y.classes.map .inr
  properties := X.properties.map .inl ++ Y.properties.map .inr
  classes_complete := mem_sum X.classes_complete Y.classes_complete
  properties_complete := mem_sum X.properties_complete Y.properties_complete
  classIri
    | .inl c => X.classIri c
    | .inr c => Y.classIri c
  propertyIri
    | .inl p => X.propertyIri p
    | .inr p => Y.propertyIri p
  className
    | .inl c => X.className c
    | .inr c => Y.className c
  propertyName
    | .inl p => X.propertyName p
    | .inr p => Y.propertyName p
  parents
    | .inl c => (X.parents c).map (Sum.map id .inl)
    | .inr c => (Y.parents c).map (Sum.map id .inr)
  range
    | .inl p => (X.range p).map (Sum.map id .inl)
    | .inr p => (Y.range p).map (Sum.map id .inr)
  slots
    | .inl b => (X.slots (.inl b)).map .inl ++ (Y.slots (.inl b)).map .inr
    | .inr (.inl c) => (X.slots (.inr c)).map .inl
    | .inr (.inr c) => (Y.slots (.inr c)).map .inr
  rules := X.rules.map (Rule.map (Sum.map id .inl) (Sum.map id .inl)) ++
    Y.rules.map (Rule.map (Sum.map id .inr) (Sum.map id .inr))
  defs := X.defs.map (Definition.map (Sum.map id .inl) (Sum.map id .inl)) ++
    Y.defs.map (Definition.map (Sum.map id .inr) (Sum.map id .inr))

-- ANCHOR: extend
@[reducible] def Schema.extend (B : Schema) (X : Extension B) : Schema where
  name := B.name
  shapeNamespace := B.shapeNamespace
  Class := B.Class ⊕ X.Class
  Property := B.Property ⊕ X.Property
  classes := B.classes.map .inl ++ X.classes.map .inr
  properties := B.properties.map .inl ++ X.properties.map .inr
  classes_complete := mem_sum B.classes_complete X.classes_complete
  properties_complete := mem_sum B.properties_complete X.properties_complete
  classIri
    | .inl c => B.classIri c
    | .inr c => X.classIri c
  propertyIri
    | .inl p => B.propertyIri p
    | .inr p => X.propertyIri p
  className
    | .inl c => B.className c
    | .inr c => X.className c
  propertyName
    | .inl p => B.propertyName p
    | .inr p => X.propertyName p
  parents
    | .inl c => (B.parents c).map .inl
    | .inr c => X.parents c
  range
    | .inl p => (B.range p).map .inl
    | .inr p => X.range p
  slots c := (match c with
    | .inl c => (B.slots c).map .inl
    | .inr _ => []) ++ (X.slots c).map .inr
  rules := B.rules.map (Rule.map .inl .inl) ++ X.rules
  defs := B.defs.map (Definition.map .inl .inl) ++ X.defs
-- ANCHOR_END: extend

end Leanonia
