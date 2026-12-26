import Leanonia.Rule

namespace Leanonia

-- ANCHOR: schema
structure Schema where
  name : String
  shapeNamespace : String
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
  parents : Class → List Class := fun _ => []
  range : Property → Range Class
  slots : Class → List Property := fun _ => []
  rules : List (Rule Class Property) := []
  defs : List (Definition Class Property) := []
-- ANCHOR_END: schema

attribute [instance] Schema.classEq Schema.propertyEq

namespace Util

def duplicates {α : Type} [DecidableEq α] (xs : List α) : List α :=
  (xs.filter (fun x => xs.count x > 1)).eraseDups

def isFragmentSafe (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun ch =>
    ch.isAlphanum || (ch.val ≥ 128 && !ch.isWhitespace) || ['-', '.', '_', '(', ')'].contains ch

end Util

mutual

def ValueTest.listed {C P : Type} : ValueTest C P → List (Value IRI)
  | .oneOf values => values
  | .not t => t.listed
  | .and a b | .or a b => a.listed ++ b.listed
  | .property _ t => t.listed
  | _ => []

def Test.listed {C P : Type} : Test C P → List (Value IRI)
  | .each t | .minCountOf _ t | .maxCountOf _ t => t.listed
  | .not t => t.listed
  | _ => []

end

def Test.valueTests {C P : Type} : Test C P → List (ValueTest C P)
  | .each t | .minCountOf _ t | .maxCountOf _ t => [t]
  | .not t => t.valueTests
  | _ => []

def Test.others {C P : Type} : Test C P → List P
  | .equals p | .disjoint p | .lessThan p | .lessThanOrEquals p => [p]
  | .not t => t.others
  | _ => []

def Condition.listed {C P : Type} : Condition C P → List (Value IRI)
  | .some _ t => t.listed
  | .not c => c.listed
  | .and a b | .or a b => a.listed ++ b.listed
  | _ => []

def Rule.listed {C P : Type} (r : Rule C P) : List (Value IRI) := r.test.listed ++ r.when.listed

def Condition.pathTests {C P : Type} : Condition C P → List (Path P × ValueTest C P)
  | .some path t => [(path, t)]
  | .not c => c.pathTests
  | .and a b | .or a b => a.pathTests ++ b.pathTests
  | _ => []

def Rule.pathTests {C P : Type} (r : Rule C P) : List (Path P × ValueTest C P) :=
  r.test.valueTests.map (r.path, ·) ++ r.when.pathTests

def ValueTest.measures {C P : Type} : ValueTest C P → Bool
  | .minLength _ | .maxLength _ | .pattern _ _ _ => true
  | .not t => t.measures
  | .and a b | .or a b => a.measures || b.measures
  | _ => false

def Value.isQuantity : Value IRI → Bool
  | .lit (.quantity _) | .lit (.rawQuantity _ _) => true
  | _ => false

namespace Schema
variable (S : Schema)

def supers (c : S.Class) : List S.Class :=
  Nat.repeat (fun acc => acc ++ ((acc.flatMap S.parents).filter (· ∉ acc)).eraseDups)
    S.classes.length [c]

def isSubclass (c d : S.Class) : Bool := (S.supers c).contains d

-- ANCHOR: derived-rules
def derivedRules : List (Rule S.Class S.Property) :=
  S.properties.flatMap fun p =>
    let l := S.propertyName p
    let declaring := S.classes.filter (fun c => p ∈ S.slots c)
    let slot : List (Rule S.Class S.Property) :=
      if declaring.isEmpty then []
      else [{ name := s!"slot({l})", target := .classes declaring, path := .prop p,
              test := .stated }]
    let unit : List (Rule S.Class S.Property) :=
      match S.range p with
      | .quantity units =>
        [{ name := s!"unit({l})", target := .subjectsOf p, path := .prop p,
           test := .each (.unitIn units) }]
      | _ => []
    slot ++
    [{ name := s!"consistent({l})", target := .subjectsOf p, path := .prop p, test := .consistent },
     { name := s!"range({l})", target := .subjectsOf p, path := .prop p,
       test := .each (.fits (S.range p)) }] ++
    unit
-- ANCHOR_END: derived-rules

def allRules : List (Rule S.Class S.Property) := S.derivedRules ++ S.rules

def classOfIri? (i : IRI) : Option S.Class := S.classes.find? (S.classIri · == i)
def propertyOfIri? (i : IRI) : Option S.Property := S.properties.find? (S.propertyIri · == i)

def problems : List String :=
  (Util.duplicates (S.classes.map S.classIri)).map (s!"duplicate class IRI {·}") ++
  (Util.duplicates (S.properties.map S.propertyIri)).map (s!"duplicate property IRI {·}") ++
  ((S.classes.map S.className ++ S.properties.map S.propertyName).filter
      (! Util.isFragmentSafe ·)).map (s!"name is empty or not IRI-safe: {·}") ++
  (Util.duplicates (S.classes.map S.className)).map (s!"duplicate class name {·}") ++
  (Util.duplicates (S.properties.map S.propertyName)).map (s!"duplicate property name {·}") ++
  (Util.duplicates (S.allRules.map Rule.name)).map (s!"duplicate rule name {·}") ++
  ((S.allRules.map Rule.name).filter (! Util.isFragmentSafe ·)).map
    (s!"rule name is not IRI-safe: {·}") ++
  (S.properties.filter (fun p => match S.range p with
      | .quantity [] => true
      | _ => false)).map (s!"no units declared for {S.propertyIri ·}") ++
  (S.allRules.filter fun r => r.listed.any Value.isQuantity).map fun r =>
    s!"rule {r.name}: oneOf lists a quantity, which RDF writes as a value node"

end Schema

end Leanonia
