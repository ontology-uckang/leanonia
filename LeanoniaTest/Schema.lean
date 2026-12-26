import Leanonia

namespace LeanoniaTest.Schema
open Leanonia

def ex (s : String) : IRI := ⟨"http://example.org/test#" ++ s⟩
def degC : IRI := ⟨"http://qudt.org/vocab/unit/DEG_C"⟩

inductive Class where
  | device | sensor | reading
  deriving DecidableEq, Repr

inductive Property where
  | label | partOf | temperature | count
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/test/shapes#"
  Class := Class
  Property := Property
  classes := [.device, .sensor, .reading]
  properties := [.label, .partOf, .temperature, .count]
  classIri
    | .device => ex "Device"
    | .sensor => ex "Sensor"
    | .reading => ex "Reading"
  propertyIri
    | .label => ex "label"
    | .partOf => ex "partOf"
    | .temperature => ex "temperature"
    | .count => ex "count"
  parents
    | .sensor => [.device]
    | _ => []
  range
    | .label => .string
    | .partOf => .entity .device
    | .temperature => .quantity [degC]
    | .count => .integer
  slots
    | .device => [.label]
    | .sensor => [.label, .partOf]
    | .reading => [.temperature]
  rules := [
    { name := "count-nonnegative", target := .classes [.reading], path := .prop .count,
      test := .each (.atLeast (.integer 0)) } ]

#guard schema.problems == []
#guard schema.derivedRules.map Rule.name == [
  "slot(label)", "consistent(label)", "range(label)",
  "slot(partOf)", "consistent(partOf)", "range(partOf)",
  "slot(temperature)", "consistent(temperature)", "range(temperature)", "unit(temperature)",
  "consistent(count)", "range(count)"]
#guard match schema.derivedRules with
  | { target := .classes cs, test := .stated, .. } :: _ => cs == [.device, .sensor]
  | _ => false
#guard (schema.allRules.map Rule.name).getLast? == some "count-nonnegative"
#guard schema.allRules.length == 13

#guard schema.supers .sensor == [.sensor, .device]
#guard schema.isSubclass .sensor .device
#guard !schema.isSubclass .device .sensor
#guard schema.isSubclass .reading .reading
#guard schema.classOfIri? (ex "Sensor") == some .sensor
#guard schema.propertyOfIri? (ex "Sensor") == none

namespace Broken

inductive Class where
  | alpha | alphaCopy | thing | otherThing | blank | colon
  deriving DecidableEq, Repr

inductive Property where
  | size | sizeCopy | mass
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "broken"
  shapeNamespace := "http://example.org/test/broken/shapes#"
  Class := Class
  Property := Property
  classes := [.alpha, .alphaCopy, .thing, .otherThing, .blank, .colon]
  properties := [.size, .sizeCopy, .mass]
  classIri
    | .alpha | .alphaCopy => ex "Alpha"
    | .thing => ⟨"http://example.org/a#Thing"⟩
    | .otherThing => ⟨"http://example.org/b/Thing"⟩
    | .blank => ⟨"http://example.org/test#"⟩
    | .colon => ex "Bad:Name"
  propertyIri
    | .size | .sizeCopy => ex "size"
    | .mass => ex "mass"
  range
    | .size | .sizeCopy => .decimal
    | .mass => .quantity []
  rules := [
    { name := "range(mass)", target := .classes [.alpha], path := .prop .mass,
      test := .minCount 1 },
    { name := "not safe", target := .classes [.alpha], path := .prop .size,
      test := .minCount 1 } ]

end Broken

#guard Broken.schema.problems == [
  "duplicate class IRI http://example.org/test#Alpha",
  "duplicate property IRI http://example.org/test#size",
  "name is empty or not IRI-safe: ",
  "name is empty or not IRI-safe: Bad:Name",
  "duplicate class name Alpha",
  "duplicate class name Thing",
  "duplicate property name size",
  "duplicate rule name consistent(size)",
  "duplicate rule name range(size)",
  "duplicate rule name range(mass)",
  "rule name is not IRI-safe: not safe",
  "no units declared for http://example.org/test#mass"]

namespace Cyclic

inductive Class where
  | a | b | c | d
  deriving DecidableEq, Repr

inductive Property where
  | p
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "cyclic"
  shapeNamespace := "http://example.org/test/cyclic/shapes#"
  Class := Class
  Property := Property
  classes := [.a, .b, .c, .d]
  properties := [.p]
  classIri
    | .a => ex "A"
    | .b => ex "B"
    | .c => ex "C"
    | .d => ex "D"
  propertyIri | .p => ex "p"
  parents
    | .a => [.b]
    | .b => [.c]
    | .c => [.a]
    | .d => [.a]
  range | .p => .string

end Cyclic

#guard Cyclic.schema.supers .a == [.a, .b, .c]
#guard Cyclic.schema.supers .d == [.d, .a, .b, .c]
#guard Cyclic.schema.isSubclass .c .b
#guard !Cyclic.schema.isSubclass .a .d

namespace Compose

inductive CoreClass where
  | sample
  deriving DecidableEq, Repr

inductive CoreProperty where
  | mass | label
  deriving DecidableEq, Repr

abbrev core : Schema where
  name := "compose"
  shapeNamespace := "http://example.org/test/compose/shapes#"
  Class := CoreClass
  Property := CoreProperty
  classes := [.sample]
  properties := [.mass, .label]
  classIri
    | .sample => ex "Sample"
  propertyIri
    | .mass => ex "mass"
    | .label => ex "label"
  range
    | .mass => .quantity [ex "KiloGM"]
    | .label => .string
  rules := [{ name := "labelled", target := .classes [.sample], path := .prop .label,
              test := .minCount 1 }]

inductive TabletClass where
  | tablet
  deriving DecidableEq, Repr

inductive TabletProperty where
  | coating
  deriving DecidableEq, Repr

abbrev tablets : Extension core where
  Class := TabletClass
  Property := TabletProperty
  classes := [.tablet]
  properties := [.coating]
  classIri
    | .tablet => ex "Tablet"
  propertyIri
    | .coating => ex "coating"
  parents
    | .tablet => [.inl .sample]
  range
    | .coating => .string
  slots
    | .inr .tablet => [.coating]
    | _ => []
  rules := [{ name := "tabletMass", target := .classes [.inr .tablet],
              path := .prop (.inl .mass), test := .minCount 1 }]

inductive LiquidClass where
  | liquid
  deriving DecidableEq, Repr

inductive LiquidProperty where
  | volume
  deriving DecidableEq, Repr

abbrev liquids : Extension core where
  Class := LiquidClass
  Property := LiquidProperty
  classes := [.liquid]
  properties := [.volume]
  classIri
    | .liquid => ex "Liquid"
  propertyIri
    | .volume => ex "volume"
  parents
    | .liquid => [.inl .sample]
  range
    | .volume => .decimal
  rules := [{ name := "shortLabel", target := .classes [.inr .liquid],
              path := .prop (.inl .label), test := .each (.maxLength 8) }]

abbrev composed : Schema := core.extend (tablets.also liquids)

abbrev ontology : Ontology := .single "compose" composed

def records : Records ontology where
  base := [
    node (ex "s1") [.inl .sample] [has (.inl .label) "plain"],
    node (ex "t1") [.inr (.inl .tablet)] [has (.inr (.inl .coating)) "film"],
    node (ex "t2") [.inr (.inl .tablet)]
      [has (.inl .label) "tab", has (.inl .mass) ⟨5, ex "KiloGM"⟩],
    node (ex "l1") [.inr (.inr .liquid)]
      [has (.inl .label) "a long label", has (.inr (.inr .volume)) 2.5] ]

def found : List (String × IRI) :=
  let d := records.build
  (Report.of d (check d)).violations.map fun row => (row.rule, row.entity)

#guard composed.problems == []
#guard ontology.problems == []
#guard composed.name == "compose"
#guard composed.shapeNamespace == core.shapeNamespace
#guard composed.isSubclass (.inr (.inl .tablet)) (.inl .sample)
#guard !composed.isSubclass (.inr (.inl .tablet)) (.inr (.inr .liquid))
#guard composed.rules.map (·.name) == ["labelled", "tabletMass", "shortLabel"]
#guard (composed.allRules.map (·.name)).contains "slot(coating)"
#guard found.isPerm
  [("labelled", ex "t1"), ("tabletMass", ex "t1"), ("slot(coating)", ex "t2"),
   ("shortLabel", ex "l1")]

namespace Clash

inductive Class where
  | sample
  deriving DecidableEq, Repr

inductive Property where
  | label
  deriving DecidableEq, Repr

abbrev module : Extension core where
  Class := Class
  Property := Property
  classes := [.sample]
  properties := [.label]
  classIri
    | .sample => ⟨"http://example.org/other#Sample"⟩
  propertyIri
    | .label => ⟨"http://example.org/other#label"⟩
  range
    | .label => .string
  rules := [{ name := "labelled", target := .classes [.inr .sample],
              path := .prop (.inr .label), test := .minCount 1 }]

end Clash

#guard (core.extend Clash.module).problems == [
  "duplicate class name Sample",
  "duplicate property name label",
  "duplicate rule name consistent(label)",
  "duplicate rule name range(label)",
  "duplicate rule name labelled"]

end Compose

end LeanoniaTest.Schema
