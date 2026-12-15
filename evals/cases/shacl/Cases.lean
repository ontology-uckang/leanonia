import Leanonia

namespace Ac08
open Leanonia

def unit (s : String) : IRI := ⟨"http://qudt.org/vocab/unit/" ++ s⟩

namespace Slots

def voc (s : String) : IRI := ⟨"http://example.org/ac08/slots#" ++ s⟩

inductive Class where
  | sample | batch
  deriving DecidableEq, Repr

inductive Property where
  | mass | batch
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/ac08/slots/shapes#"
  Class := Class
  Property := Property
  classes := [.sample, .batch]
  properties := [.mass, .batch]
  classIri
    | .sample => voc "Sample"
    | .batch => voc "Batch"
  propertyIri
    | .mass => voc "mass"
    | .batch => voc "batch"
  range
    | .mass => .decimal
    | .batch => .entity .batch
  slots
    | .sample => [.mass]
    | .batch => []
  rules := [
    { name := "mass-required", target := .classes [.sample], path := .prop .mass,
      test := .minCount 1 },
    { name := "mass-positive", target := .classes [.sample], path := .prop .mass,
      test := .each (.greaterThan (.decimal ⟨0, 0⟩)) },
    { name := "batch-single", target := .classes [.sample], path := .prop .batch,
      test := .maxCount 1 },
    { name := "batch-typed", target := .classes [.sample], path := .prop .batch,
      test := .minCountOf 1 (.isA .batch) } ]

abbrev ontology : Ontology := .single "slots" schema

end Slots

namespace Units

def voc (s : String) : IRI := ⟨"http://example.org/ac08/units#" ++ s⟩

inductive Class where
  | reading
  deriving DecidableEq, Repr

inductive Property where
  | temperature | weight
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/ac08/units/shapes#"
  Class := Class
  Property := Property
  classes := [.reading]
  properties := [.temperature, .weight]
  classIri
    | .reading => voc "Reading"
  propertyIri
    | .temperature => voc "temperature"
    | .weight => voc "weight"
  range
    | .temperature => .quantity [unit "DEG_C", unit "DEG_F"]
    | .weight => .quantity [unit "KiloGM"]
  rules := [
    { name := "temperature-limit", target := .classes [.reading], path := .prop .temperature,
      test := .each (.atMost (.quantity ⟨⟨100, 0⟩, unit "DEG_C"⟩)) },
    { name := "weight-positive", target := .classes [.reading], path := .prop .weight,
      test := .each (.greaterThan (.integer 0)) } ]

abbrev ontology : Ontology := .single "units" schema

end Units

namespace Literals

def voc (s : String) : IRI := ⟨"http://example.org/ac08/literals#" ++ s⟩

inductive Class where
  | item
  deriving DecidableEq, Repr

inductive Property where
  | price | count | since | active | code | grade | size | title
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/ac08/literals/shapes#"
  Class := Class
  Property := Property
  classes := [.item]
  properties := [.price, .count, .since, .active, .code, .grade, .size, .title]
  classIri
    | .item => voc "Item"
  propertyIri
    | .price => voc "price"
    | .count => voc "count"
    | .since => voc "since"
    | .active => voc "active"
    | .code => voc "code"
    | .grade => voc "grade"
    | .size => voc "size"
    | .title => voc "title"
  range
    | .price => .decimal
    | .count => .integer
    | .since => .date
    | .active => .boolean
    | .code => .string
    | .grade => .integer
    | .size => .decimal
    | .title => .text
  rules := [
    { name := "since-recent", target := .classes [.item], path := .prop .since,
      test := .each (.atLeast (.date ⟨2020, 1, 1⟩)) },
    { name := "grade-scale", target := .classes [.item], path := .prop .grade,
      test := .each (.oneOf [.lit (.integer 7), .lit (.integer 8), .lit (.integer 9)]) },
    { name := "size-scale", target := .classes [.item], path := .prop .size,
      test := .each (.oneOf [.lit (.decimal ⟨534, 2⟩)]) },
    { name := "active-flag", target := .classes [.item], path := .prop .active,
      test := .each (.oneOf [.lit (.boolean true)]) },
    { name := "price-band", target := .classes [.item], path := .prop .price,
      test := .each (.and (.atLeast (.decimal ⟨1, 0⟩)) (.atMost (.decimal ⟨100, 0⟩))) },
    { name := "code-placeholder", target := .classes [.item], path := .prop .code,
      test := .each (.not (.oneOf [.lit (.string "TBD")])) } ]

abbrev ontology : Ontology := .single "literals" schema

end Literals

namespace Paths

def voc (s : String) : IRI := ⟨"http://example.org/ac08/paths#" ++ s⟩

inductive Class where
  | assembly | part | supplier
  deriving DecidableEq, Repr

inductive Property where
  | parent | partOf | madeBy | certified
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/ac08/paths/shapes#"
  Class := Class
  Property := Property
  classes := [.assembly, .part, .supplier]
  properties := [.parent, .partOf, .madeBy, .certified]
  classIri
    | .assembly => voc "Assembly"
    | .part => voc "Part"
    | .supplier => voc "Supplier"
  propertyIri
    | .parent => voc "parent"
    | .partOf => voc "partOf"
    | .madeBy => voc "madeBy"
    | .certified => voc "certified"
  range
    | .parent => .entity .assembly
    | .partOf => .entity .assembly
    | .madeBy => .entity .supplier
    | .certified => .boolean
  rules := [
    { name := "assembly-parts", target := .classes [.assembly], path := .inv .partOf,
      test := .minCount 1 },
    { name := "assembly-part-limit", target := .classes [.assembly], path := .inv .partOf,
      test := .maxCount 2 },
    { name := "assembly-ancestry", target := .classes [.assembly], path := .plus (.prop .parent),
      test := .maxCount 3 },
    { name := "supplier-certified", target := .classes [.part],
      path := .seq (.prop .madeBy) (.prop .certified),
      test := .each (.oneOf [.lit (.boolean true)]) },
    { name := "supplier-delivers", target := .classes [.supplier],
      path := .seq (.inv .madeBy) (.prop .partOf), test := .minCount 1 } ]

abbrev ontology : Ontology := .single "paths" schema

end Paths

namespace Conditions

def voc (s : String) : IRI := ⟨"http://example.org/ac08/conditions#" ++ s⟩

inductive Class where
  | device | pump | valve | sensor
  deriving DecidableEq, Repr

inductive Property where
  | pressure | inspected | rating | monitors
  deriving DecidableEq, Repr

def inspectedTrue : Condition Class Property :=
  .some (.prop .inspected) (.oneOf [.lit (.boolean true)])

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/ac08/conditions/shapes#"
  Class := Class
  Property := Property
  classes := [.device, .pump, .valve, .sensor]
  properties := [.pressure, .inspected, .rating, .monitors]
  classIri
    | .device => voc "Device"
    | .pump => voc "Pump"
    | .valve => voc "Valve"
    | .sensor => voc "Sensor"
  propertyIri
    | .pressure => voc "pressure"
    | .inspected => voc "inspected"
    | .rating => voc "rating"
    | .monitors => voc "monitors"
  parents
    | .pump | .valve => [.device]
    | _ => []
  range
    | .pressure => .quantity [unit "BAR"]
    | .inspected => .boolean
    | .rating => .integer
    | .monitors => .entity .device
  rules := [
    { name := "pressure-inspected", target := .classes [.device],
      when := .some (.prop .pressure) (.greaterThan (.quantity ⟨⟨10, 0⟩, unit "BAR"⟩)),
      path := .prop .inspected, test := .minCountOf 1 (.oneOf [.lit (.boolean true)]) },
    { name := "rated", target := .classes [.device], when := .or (.is .pump) (.not inspectedTrue),
      path := .prop .rating, test := .minCount 1 },
    { name := "valve-rating-limit", target := .classes [.device],
      when := .and (.is .valve) inspectedTrue, path := .prop .rating,
      test := .each (.atMost (.integer 3)) },
    { name := "monitors-device", target := .classes [.sensor], path := .prop .monitors,
      test := .each (.isA .device) },
    { name := "pump-monitored", target := .classes [.device], when := .is .pump,
      path := .inv .monitors, test := .minCount 1 } ]

abbrev ontology : Ontology := .single "conditions" schema

end Conditions

namespace SameSupplier

abbrev schema : Schema :=
  { Paths.schema with
    shapeNamespace := "http://example.org/ac08/same-supplier/shapes#"
    rules := [
      { name := "same-supplier", target := .classes [.part],
        path := .seq (.prop .madeBy) (.inv .madeBy), test := .maxCount 5 } ] }

abbrev ontology : Ontology := .single "same-supplier" schema

end SameSupplier

namespace LangTag

def voc (s : String) : IRI := ⟨"http://example.org/ac08/lang-tag#" ++ s⟩

inductive Class where
  | note
  deriving DecidableEq, Repr

inductive Property where
  | tone
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/ac08/lang-tag/shapes#"
  Class := Class
  Property := Property
  classes := [.note]
  properties := [.tone]
  classIri
    | .note => voc "Note"
  propertyIri
    | .tone => voc "tone"
  range
    | .tone => .text
  rules := [
    { name := "tone-scale", target := .classes [.note], path := .prop .tone,
      test := .each (.oneOf [.lit (.langString "low" "en"), .lit (.langString "high" "en")]) } ]

abbrev ontology : Ontology := .single "lang-tag" schema

end LangTag

end Ac08

open Leanonia in
def main (args : List String) : IO UInt32 :=
  match args with
  | "slots" :: rest => cli Ac08.Slots.ontology {} rest
  | "units" :: rest => cli Ac08.Units.ontology {} rest
  | "literals" :: rest => cli Ac08.Literals.ontology {} rest
  | "paths" :: rest => cli Ac08.Paths.ontology {} rest
  | "conditions" :: rest => cli Ac08.Conditions.ontology {} rest
  | "same-supplier" :: rest => cli Ac08.SameSupplier.ontology {} rest
  | "lang-tag" :: rest => cli Ac08.LangTag.ontology {} rest
  | _ => do
    IO.eprintln ("usage: lake env lean --run Cases.lean " ++
      "slots|units|literals|paths|conditions|same-supplier|lang-tag <command> ...")
    return 2
