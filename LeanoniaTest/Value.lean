import Leanonia

namespace LeanoniaTest.Value
open Leanonia

def ex (s : String) : IRI := ⟨"http://example.org/test#" ++ s⟩
def degC : IRI := ⟨"http://qudt.org/vocab/unit/DEG_C"⟩

#guard (65.0 : Decimal).mantissa == 650 && (65.0 : Decimal).scale == 1
#guard (12 : Decimal) == ⟨12, 0⟩
#guard (-0.5 : Decimal) == ⟨-5, 1⟩
#guard Decimal.eqv 80.0 80
#guard !Decimal.eqv 80.1 80
#guard (65.0 : Decimal) != 65 && Decimal.eqv 65.0 65
#guard (79.9 : Decimal) < 80
#guard (80.0 : Decimal) ≤ 80
#guard !((80.0 : Decimal) < 80)
#guard !((80.01 : Decimal) ≤ 80)
#guard (-0.5 : Decimal) < 0

#guard toString (65.0 : Decimal) == "65.0"
#guard toString (⟨-5, 1⟩ : Decimal) == "-0.5"
#guard toString (12 : Decimal) == "12"
#guard toString (-12 : Decimal) == "-12"
#guard toString (0.005 : Decimal) == "0.005"
#guard toString (-120.50 : Decimal) == "-120.50"

#guard (⟨2024, 2, 29⟩ : Date).valid
#guard !(⟨2023, 2, 29⟩ : Date).valid
#guard !(⟨2026, 13, 1⟩ : Date).valid
#guard (⟨2000, 2, 29⟩ : Date).valid
#guard !(⟨1900, 2, 29⟩ : Date).valid
#guard !(⟨2026, 4, 31⟩ : Date).valid
#guard (⟨2026, 12, 31⟩ : Date).valid
#guard !(⟨2026, 0, 1⟩ : Date).valid
#guard !(⟨2026, 1, 0⟩ : Date).valid

#guard (⟨2025, 12, 31⟩ : Date) < ⟨2026, 1, 1⟩
#guard (⟨2026, 2, 28⟩ : Date) < ⟨2026, 3, 1⟩
#guard (⟨2026, 3, 1⟩ : Date) < ⟨2026, 3, 2⟩
#guard (⟨-1, 12, 31⟩ : Date) < ⟨0, 1, 1⟩
#guard (⟨2026, 3, 1⟩ : Date) ≤ ⟨2026, 3, 1⟩
#guard !((⟨2026, 3, 1⟩ : Date) < ⟨2026, 3, 1⟩)
#guard !((⟨2026, 3, 2⟩ : Date) ≤ ⟨2026, 3, 1⟩)

#guard toString (⟨2026, 3, 1⟩ : Date) == "2026-03-01"
#guard toString (⟨33, 12, 5⟩ : Date) == "0033-12-05"
#guard toString (⟨-44, 3, 15⟩ : Date) == "-0044-03-15"
#guard toString (⟨12026, 1, 1⟩ : Date) == "12026-01-01"

section DateTimes
open DateTime

#guard daysBefore 1 1 1 == 0
#guard (daysBefore 10000 1 1 : Int) * 86400 == secondsInYears
#guard civil (daysBefore 2024 2 29) == (2024, 2, 29)
#guard civil (daysBefore 1900 3 1) == (1900, 3, 1)

#guard (parse "2024-01-01T09:00:00+09:00").map lexical == some "2024-01-01T00:00:00Z"
#guard parse "2024-01-01T09:00:00+09:00" == some (utc 2024 1 1 0 0)
#guard (parse "2023-12-31T20:30:00-05:00").map lexical == some "2024-01-01T01:30:00Z"
#guard (parse "2024-06-01T00:00:00").map lexical == some "2024-06-01T00:00:00"
#guard parse "2024-06-01T00:00:00" == some (unzoned 2024 6 1 0 0)

#guard (parse "2023-12-31T23:59:59.500Z").map lexical == some "2023-12-31T23:59:59.5Z"
#guard (parse "2024-01-01T00:00:00.050Z").map lexical == some "2024-01-01T00:00:00.05Z"
#guard (parse "2024-01-01T00:00:00.000Z").map lexical == some "2024-01-01T00:00:00Z"
#guard parse "2024-01-01T00:00:00.000Z" == parse "2024-01-01T00:00:00Z"
#guard utc 2024 1 1 0 0 0.50 == utc 2024 1 1 0 0 0.5

#guard (parse "2024-01-01T00:00:00+14:00").map lexical == some "2023-12-31T10:00:00Z"
#guard (parse "2024-01-01T00:00:00-14:00").map lexical == some "2024-01-01T14:00:00Z"
#guard (parse "0001-01-01T00:00:00Z").map lexical == some "0001-01-01T00:00:00Z"
#guard (parse "0001-01-01T00:00:00-14:00").map lexical == some "0001-01-01T14:00:00Z"

#guard (parse "2024-02-29T12:00:00Z").map lexical == some "2024-02-29T12:00:00Z"
#guard (parse "2000-02-29T00:00:00Z").map lexical == some "2000-02-29T00:00:00Z"

#guard (parse "9999-12-31T23:59:59.999999999Z").map lexical ==
  some "9999-12-31T23:59:59.999999999Z"
#guard (parse "9999-12-31T23:59:59").map lexical == some "9999-12-31T23:59:59"
#guard (parse "2024-01-01T00:00:00.123456789012345678901Z").map lexical ==
  some "2024-01-01T00:00:00.123456789012345678901Z"

#guard ["2024-02-30T00:00:00Z", "2023-02-29T00:00:00Z", "1900-02-29T00:00:00Z",
  "2024-01-01T24:00:00Z", "2024-01-01T00:60:00Z", "2024-01-01T00:00:60Z",
  "2024-01-01T00:00Z", "2024-01-01 00:00:00Z", "2024-01-01T00:00:00.Z", "2024-01-01T00:00:00z",
  "2024-01-01T00:00:00+15:00", "2024-01-01T00:00:00+14:01", "2024-01-01T00:00:00-14:01",
  "2024-01-01T00:00:00+09:60", "2024-01-01T00:00:00+0900", "2024-01-01T00:00:00+09",
  "10000-01-01T00:00:00Z", "0000-01-01T00:00:00Z", "-0001-01-01T00:00:00Z",
  "0001-01-01T00:00:00+14:00", "9999-12-31T23:00:00-01:00", "2024-01-01"].all fun s =>
    (parse s).isNone

#guard [fieldsValid 1 1 1 0 0 0, fieldsValid 9999 12 31 23 59 59.999, fieldsValid 2024 2 29 0 0 0,
  fieldsValid 2000 2 29 0 0 0, fieldsValid 2024 1 1 23 59 59.999].all id
#guard ![fieldsValid 0 1 1 0 0 0, fieldsValid 10000 1 1 0 0 0, fieldsValid 2023 2 29 0 0 0,
  fieldsValid 1900 2 29 0 0 0, fieldsValid 2024 2 30 0 0 0, fieldsValid 2024 1 1 0 0 60,
  fieldsValid 2024 1 1 24 0 0, fieldsValid 2024 1 1 0 60 0, fieldsValid 2024 0 1 0 0 0,
  fieldsValid 2024 13 1 0 0 0, fieldsValid 2024 1 0 0 0 0, fieldsValid 2024 1 1 0 0 (-0.5)].any id

#guard [("0001-01-01T00:00:00", fieldsValid 1 1 1 0 0 0),
  ("0000-01-01T00:00:00", fieldsValid 0 1 1 0 0 0),
  ("9999-12-31T23:59:59.999", fieldsValid 9999 12 31 23 59 59.999),
  ("10000-01-01T00:00:00", fieldsValid 10000 1 1 0 0 0),
  ("2024-02-29T00:00:00", fieldsValid 2024 2 29 0 0 0),
  ("2023-02-29T00:00:00", fieldsValid 2023 2 29 0 0 0),
  ("2024-01-01T23:59:59.999", fieldsValid 2024 1 1 23 59 59.999),
  ("2024-01-01T00:00:60", fieldsValid 2024 1 1 0 0 60),
  ("2024-01-01T24:00:00", fieldsValid 2024 1 1 24 0 0),
  ("2024-00-01T00:00:00", fieldsValid 2024 0 1 0 0 0),
  ("2024-13-01T00:00:00", fieldsValid 2024 13 1 0 0 0),
  ("2024-01-00T00:00:00", fieldsValid 2024 1 0 0 0 0)].all fun (s, ok) => (parse s).isSome == ok

#guard [(utc 1 1 1 0 0, "0001-01-01T00:00:00Z"),
  (utc 9999 12 31 23 59 59.999999999999, "9999-12-31T23:59:59.999999999999Z"),
  (utc 2024 2 29 23 59 59.999, "2024-02-29T23:59:59.999Z"),
  (utc 2024 3 1 0 0, "2024-03-01T00:00:00Z"),
  (unzoned 1 3 1 0 0, "0001-03-01T00:00:00"),
  (unzoned 2000 2 29 12 30 0.5, "2000-02-29T12:30:00.5"),
  (unzoned 9999 12 31 23 59 59.999, "9999-12-31T23:59:59.999")].all fun (t, s) =>
    t.lexical == s && (parse s).map lexical == some t.lexical

#guard (utc 2024 1 1 0 0 0.5).valid
#guard !(⟨⟨50, 1⟩, true⟩ : DateTime).valid
#guard !(⟨-1, true⟩ : DateTime).valid
#guard (⟨⟨secondsInYears - 1, 0⟩, true⟩ : DateTime).valid
#guard !(⟨⟨secondsInYears, 0⟩, true⟩ : DateTime).valid

#guard cmp? (utc 2024 1 1 0 0) (utc 2024 1 1 0 0 0.5) == some .lt
#guard cmp? (utc 2024 1 1 0 0 0.5) (utc 2024 1 1 0 0) == some .gt
#guard cmp? (utc 2024 1 1 0 0) (utc 2023 12 31 15 0 0) == some .gt
#guard cmp? (utc 2024 1 1 0 0) (utc 2024 1 1 0 0 0.000) == some .eq
#guard cmp? (utc 2024 1 1 0 0) (unzoned 2024 1 2 0 0) == none
#guard cmp? (unzoned 2024 1 1 0 0) (unzoned 2024 1 2 0 0) == some .lt

def xsdDateTime : IRI := Rdf.xsd "dateTime"
def xsdStamp : IRI := Rdf.xsd "dateTimeStamp"

#guard Lexical.literal "2024-01-01T09:00:00+09:00" xsdDateTime == .dateTime (utc 2024 1 1 0 0)
#guard Lexical.literal "2023-12-31T20:30:00-05:00" xsdDateTime == .dateTime (utc 2024 1 1 1 30)
#guard Lexical.literal "2024-01-01T00:00:00.500Z" xsdDateTime == .dateTime (utc 2024 1 1 0 0 0.5)
#guard Lexical.literal "2024-01-01T00:00:00.000Z" xsdDateTime == .dateTime (utc 2024 1 1 0 0)
#guard Lexical.literal "2024-06-01T00:00:00" xsdDateTime == .dateTime (unzoned 2024 6 1 0 0)
#guard Lexical.literal "2024-01-01T09:00:00+09:00" xsdStamp == .dateTime (utc 2024 1 1 0 0)
#guard Lexical.literal "2024-06-01T00:00:00" xsdStamp == .raw "2024-06-01T00:00:00" xsdStamp
#guard Lexical.literal "2024-02-30T00:00:00Z" xsdDateTime == .raw "2024-02-30T00:00:00Z" xsdDateTime
#guard Lexical.literal "0001-01-01T00:00:00+14:00" xsdDateTime ==
  .raw "0001-01-01T00:00:00+14:00" xsdDateTime
#guard Lexical.wellFormed xsdDateTime "2024-06-01T00:00:00"
#guard !Lexical.wellFormed xsdStamp "2024-06-01T00:00:00"
#guard !Lexical.wellFormed xsdDateTime "2024-01-01T00:00Z"

#guard Import.normalized (.typed "2024-01-01T09:00:00.50+09:00" xsdStamp) ==
  .typed "2024-01-01T00:00:00.5Z" xsdDateTime
#guard Import.normalized (.typed "2024-06-01T00:00:00" xsdStamp) ==
  .typed "2024-06-01T00:00:00" xsdStamp

#guard Shacl.litTerm (.dateTime (utc 2024 1 1 0 0 0.25)) ==
  .typed "2024-01-01T00:00:00.25Z" xsdDateTime
#guard (Shacl.litTerm (.dateTime (unzoned 2024 6 1 0 0))).nquads ==
  "\"2024-06-01T00:00:00\"^^<http://www.w3.org/2001/XMLSchema#dateTime>"
#guard Shacl.ttlBound Shacl.fixedPrefixes (.dateTime (utc 2024 1 1 9 0)) ==
  "\"2024-01-01T09:00:00Z\"^^xsd:dateTime"
#guard (Lexical.literal "2024-01-01T09:00:00+09:00" xsdStamp).show == "2024-01-01T00:00:00Z"
#guard (Literal.dateTime (unzoned 2024 6 1 0 0)).csv == "2024-06-01T00:00:00"
#guard Shacl.printsAsOther (.dateTime ⟨⟨50, 1⟩, true⟩)
#guard Shacl.printsAsOther (.dateTime ⟨-1, true⟩)
#guard !Shacl.printsAsOther (.dateTime (utc 2024 1 1 0 0 0.5))
#guard Shacl.printsAsOther (.raw "2024-01-01T09:00:00+09:00" xsdDateTime)
#guard Shacl.outsideYears (.raw "0001-01-01T00:00:00+14:00" xsdDateTime)
#guard Shacl.outsideYears (.raw "9999-12-31T23:59:59.5-00:01" xsdDateTime)
#guard ["2023-02-29T08:00:00", "2023-02-29T08:00:00+01:00", "0001-01-01T00:00:00+15:00",
  "2024-01-01T09:00:00+09:00"].all fun s => !Shacl.outsideYears (.raw s xsdDateTime)
#guard !Shacl.outsideYears (.raw "0001-01-01T00:00:00+14:00" xsdStamp)

#guard Range.fits (fun _ _ => true) (.dateTimeStamp : Range Unit)
  (.lit (.dateTime (utc 2024 1 1 0 0)))
#guard !Range.fits (fun _ _ => true) (.dateTimeStamp : Range Unit)
  (.lit (.dateTime (unzoned 2024 1 1 0 0)))
#guard Range.fits (fun _ _ => true) (.dateTime : Range Unit)
  (.lit (.dateTime (unzoned 2024 1 1 0 0)))
#guard Range.fits (fun _ _ => true) (.dateTime : Range Unit) (.lit (.dateTime (utc 2024 1 1 0 0)))
#guard !Range.fits (fun _ _ => true) (.dateTime : Range Unit)
  (.lit (.dateTime ⟨⟨secondsInYears, 0⟩, false⟩))
#guard !Range.fits (fun _ _ => true) (.dateTimeStamp : Range Unit) (.lit (.dateTime ⟨⟨50, 1⟩, true⟩))
#guard !Range.fits (fun _ _ => true) (.dateTime : Range Unit)
  (.lit (Lexical.literal "2023-02-29T08:00:00" xsdDateTime))
#guard !Range.fits (fun _ _ => true) (.dateTime : Range Unit) (.lit (.date ⟨2024, 1, 1⟩))

def passes (t : ValueTest Unit Unit) (l : Literal) : Bool :=
  t.atom (fun _ _ => true) (fun _ => ⟨""⟩) (.lit l)

#guard passes (.atLeast (.dateTime (utc 2024 1 1 0 0)))
  (Lexical.literal "2024-01-01T09:00:00+09:00" xsdDateTime)
#guard !passes (.greaterThan (.dateTime (utc 2024 1 1 0 0)))
  (Lexical.literal "2024-01-01T09:00:00+09:00" xsdDateTime)
#guard passes (.lessThan (.dateTime (utc 2024 1 1 0 0 0.5))) (.dateTime (utc 2024 1 1 0 0 0.25))
#guard passes (.atMost (.dateTime (unzoned 2024 6 1 0 0))) (.dateTime (unzoned 2024 5 31 23 59))
#guard !passes (.atLeast (.dateTime (utc 2024 1 1 0 0))) (.dateTime (unzoned 2025 1 1 0 0))
#guard !passes (.atMost (.dateTime (unzoned 2025 1 1 0 0))) (.dateTime (utc 2024 1 1 0 0))
#guard !passes (.atLeast (.dateTime (utc 2024 1 1 0 0))) (.date ⟨2025, 1, 1⟩)
#guard !passes (.atLeast (.date ⟨2024, 1, 1⟩)) (.dateTime (utc 2025 1 1 0 0))
#guard !passes (.atLeast (.integer 0)) (.dateTime (utc 2025 1 1 0 0))
#guard !passes (.atLeast (.dateTime (utc 2024 1 1 0 0))) (.dateTime ⟨⟨secondsInYears, 0⟩, true⟩)

def dt (s : String) : Value NodeId := .lit (Lexical.literal s xsdDateTime)

#guard pairOrder? (dt "2024-01-01T00:00:00Z") (dt "2024-01-02T00:00:00Z") == some .lt
#guard pairOrder? (dt "2024-01-01T00:00:00Z") (dt "2024-01-01T09:00:00+09:00") == some .eq
#guard pairOrder? (dt "2024-01-01T00:00:00") (dt "2024-01-02T00:00:00") == some .lt
#guard pairOrder? (dt "2024-01-01T00:00:00Z") (dt "2024-01-02T00:00:00") == none
#guard pairOrder? (dt "2024-01-01T00:00:00Z") (.lit (.date ⟨2024, 1, 2⟩)) == none
#guard pairOrder? (.lit (.integer 1)) (dt "2024-01-02T00:00:00Z") == none
#guard pairOrder? (.lit (.integer 1)) (.lit (.decimal 1.0)) == some .eq
#guard pairOrder? (.lit (.date ⟨2024, 1, 1⟩)) (.lit (.date ⟨2024, 1, 2⟩)) == some .lt
#guard before false (dt "2024-01-01T00:00:00Z") (dt "2024-01-01T09:00:00+09:00")
#guard !before true (dt "2024-01-01T00:00:00Z") (dt "2024-01-01T09:00:00+09:00")
#guard !before false (dt "2024-01-01T00:00:00Z") (dt "2024-01-02T00:00:00")

end DateTimes

#guard IRI.localName ⟨"http://example.org/library#Member"⟩ == "Member"
#guard IRI.localName ⟨"http://qudt.org/vocab/unit/DEG_C"⟩ == "DEG_C"
#guard IRI.localName ⟨"urn:example:member"⟩ == "urn:example:member"
#guard IRI.localName ⟨"http://example.org/plant#"⟩ == ""

def roundTrip (r : Range Unit) (x : r.El IRI) : Option (r.El IRI) := r.decode (r.encode x)

#guard roundTrip .string "Press 1" == some "Press 1"
#guard roundTrip .text "카페인 농도" == some ⟨"카페인 농도", none⟩
#guard roundTrip .text ⟨"brew 1", some "en"⟩ == some ⟨"brew 1", some "en"⟩
#guard roundTrip .boolean true == some true
#guard roundTrip .integer (-3) == some (-3)
#guard roundTrip .decimal 65.0 == some 65.0
#guard roundTrip .date ⟨2026, 3, 1⟩ == some ⟨2026, 3, 1⟩
#guard roundTrip .dateTime (DateTime.unzoned 2024 6 1 0 0) == some (DateTime.unzoned 2024 6 1 0 0)
#guard roundTrip .dateTimeStamp (DateTime.utc 2024 6 1 0 0) == some (DateTime.utc 2024 6 1 0 0)
#guard roundTrip .dateTimeStamp (DateTime.unzoned 2024 6 1 0 0) == none
#guard roundTrip (.quantity [degC]) ⟨85.0, degC⟩ == some ⟨85.0, degC⟩
#guard roundTrip (.entity ()) (ex "alice") == some (ex "alice")
#guard roundTrip .anyEntity (ex "alice") == some (ex "alice")

def decodes (r : Range Unit) (v : Value IRI) : Bool := (r.decode v).isSome

#guard decodes .text (.lit (.langString "Press 1" "en"))
#guard !decodes .string (.lit (.langString "Press 1" "en"))
#guard !decodes .decimal (.lit (.integer 3))
#guard !decodes (.entity ()) (.lit (.string "Alice"))
#guard decodes (.quantity [degC]) (.lit (.quantity ⟨4.2, ex "MilliM-PER-SEC"⟩))

#guard roundTrip .langString ("brew 1", "en") == some ("brew 1", "en")
#guard !decodes .langString (.lit (.string "brew 1"))

def size : Range Unit := .datatypes [.integer, .decimal]

example : size.El IRI := ⟨.decimal, 2.5, by decide⟩
example : Typed [.integer, .decimal] := { datatype := .integer, value := 3 }

#guard size.encode (Ref := IRI) ⟨.decimal, 2.5, by decide⟩ == .lit (.decimal 2.5)
#guard size.encode (Ref := IRI) { datatype := .integer, value := 3 } == .lit (.integer 3)
#guard (size.decode (Ref := IRI) (.lit (.integer 3))).map (·.datatype) == some .integer
#guard (size.decode (Ref := IRI) (.lit (.decimal 2.5))).map (·.datatype) == some .decimal
#guard !decodes size (.lit (.string "2.5"))
#guard !decodes size (.lit (.quantity ⟨2.5, degC⟩))
#guard !decodes size (.node (ex "alice"))

def fitsAll (r : Range Unit) (v : Value NodeId) : Bool := r.fits (fun _ _ => true) v

#guard fitsAll .langString (.lit (.langString "Press 1" "en"))
#guard !fitsAll .langString (.lit (.string "Press 1"))
#guard fitsAll .text (.lit (.string "Press 1")) && fitsAll .text (.lit (.langString "Press 1" "en"))
#guard fitsAll size (.lit (.integer 3)) && fitsAll size (.lit (.decimal 2.5))
#guard !fitsAll size (.lit (.string "3"))
#guard !fitsAll size (.lit (.boolean true))
#guard !fitsAll (.datatypes []) (.lit (.integer 3))
#guard fitsAll (.datatypes [.string, .langString]) (.lit (.langString "x" "en"))
#guard !fitsAll (.datatypes [.string]) (.lit (.langString "x" "en"))
#guard !fitsAll (.datatypes [.langString]) (.lit (.string "x"))
#guard fitsAll (.datatypes [.date, .boolean]) (.lit (.date ⟨2024, 2, 29⟩))
#guard !fitsAll (.datatypes [.date, .boolean]) (.lit (.date ⟨2023, 2, 29⟩))
#guard fitsAll (.datatypes [.dateTimeStamp]) (.lit (.dateTime (DateTime.utc 2024 1 1 0 0)))
#guard !fitsAll (.datatypes [.dateTimeStamp]) (.lit (.dateTime (DateTime.unzoned 2024 1 1 0 0)))
#guard fitsAll (.datatypes [.dateTime]) (.lit (.dateTime (DateTime.unzoned 2024 1 1 0 0)))
#guard fitsAll (.datatypes [.dateTime]) (.lit (.dateTime (DateTime.utc 2024 1 1 0 0)))
#guard !fitsAll (.datatypes [.dateTime])
  (.lit (.dateTime ⟨⟨DateTime.secondsInYears, 0⟩, false⟩))

end LeanoniaTest.Value
