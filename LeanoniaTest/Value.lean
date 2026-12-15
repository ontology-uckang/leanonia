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
#guard roundTrip (.quantity [degC]) ⟨85.0, degC⟩ == some ⟨85.0, degC⟩
#guard roundTrip (.entity ()) (ex "alice") == some (ex "alice")
#guard roundTrip .anyEntity (ex "alice") == some (ex "alice")

def decodes (r : Range Unit) (v : Value IRI) : Bool := (r.decode v).isSome

#guard decodes .text (.lit (.langString "Press 1" "en"))
#guard !decodes .string (.lit (.langString "Press 1" "en"))
#guard !decodes .decimal (.lit (.integer 3))
#guard !decodes (.entity ()) (.lit (.string "Alice"))
#guard decodes (.quantity [degC]) (.lit (.quantity ⟨4.2, ex "MilliM-PER-SEC"⟩))

end LeanoniaTest.Value
