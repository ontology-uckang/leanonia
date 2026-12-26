import Leanonia.Rdf

namespace Leanonia.Lexical
open Rdf

def natOf (ds : List Char) : Option Nat :=
  if ds.isEmpty || !ds.all Char.isDigit then none
  else some (ds.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0)

def signed (s : String) : Bool × List Char :=
  match s.toList with
  | '-' :: rest => (true, rest)
  | '+' :: rest => (false, rest)
  | rest => (false, rest)

def parseInteger (s : String) : Option Int :=
  let (negative, ds) := signed s
  (natOf ds).map fun n => if negative then -(n : Int) else n

def parseDecimal (s : String) : Option Decimal :=
  let (negative, ds) := signed s
  let (whole, frac) := (ds.takeWhile (· != '.'), (ds.dropWhile (· != '.')).drop 1)
  let hasDot := ds.contains '.'
  if whole.isEmpty && frac.isEmpty then none
  else if hasDot && !frac.all Char.isDigit then none
  else
    (natOf (whole ++ frac)).map fun m =>
      { mantissa := if negative then -(m : Int) else m, scale := frac.length }

def parseDouble (s : String) : Option Decimal :=
  let (mant, exp) := match s.splitOn "e", s.splitOn "E" with
    | [m, e], _ => (m, some e)
    | _, [m, e] => (m, some e)
    | _, _ => (s, none)
  match parseDecimal mant, exp.map parseInteger with
  | some d, none => some d
  | some d, some (some e) =>
    if e.natAbs > 1000 then none
    else
      let shift := e - d.scale
      if shift ≥ 0 then some ⟨d.mantissa * 10 ^ shift.toNat, 0⟩
      else some ⟨d.mantissa, (-shift).toNat⟩
  | _, _ => none

def parseDate (s : String) : Option Date :=
  let (negative, rest) := match s.toList with
    | '-' :: r => (true, r)
    | r => (false, r)
  match (String.ofList rest).splitOn "-" with
  | [y, m, d] =>
    if y.length < 4 || (y.length > 4 && y.startsWith "0") || m.length != 2 || d.length != 2 then
      none
    else match natOf y.toList, natOf m.toList, natOf d.toList with
      | some y, some m, some d => some ⟨if negative then -(y : Int) else y, m, d⟩
      | _, _, _ => none
  | _ => none

def parseBoolean : String → Option Bool
  | "true" | "1" => some true
  | "false" | "0" => some false
  | _ => none

end Leanonia.Lexical

namespace Leanonia.DateTime

def parseOffset (s : String) : Option (Option Int) :=
  match s.toList with
  | [] => some none
  | ['Z'] => some (some 0)
  | [sign, h1, h2, ':', m1, m2] =>
    match Lexical.natOf [h1, h2], Lexical.natOf [m1, m2] with
    | some h, some m =>
      if (sign == '+' || sign == '-') && (h < 14 && m < 60 || h == 14 && m == 0) then
        some (some ((if sign == '-' then -1 else 1) * ((h * 60 + m : Nat) : Int)))
      else none
    | _, _ => none
  | _ => none

def parse (s : String) : Option DateTime :=
  match s.splitOn "T" with
  | [day, time] =>
    let clock := String.ofList (time.toList.take 8)
    let tail := time.toList.drop 8
    let digits := (tail.drop 1).takeWhile Char.isDigit
    let (fraction, zone) :=
      if tail.head? == some '.' then (digits, tail.drop (1 + digits.length)) else ([], tail)
    if tail.head? == some '.' && digits.isEmpty then none
    else match (Lexical.parseDate day).filter Date.valid, clock.splitOn ":",
        parseOffset (String.ofList zone) with
      | some date, [h, m, sec], some offset =>
        if day.length != 10 || date.year < 1 || h.length != 2 || m.length != 2 || sec.length != 2 then
          none
        else match Lexical.natOf h.toList, Lexical.natOf m.toList,
            Lexical.natOf (sec.toList ++ fraction) with
          | some h, some m, some mantissa =>
            if h < 24 && m < 60 && mantissa < 60 * 10 ^ fraction.length then
              (some (ofCivil date h m ⟨mantissa, fraction.length⟩ offset)).filter valid
            else none
          | _, _, _ => none
      | _, _, _ => none
  | _ => none

end Leanonia.DateTime

namespace Leanonia.Lexical
open Rdf

def datatypes : List (String × (String → Option Literal)) := [
  ("string", fun s => some (.string s)),
  ("boolean", fun s => (parseBoolean s).map .boolean),
  ("integer", fun s => (parseInteger s).map .integer),
  ("decimal", fun s => (parseDecimal s).map .decimal),
  ("date", fun s => ((parseDate s).filter Date.valid).map .date),
  ("dateTime", fun s => (DateTime.parse s).map .dateTime),
  ("dateTimeStamp", fun s => ((DateTime.parse s).filter (·.zoned)).map .dateTime) ]

def literal (lexical : String) (datatype : IRI) : Literal :=
  match datatypes.find? (fun (name, _) => xsd name == datatype) with
  | some (_, read) => (read lexical).getD (.raw lexical datatype)
  | none => .raw lexical datatype

def withoutZone (s : String) : String :=
  if s.endsWith "Z" then (s.dropEnd 1).toString
  else match DateTime.parseOffset (s.takeEnd 6).toString with
    | some (some _) => (s.dropEnd 6).toString
    | _ => s

def isDouble (s : String) : Bool :=
  ["INF", "+INF", "-INF", "NaN"].contains s ||
    match s.splitOn "e", s.splitOn "E" with
    | [m, e], [_] | [_], [m, e] => (parseDecimal m).isSome && (parseInteger e).isSome
    | [m], [_] => (parseDecimal m).isSome
    | _, _ => false

def wellFormed (datatype : IRI) (lexical : String) : Bool :=
  if datatype == xsd "double" || datatype == xsd "float" then isDouble lexical
  else if datatype == xsd "date" then
    ((parseDate (withoutZone lexical)).filter Date.valid).isSome
  else match datatypes.find? (fun (name, _) => xsd name == datatype) with
    | some (_, read) => (read lexical).isSome
    | none => true

end Leanonia.Lexical
