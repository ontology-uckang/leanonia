import Leanonia

namespace LeanoniaTest.Json
open Leanonia

partial def render : Json → String
  | .null p => s!"null@{p}"
  | .bool p b => s!"{b}@{p}"
  | .num p s => s!"{s}@{p}"
  | .str p s => s!"{s.quote}@{p}"
  | .arr p xs => s!"[{", ".intercalate (xs.toList.map render)}]@{p}"
  | .obj p fs =>
    let entries := fs.toList.map fun (k, kp, v) => s!"{k.quote}@{kp}: {render v}"
    s!"\{{", ".intercalate entries}}@{p}"

def showBytes (src : ByteArray) : String :=
  match Json.parse "inline.json" src with
  | .ok v => render v
  | .error e => e.show

def showJson (text : String) : String := showBytes text.toUTF8

def stringValue (text : String) : Option String :=
  match Json.parse "inline.json" text.toUTF8 with
  | .ok (.str _ s) => some s
  | _ => none

def fieldsOf (text : String) : Array (String × Nat × Json) :=
  match Json.parse "inline.json" text.toUTF8 with
  | .ok (.obj _ fs) => fs
  | _ => #[]

def itemsOf (text : String) : List String :=
  match Json.parse "inline.json" text.toUTF8 with
  | .ok v => v.items.toList.map render
  | .error e => [e.show]

def accepted (text : String) : Bool := (Json.parse "inline.json" text.toUTF8).toOption.isSome

def runOn {α : Type} [ToString α] (text : String) (act : Json → Rdf.Parse α) : String :=
  let src := text.toUTF8
  match Json.parse "inline.json" src with
  | .error e => e.show
  | .ok v =>
    match (act v).run { src, path := "inline.json", file := 0, base := "", graphs := false } with
    | .ok a _ => s!"ok {a}"
    | .error e _ => e.show

#guard showJson r#"{"a": [1, -2.5e3, true, null, "xé😀"]}"# ==
  r#"{"a"@1: [1@7, -2.5e3@10, true@18, null@24, "xé😀"@30]@6}@0"#
#guard showJson "{\"a\": 1,\n \"a\": 2}" == "inline.json:2:2: syntax error: duplicate key \"a\""
#guard showJson "{\"a\": 1\n \"b\": 2}" ==
  "inline.json:2:2: syntax error: expected ',' or '}' after an object entry, found a string"
#guard showJson "[01]" ==
  "inline.json:1:2: syntax error: a number cannot start with 0 followed by more digits"
#guard showJson r#""\ud83d""# ==
  r"inline.json:1:2: syntax error: \ud83d is a high surrogate without a low one after it"
#guard showJson r#"{"a": "no end}"# == "inline.json:1:7: syntax error: unterminated string"
#guard showJson "﻿[]" == "[]@3"

#guard showJson r#"{"b": 1, "a": 2, "c": 3}"# == r#"{"b"@1: 1@6, "a"@9: 2@14, "c"@17: 3@22}@0"#
#guard showJson "[true, false, null]" == "[true@1, false@7, null@14]@0"
#guard showJson " \n [ ] " == "[]@3"
#guard showJson r#"{"": {}}"# == r#"{""@1: {}@5}@0"#

#guard showJson "[-0, 1.50, 1e5, -2.5E+3, 0.0, 0e-0, 12345678901234567890123]" ==
  "[-0@1, 1.50@5, 1e5@11, -2.5E+3@16, 0.0@25, 0e-0@30, 12345678901234567890123@36]@0"
#guard showJson "01" ==
  "inline.json:1:1: syntax error: a number cannot start with 0 followed by more digits"
#guard showJson "-01" ==
  "inline.json:1:2: syntax error: a number cannot start with 0 followed by more digits"
#guard showJson "1." == "inline.json:1:3: syntax error: expected a digit after '.'"
#guard showJson ".5" == "inline.json:1:1: syntax error: expected a JSON value, found .5"
#guard showJson "-" == "inline.json:1:2: syntax error: expected a digit"
#guard showJson "[-a]" == "inline.json:1:3: syntax error: expected a digit"
#guard showJson "1e" == "inline.json:1:3: syntax error: expected a digit in the exponent"
#guard showJson "1e+" == "inline.json:1:4: syntax error: expected a digit in the exponent"
#guard showJson "+1" == "inline.json:1:1: syntax error: expected a JSON value, found +1"
#guard showJson "1.5.2" ==
  "inline.json:1:4: syntax error: expected the end of the file after the JSON value, found .2"
#guard showJson "[1x]" ==
  "inline.json:1:3: syntax error: expected ',' or ']' after an array item, found x"

#guard stringValue r#""\"\\\/\b\f\n\r\t""# == some "\"\\/\x08\x0c\n\r\t"
#guard stringValue r#""Aé€\u0000""# == some "Aé€\x00"
#guard stringValue r#""café is \"good\"""# == some "café is \"good\""
#guard stringValue r#""😀""# == some "😀"
#guard (stringValue r#""😀""#).map (·.length) == some 1
#guard stringValue "\"한국어\"" == some "한국어"
#guard showJson r#""\udc00""# ==
  r"inline.json:1:2: syntax error: \udc00 is a low surrogate without a high one"
#guard showJson r#""\ud83dx""# ==
  r"inline.json:1:2: syntax error: \ud83d is a high surrogate without a low one after it"
#guard showJson r#""ab\ud83dA""# ==
  r"inline.json:1:4: syntax error: \ud83d is a high surrogate without a low one after it"
#guard showJson r#""\x""# == r"inline.json:1:2: syntax error: unknown escape \x"
#guard showJson r#""\é""# == r"inline.json:1:2: syntax error: unknown escape \é"
#guard showJson r#""\u12G4""# ==
  r"inline.json:1:2: syntax error: expected four hexadecimal digits after \u"
#guard showJson r#""ab\"# == "inline.json:1:1: syntax error: unterminated string"
#guard showJson r#""ab\n"# == "inline.json:1:1: syntax error: unterminated string"
def controlCharacter : String :=
  r"syntax error: a control character in a string; write it as an escape such as \n or \t"

#guard showJson "\"a\tb\"" == "inline.json:1:3: " ++ controlCharacter
#guard showJson "[\"a\nb\"]" == "inline.json:1:4: " ++ controlCharacter
#guard showBytes ⟨#[0x22, 0xFF, 0x22]⟩ == "inline.json:1:4: syntax error: invalid UTF-8"

#guard showJson "[1 2]" ==
  "inline.json:1:4: syntax error: expected ',' or ']' after an array item, found 2"
#guard showJson "[1 # note\n]" ==
  "inline.json:1:4: syntax error: expected ',' or ']' after an array item, found #"
#guard showJson "[1" == "inline.json:1:3: syntax error: " ++
  "expected ',' or ']' after an array item, found the end of the file"
#guard showJson "[1, 2,]" == "inline.json:1:7: syntax error: expected a JSON value, found ']'"
#guard showJson "{a: 1}" ==
  "inline.json:1:2: syntax error: expected a key in double quotes, found a"
#guard showJson r#"{"a": 1,}"# ==
  "inline.json:1:9: syntax error: expected a key in double quotes, found '}'"
#guard showJson r#"{"a" 1}"# == "inline.json:1:6: syntax error: expected ':' after the key, found 1"
#guard showJson r#"{"a": }"# == "inline.json:1:7: syntax error: expected a JSON value, found '}'"
#guard showJson "{} {}" ==
  "inline.json:1:4: syntax error: expected the end of the file after the JSON value, found '{'"
#guard showJson "" ==
  "inline.json:1:1: syntax error: expected a JSON value, found the end of the file"
#guard showJson "  \n " ==
  "inline.json:2:2: syntax error: expected a JSON value, found the end of the file"
#guard showJson "[truex]" == "inline.json:1:2: syntax error: expected a JSON value, found truex"
#guard showJson "nul" == "inline.json:1:1: syntax error: expected a JSON value, found nul"
#guard showJson "[\x0c]" == r"inline.json:1:2: syntax error: expected a JSON value, found '\x0c'"
#guard showJson "[가나다라마바사아자]" ==
  "inline.json:1:2: syntax error: expected a JSON value, found 가나다라마바사아자"
#guard showJson "[abcdefghijklmnopqrstuvwxyz]" ==
  "inline.json:1:2: syntax error: expected a JSON value, found abcdefghijklmnopqrst"

#guard showJson "[\"한국\", x]" == "inline.json:1:8: syntax error: expected a JSON value, found x"
#guard showJson "{\n  \"a\": [1,\n  2,,\n]}" ==
  "inline.json:3:5: syntax error: expected a JSON value, found ','"
#guard showJson "[1,\r\n 2\r\n 3]" ==
  "inline.json:3:2: syntax error: expected ',' or ']' after an array item, found 3"
#guard showJson "﻿[1 2]" ==
  "inline.json:1:4: syntax error: expected ',' or ']' after an array item, found 2"
#guard showJson "﻿{\"a\": 1}" == r#"{"a"@4: 1@9}@3"#

def keys (n : Nat) : String := ", ".intercalate ((List.range n).map fun k => s!"\"k{k}\": {k}")

#guard (fieldsOf ("{" ++ keys 30 ++ "}")).toList.map (·.1) == (List.range 30).map (s!"k{·}")
#guard showJson ("{" ++ keys 20 ++ ", \"k3\": 0}") ==
  s!"inline.json:1:{("{" ++ keys 20 ++ ", ").length + 1}: syntax error: duplicate key \"k3\""
#guard showJson ("{" ++ keys 16 ++ ", \"k0\": 0}") ==
  s!"inline.json:1:{("{" ++ keys 16 ++ ", ").length + 1}: syntax error: duplicate key \"k0\""
#guard showJson ("{" ++ keys 3 ++ ", \"k2\": 0}") ==
  s!"inline.json:1:{("{" ++ keys 3 ++ ", ").length + 1}: syntax error: duplicate key \"k2\""

def nested (n : Nat) (opening inner closing : String) : String :=
  String.join (List.replicate n opening) ++ inner ++ String.join (List.replicate n closing)

#guard accepted (nested 512 "[" "" "]")
#guard accepted (nested 512 "[" "1" "]")
#guard showJson (nested 513 "[" "" "]") ==
  "inline.json:1:513: syntax error: JSON nested deeper than 512 levels"
#guard accepted (nested 512 "{\"a\": " "1" "}")
#guard showJson (nested 513 "{\"a\": " "1" "}") ==
  s!"inline.json:1:{512 * 6 + 1}: syntax error: JSON nested deeper than 512 levels"
#guard accepted (nested 256 "[{\"a\": " "null" "}]")
#guard !accepted (nested 257 "[{\"a\": " "null" "}]")

#guard (Json.get? (fieldsOf r#"{"a": 1, "b": [true]}"#) "b").map render == some "[true@15]@14"
#guard (Json.get? (fieldsOf r#"{"a": 1, "b": [true]}"#) "a").map render == some "1@6"
#guard (Json.get? (fieldsOf r#"{"a": 1, "b": [true]}"#) "c").isNone
#guard itemsOf r#"[1, "a"]"# == ["1@1", "\"a\"@4"]
#guard itemsOf "[]" == []
#guard itemsOf "null" == []
#guard itemsOf "7" == ["7@0"]
#guard itemsOf "{}" == ["{}@0"]

#guard runOn r#"{"@id": 5}"# (Json.stringOf · "@id") ==
  "inline.json:1:1: error: @id must be a string, found an object"
#guard runOn "[\n  5]" (fun v => Json.stringOf (v.items.getD 0 v) "@id") ==
  "inline.json:2:3: error: @id must be a string, found a number"
#guard runOn r#"["x"]"# (fun v => Json.stringOf (v.items.getD 0 v) "@id") == "ok x"
#guard runOn "[\n  null]" (fun v => Json.boolOf (v.items.getD 0 v) "@protected") ==
  "inline.json:2:3: error: @protected must be true or false, found null"
#guard runOn "false" (Json.boolOf · "@protected") == "ok false"

end LeanoniaTest.Json
