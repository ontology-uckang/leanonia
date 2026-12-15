import Std.Data.HashSet
import Leanonia.Rdf

namespace Leanonia

inductive Json where
  | null (pos : Nat)
  | bool (pos : Nat) (b : Bool)
  | num (pos : Nat) (lexical : String)
  | str (pos : Nat) (s : String)
  | arr (pos : Nat) (items : Array Json)
  | obj (pos : Nat) (fields : Array (String × Nat × Json))
  deriving Inhabited

namespace Json
open Rdf

def pos : Json → Nat
  | .null p | .bool p _ | .num p _ | .str p _ | .arr p _ | .obj p _ => p

def kind : Json → String
  | .null _ => "null"
  | .bool _ _ => "a boolean"
  | .num _ _ => "a number"
  | .str _ _ => "a string"
  | .arr _ _ => "an array"
  | .obj _ _ => "an object"

def get? (fields : Array (String × Nat × Json)) (key : String) : Option Json :=
  (fields.find? (·.1 == key)).map (·.2.2)

def items : Json → Array Json
  | .arr _ xs => xs
  | .null _ => #[]
  | x => #[x]

def boolOf (v : Json) (what : String) : Parse Bool :=
  match v with
  | .bool _ b => pure b
  | v => invalidAt v.pos s!"{what} must be true or false, found {v.kind}"

def stringOf (v : Json) (what : String) : Parse String :=
  match v with
  | .str _ s => pure s
  | v => invalidAt v.pos s!"{what} must be a string, found {v.kind}"

partial def spaceEnd (src : ByteArray) (i : Nat) : Nat :=
  if i < src.size then
    let b := src.get! i
    if b == 32 || b == 10 || b == 13 || b == 9 then spaceEnd src (i + 1) else i
  else i

def skipSpace : Parse Unit := modify fun r => { r with pos := spaceEnd r.src r.pos }

def found (src : ByteArray) (i : Nat) : String :=
  let b := byteAt src i
  if i ≥ src.size then "the end of the file"
  else if is b '"' then "a string"
  else if "{}[],:".toList.any (is b ·) then s!"'{Char.ofNat b.toNat}'"
  else if b < 0x20 then (Char.ofNat b.toNat).quote
  else
    let stop := scanWhile (fun b => b > 0x20 && !"{}[],:\"".toList.any (is b ·)) src i
    match String.fromUTF8? (src.extract i stop) with
    | some s => (s.take 20).toString
    | none => s!"the byte {b}"

def failFound {α : Type} (expected : String) : Parse α := do
  let r ← get
  fail s!"{expected}, found {found r.src r.pos}"

def hex4 (src : ByteArray) (i : Nat) : Option Nat :=
  [0, 1, 2, 3].foldlM (fun n k => (hexValue (byteAt src (i + k))).map (n * 16 + ·)) 0

def escape (start : Nat) : Parse ByteArray := do
  let r ← get
  if r.pos + 1 ≥ r.src.size then failAt start "unterminated string"
  let e := byteAt r.src (r.pos + 1)
  let simple : Option Char :=
    if is e '"' then some '"' else if is e '\\' then some '\\' else if is e '/' then some '/'
    else if is e 'b' then some '\x08' else if is e 'f' then some '\x0c'
    else if is e 'n' then some '\n' else if is e 'r' then some '\r' else if is e 't' then some '\t'
    else none
  if let some c := simple then
    skipBytes 2
    return c.toString.toUTF8
  if !is e 'u' then fail s!"unknown escape \\{Char.ofNat (codePoint r.src (r.pos + 1)).1}"
  let some hi := hex4 r.src (r.pos + 2) | fail "expected four hexadecimal digits after \\u"
  if 0xDC00 ≤ hi && hi ≤ 0xDFFF then
    fail s!"\\u{Util.hex4 hi} is a low surrogate without a high one"
  if hi < 0xD800 || hi > 0xDBFF then
    skipBytes 6
    return (Char.ofNat hi).toString.toUTF8
  let lo := if is (byteAt r.src (r.pos + 6)) '\\' && is (byteAt r.src (r.pos + 7)) 'u' then
    hex4 r.src (r.pos + 8) else none
  match lo with
  | some lo =>
    if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
      skipBytes 12
      return (Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))).toString.toUTF8
    else fail s!"\\u{Util.hex4 hi} is a high surrogate without a low one after it"
  | none => fail s!"\\u{Util.hex4 hi} is a high surrogate without a low one after it"

partial def plainEnd (src : ByteArray) (i : Nat) : Nat :=
  if i < src.size then
    let b := src.get! i
    if b != 34 && b != 92 && b ≥ 0x20 then plainEnd src (i + 1) else i
  else i

partial def string : Parse String := do
  let (src, start) ← cursor
  let stop := plainEnd src (start + 1)
  if is (byteAt src stop) '"' then
    rewind (stop + 1)
    return ← text (src.extract (start + 1) stop)
  skipBytes 1
  let mut out := ByteArray.empty
  repeat
    let r ← get
    let stop := plainEnd r.src r.pos
    out := out ++ r.src.extract r.pos stop
    skipBytes (stop - r.pos)
    let b ← peek
    if ← atEnd then failAt start "unterminated string"
    else if is b '"' then
      skipBytes 1
      break
    else if is b '\\' then out := out ++ (← escape start)
    else fail "a control character in a string; write it as an escape such as \\n or \\t"
  text out

def number : Parse Json := do
  let r ← get
  let src := r.src
  let start := r.pos
  let digits := if is (byteAt src start) '-' then start + 1 else start
  let intEnd := scanWhile isDigit src digits
  if intEnd == digits then failAt digits "expected a digit"
  if is (byteAt src digits) '0' && intEnd > digits + 1 then
    failAt digits "a number cannot start with 0 followed by more digits"
  let fracEnd ← if is (byteAt src intEnd) '.' then do
      let e := scanWhile isDigit src (intEnd + 1)
      if e == intEnd + 1 then failAt (intEnd + 1) "expected a digit after '.'"
      pure e
    else pure intEnd
  let stop ← if is (byteAt src fracEnd) 'e' || is (byteAt src fracEnd) 'E' then do
      let sign := is (byteAt src (fracEnd + 1)) '+' || is (byteAt src (fracEnd + 1)) '-'
      let first := if sign then fracEnd + 2 else fracEnd + 1
      let e := scanWhile isDigit src first
      if e == first then failAt first "expected a digit in the exponent"
      pure e
    else pure fracEnd
  let lexical ← text (src.extract start stop)
  rewind stop
  return .num start lexical

def word (w : String) : Parse Bool := do
  let r ← get
  let bytes := w.toUTF8
  let same := (List.range bytes.size).all fun k => byteAt r.src (r.pos + k) == bytes.get! k
  let next := byteAt r.src (r.pos + bytes.size)
  if same && !(isLetter next || isDigit next) then
    skipBytes bytes.size
    return true
  return false

def maxDepth : Nat := 512

mutual

partial def value (depth : Nat) : Parse Json := do
  skipSpace
  let r ← get
  let pos := r.pos
  let b := byteAt r.src pos
  if (is b '{' || is b '[') && depth ≥ maxDepth then
    fail s!"JSON nested deeper than {maxDepth} levels"
  if is b '{' then object depth
  else if is b '[' then array depth
  else if is b '"' then return .str pos (← string)
  else if is b '-' || isDigit b then number
  else if ← word "true" then return .bool pos true
  else if ← word "false" then return .bool pos false
  else if ← word "null" then return .null pos
  else failFound "expected a JSON value"

partial def array (depth : Nat) : Parse Json := do
  let start := (← get).pos
  skipBytes 1
  skipSpace
  let mut items : Array Json := #[]
  if is (← peek) ']' then
    skipBytes 1
    return .arr start items
  repeat
    items := items.push (← value (depth + 1))
    skipSpace
    let b ← peek
    if is b ',' then skipBytes 1
    else if is b ']' then
      skipBytes 1
      break
    else failFound "expected ',' or ']' after an array item"
  return .arr start items

partial def object (depth : Nat) : Parse Json := do
  let start := (← get).pos
  skipBytes 1
  skipSpace
  let mut fields : Array (String × Nat × Json) := #[]
  let mut keys : Std.HashSet String := {}
  if is (← peek) '}' then
    skipBytes 1
    return .obj start fields
  repeat
    skipSpace
    let keyPos := (← get).pos
    if !is (← peek) '"' then failFound "expected a key in double quotes"
    let key ← string
    if fields.size < 16 then
      if fields.any (·.1 == key) then failAt keyPos s!"duplicate key \"{key}\""
    else
      if fields.size == 16 then keys := Std.HashSet.ofArray (fields.map (·.1))
      if keys.contains key then failAt keyPos s!"duplicate key \"{key}\""
      keys := keys.insert key
    skipSpace
    if !is (← peek) ':' then failFound "expected ':' after the key"
    skipBytes 1
    fields := fields.push (key, keyPos, ← value (depth + 1))
    skipSpace
    let b ← peek
    if is b ',' then skipBytes 1
    else if is b '}' then
      skipBytes 1
      break
    else failFound "expected ',' or '}' after an object entry"
  return .obj start fields

end

def document : Parse Json := do
  let v ← value 0
  skipSpace
  unless ← atEnd do failFound "expected the end of the file after the JSON value"
  return v

def bomEnd (src : ByteArray) : Nat :=
  if src.size ≥ 3 && src.get! 0 == 0xEF && src.get! 1 == 0xBB && src.get! 2 == 0xBF then 3 else 0

def parse (path : String) (src : ByteArray) : Except SyntaxError Json :=
  match document.run { src, path, file := 0, base := "", graphs := false, pos := bomEnd src } with
  | .ok v _ => .ok v
  | .error e _ => .error e

end Json

end Leanonia
