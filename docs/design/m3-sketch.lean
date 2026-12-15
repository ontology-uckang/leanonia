import Leanonia
import Plant
import Library
import Caffeine

namespace Leanonia.Rdf

inductive Node where
  | iri (i : IRI)
  | blank (name : String)
  deriving DecidableEq, Hashable, Repr, Inhabited

inductive Term where
  | node (n : Node)
  | typed (lexical : String) (datatype : IRI)
  | lang (lexical tag : String)
  deriving DecidableEq, Hashable, Repr, Inhabited

structure Quad where
  subject : Node
  predicate : IRI
  object : Term
  graph : Option Node
  deriving DecidableEq, Hashable, Repr, Inhabited

def rdf (s : String) : IRI := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ s⟩
def xsd (s : String) : IRI := ⟨"http://www.w3.org/2001/XMLSchema#" ++ s⟩

def Node.toIri : Node → IRI
  | .iri i => i
  | .blank name => ⟨"_:" ++ name⟩

def escapeIri (s : String) : String :=
  s.foldl (fun acc c =>
    if c.toNat ≤ 0x20 || ['<', '>', '"', '{', '}', '|', '^', '`', '\\'].contains c then
      acc ++ "\\u" ++ Util.hex4 c.toNat
    else acc.push c) ""

def escapeString (s : String) : String :=
  s.foldl (fun acc c => match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | c => acc.push c) ""

def Node.nquads : Node → String
  | .iri i => "<" ++ escapeIri i.val ++ ">"
  | .blank name => "_:" ++ name

def Term.nquads : Term → String
  | .node n => n.nquads
  | .typed s dt =>
    "\"" ++ escapeString s ++ "\"" ++
      (if dt == xsd "string" then "" else "^^<" ++ escapeIri dt.val ++ ">")
  | .lang s tag => "\"" ++ escapeString s ++ "\"@" ++ tag

def Quad.nquads (q : Quad) : String :=
  let graph := match q.graph with
    | some g => " " ++ g.nquads
    | none => ""
  s!"{q.subject.nquads} <{escapeIri q.predicate.val}> {q.object.nquads}{graph} ."

structure SyntaxError where
  file : String
  line : Nat

  column : Nat
  message : String
  deriving Inhabited, Repr

def SyntaxError.show (e : SyntaxError) : String :=
  s!"{e.file}:{e.line}:{e.column}: syntax error: {e.message}"

def byteAt (src : ByteArray) (i : Nat) : UInt8 := if i < src.size then src.get! i else 0

def is (b : UInt8) (c : Char) : Bool := b == c.toUInt8
def isAsciiDigit (c : Nat) : Bool := 0x30 ≤ c && c ≤ 0x39
def isDigit (b : UInt8) : Bool := isAsciiDigit b.toNat
def isLetter (b : UInt8) : Bool :=
  ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8) || ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8)

partial def scanWhile (p : UInt8 → Bool) (src : ByteArray) (i : Nat) : Nat :=
  if i < src.size && p (src.get! i) then scanWhile p src (i + 1) else i

partial def trimDots (src : ByteArray) (start stop : Nat) : Nat :=
  if stop > start && is (src.get! (stop - 1)) '.' then trimDots src start (stop - 1) else stop

@[inline] def codePoint (src : ByteArray) (i : Nat) : Nat × Nat :=
  let b := (byteAt src i).toNat
  let next (k : Nat) : Nat := (byteAt src (i + k)).toNat
  let follows (k : Nat) : Bool := next k / 64 == 2
  if b < 0x80 then (b, 1)
  else if b / 32 == 6 && follows 1 then ((b % 32) * 64 + next 1 % 64, 2)
  else if b / 16 == 14 && follows 1 && follows 2 then
    ((b % 16) * 4096 + (next 1 % 64) * 64 + next 2 % 64, 3)
  else if b / 8 == 30 && follows 1 && follows 2 && follows 3 then
    ((b % 8) * 262144 + (next 1 % 64) * 4096 + (next 2 % 64) * 64 + next 3 % 64, 4)
  else (0x110000, 1)

def pnCharsBaseRanges : List (Nat × Nat) :=
  [(0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x2FF), (0x370, 0x37D), (0x37F, 0x1FFF), (0x200C, 0x200D),
   (0x2070, 0x218F), (0x2C00, 0x2FEF), (0x3001, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFFFD),
   (0x10000, 0xEFFFF)]

def isPnCharsBase (c : Nat) : Bool :=
  if c < 0x80 then ('A'.toNat ≤ c && c ≤ 'Z'.toNat) || ('a'.toNat ≤ c && c ≤ 'z'.toNat)
  else pnCharsBaseRanges.any fun (lo, hi) => lo ≤ c && c ≤ hi

def isPnCharsU (c : Nat) : Bool := isPnCharsBase c || c == '_'.toNat

def isPnChars (c : Nat) : Bool :=
  isPnCharsU c || c == '-'.toNat || isAsciiDigit c || c == 0xB7 ||
    (0x300 ≤ c && c ≤ 0x36F) || (0x203F ≤ c && c ≤ 0x2040)

partial def nameEnd (src : ByteArray) (i stop : Nat) : Nat :=
  let (c, width) := codePoint src i
  if c == '.'.toNat then nameEnd src (i + 1) stop
  else if isPnChars c then nameEnd src (i + width) (i + width)
  else stop

def prefixEnd (src : ByteArray) (i : Nat) : Nat :=
  let (c, width) := codePoint src i
  if isPnCharsBase c then nameEnd src (i + width) (i + width) else i

def hasScheme (s : String) : Bool :=
  let bytes := s.toUTF8
  let stop := scanWhile (fun b => isLetter b || isDigit b || is b '+' || is b '-' || is b '.')
    bytes 1
  isLetter (byteAt bytes 0) && is (byteAt bytes stop) ':'

def removeDots (path : String) : String :=
  let segments := path.splitOn "/"
  let kept := segments.foldl (fun acc seg => match seg with
    | "." => acc
    | ".." => acc.dropLast
    | s => acc ++ [s]) []
  let joined := "/".intercalate kept
  let lead := if path.startsWith "/" && !joined.startsWith "/" then "/" else ""
  let trail := if (segments.getLast? == some "." || segments.getLast? == some "..") then "/" else ""
  lead ++ joined ++ trail

def beforeFirst (s : String) (c : Char) : String := (s.splitOn c.toString).headD s

def resolveIri (base ref : String) : String :=
  if hasScheme ref then ref
  else
    let scheme := beforeFirst base ':'
    let rest := (base.drop (scheme.length + 1)).toString
    let (authority, basePath) :=
      if rest.startsWith "//" then
        let afterSlashes := (rest.drop 2).toString
        let auth := beforeFirst afterSlashes '/'
        ("//" ++ auth, (afterSlashes.drop auth.length).toString)
      else ("", rest)
    let basePathNoFrag := beforeFirst basePath '#'
    let basePathOnly := beforeFirst basePathNoFrag '?'
    let head := scheme ++ ":" ++ authority

    let refPath := beforeFirst (beforeFirst ref '?') '#'
    let suffix := (ref.drop refPath.length).toString
    if ref.startsWith "//" then scheme ++ ":" ++ ref
    else if ref.isEmpty then head ++ basePathNoFrag
    else if ref.startsWith "#" then head ++ basePathNoFrag ++ ref
    else if ref.startsWith "?" then head ++ basePathOnly ++ ref
    else if ref.startsWith "/" then head ++ removeDots refPath ++ suffix
    else
      let dir := match basePathOnly.splitOn "/" with
        | [] | [_] => if authority.isEmpty then "" else "/"
        | parts => "/".intercalate parts.dropLast ++ "/"
      head ++ removeDots (dir ++ refPath) ++ suffix

structure Reader where
  src : ByteArray
  path : String

  file : Nat

  graphs : Bool
  base : String
  pos : Nat := 0
  prefixes : Std.HashMap String String := {}
  fresh : Nat := 0
  graph : Option Node := none
  quads : Array Quad := #[]

abbrev Parse := EStateM SyntaxError Reader

def lineColumn (src : ByteArray) (pos : Nat) : Nat × Nat := Id.run do
  let bom := src.size ≥ 3 && src.get! 0 == 0xEF && src.get! 1 == 0xBB && src.get! 2 == 0xBF
  let mut line := 1
  let mut column := 1
  for i in [(if bom then 3 else 0):min pos src.size] do
    let b := src.get! i
    if is b '\n' then
      line := line + 1
      column := 1
    else if b &&& 0xC0 != 0x80 then column := column + 1
  return (line, column)

def delimiters : List Char := ['<', '>', '"', '\'', '{', '}', '(', ')', '[', ']', ';', ',']

def found (src : ByteArray) (i : Nat) : String :=
  let b := byteAt src i
  let isDelimiter (b : UInt8) : Bool := delimiters.any (is b ·)
  if i ≥ src.size then "the end of the file"
  else if is b '"' then "a string"
  else if is b '\'' then "a string in single quotes"
  else if is b '<' then
    let close := scanWhile (fun b => !is b '>' && b > 0x20) src (i + 1)
    let stop := if is (byteAt src close) '>' then close + 1 else close
    (String.fromUTF8? (src.extract i stop)).getD "an IRI"
  else if isDelimiter b || is b '.' then s!"'{Char.ofNat b.toNat}'"
  else
    let stop := trimDots src i (scanWhile (fun b => b > 0x20 && !isDelimiter b) src i)
    (String.fromUTF8? (src.extract i (max stop (i + 1)))).getD s!"the byte {b}"

def fail {α : Type} (message : String) : Parse α := do
  let r ← get
  let (line, column) := lineColumn r.src r.pos
  throw { file := r.path, line, column, message }

def failFound {α : Type} (expected : String) : Parse α := do
  let r ← get
  fail s!"{expected}, found {found r.src r.pos}"

def rewind (pos : Nat) : Parse Unit := modify fun r => { r with pos }

@[inline] def cursor : Parse (ByteArray × Nat) := do
  let r ← get
  return (r.src, r.pos)

@[inline] def peek : Parse UInt8 := do return byteAt (← get).src (← get).pos
@[inline] def peekAt (k : Nat) : Parse UInt8 := do
  let r ← get
  return byteAt r.src (r.pos + k)
@[inline] def atEnd : Parse Bool := do return (← get).pos ≥ (← get).src.size
@[inline] def skipBytes (n : Nat) : Parse Unit := modify fun r => { r with pos := r.pos + n }

def text (bytes : ByteArray) : Parse String :=
  match String.fromUTF8? bytes with
  | some s => pure s
  | none => fail "invalid UTF-8"

partial def spaceEnd (src : ByteArray) (i : Nat) : Nat :=
  let b := byteAt src i
  if is b ' ' || is b '\t' || is b '\n' || is b '\r' then spaceEnd src (i + 1)
  else if is b '#' then spaceEnd src (scanWhile (fun b => !is b '\n' && !is b '\r') src i)
  else i

def skipSpace : Parse Unit := modify fun r => { r with pos := spaceEnd r.src r.pos }

def skipBlanks : Parse Unit :=
  modify fun r => { r with pos := scanWhile (fun b => is b ' ' || is b '\t') r.src r.pos }

def expect (c : Char) (context : String) : Parse Unit := do
  if is (← peek) c then skipBytes 1 else failFound s!"expected '{c}' {context}"

def emit (subject : Node) (predicate : IRI) (object : Term) : Parse Unit :=
  modify fun r => { r with quads := r.quads.push { subject, predicate, object, graph := r.graph } }

def freshBlank : Parse Node := modifyGet fun r =>
  (.blank s!"f{r.file}-{r.fresh}", { r with fresh := r.fresh + 1 })

def hexValue (b : UInt8) : Option Nat :=
  if isDigit b then some (b - '0'.toUInt8).toNat
  else if 'a'.toUInt8 ≤ b && b ≤ 'f'.toUInt8 then some (b - 'a'.toUInt8 + 10).toNat
  else if 'A'.toUInt8 ≤ b && b ≤ 'F'.toUInt8 then some (b - 'A'.toUInt8 + 10).toNat
  else none

def uchar : Parse ByteArray := do
  let marker ← peekAt 1
  let width := if is marker 'u' then 4 else if is marker 'U' then 8 else 0
  if width == 0 then fail "only \\u and \\U escapes are allowed here"
  let mut n := 0
  for k in [0:width] do
    match hexValue (← peekAt (2 + k)) with
    | some d => n := n * 16 + d
    | none =>
      skipBytes (2 + k)
      failFound "expected a hexadecimal digit"
  if n > 0x10FFFF || (0xD800 ≤ n && n ≤ 0xDFFF) then fail "the escape does not name a character"
  skipBytes (2 + width)
  return (Char.ofNat n).toString.toUTF8

def iriByteAllowed (b : UInt8) : Bool :=
  b > 0x20 && !is b '<' && !is b '"' && !is b '{' && !is b '}' && !is b '|' && !is b '^' &&
    !is b '`'

partial def iriRef : Parse String := do
  skipBytes 1
  let mut out := ByteArray.empty
  repeat
    let r ← get
    let stop := scanWhile (fun b => iriByteAllowed b && !is b '>' && !is b '\\') r.src r.pos
    out := out ++ r.src.extract r.pos stop
    skipBytes (stop - r.pos)
    let b ← peek
    if is b '>' then
      skipBytes 1
      break
    else if is b '\\' then out := out ++ (← uchar)
    else if ← atEnd then fail "unterminated IRI, expected '>'"
    else fail s!"{repr (Char.ofNat b.toNat)} is not allowed in an IRI"
  text out

def blankLabel : Parse Node := do
  skipBytes 2
  let (src, pos) ← cursor
  let (c, width) := codePoint src pos
  if !(isPnCharsU c || isAsciiDigit c) then failFound "expected a blank node label after _:"
  let stop := nameEnd src (pos + width) (pos + width)
  let label ← text (src.extract pos stop)
  skipBytes (stop - pos)
  return .blank s!"f{(← get).file}.{label}"

def echar (b : UInt8) : Option Char :=
  if is b 't' then some '\t' else if is b 'b' then some '\x08'
  else if is b 'n' then some '\n' else if is b 'r' then some '\r'
  else if is b 'f' then some '\x0c' else if is b '"' then some '"'
  else if is b '\'' then some '\'' else if is b '\\' then some '\\'
  else none

partial def quotedString (allowLong : Bool) : Parse String := do
  let start := (← get).pos
  let q ← peek
  let long := allowLong && (← peekAt 1) == q && (← peekAt 2) == q
  skipBytes (if long then 3 else 1)
  let mut out := ByteArray.empty
  repeat
    let r ← get
    let stop := scanWhile (fun b => b != q && !is b '\\' && !is b '\n' && !is b '\r') r.src r.pos
    out := out ++ r.src.extract r.pos stop
    skipBytes (stop - r.pos)
    let b ← peek
    if ← atEnd then
      rewind start
      fail "unterminated string"
    else if b == q then
      if !long then
        skipBytes 1
        break
      else if (← peekAt 1) == q && (← peekAt 2) == q then
        skipBytes 3
        break
      else
        out := out.push q
        skipBytes 1
    else if is b '\\' then
      let e ← peekAt 1
      if is e 'u' || is e 'U' then out := out ++ (← uchar)
      else match echar e with
        | some c =>
          out := out ++ c.toString.toUTF8
          skipBytes 2
        | none => fail s!"unknown escape \\{Char.ofNat e.toNat}"
    else if long then
      out := out.push b
      skipBytes 1
    else fail "line break in a string; use \\n or a triple-quoted string"
  text out

partial def subtagsEnd (src : ByteArray) (i : Nat) : Nat :=
  if is (byteAt src i) '-' && (isLetter (byteAt src (i + 1)) || isDigit (byteAt src (i + 1))) then
    subtagsEnd src (scanWhile (fun b => isLetter b || isDigit b) src (i + 1))
  else i

def langTag : Parse String := do
  skipBytes 1
  let (src, pos) ← cursor
  let first := scanWhile isLetter src pos
  if first == pos then failFound "expected a language tag after '@'"
  let stop := subtagsEnd src first
  let tag ← text (src.extract pos stop)
  skipBytes (stop - pos)
  if is (byteAt src stop) '-' && is (byteAt src (stop + 1)) '-' then
    fail "a directional language tag is RDF 1.2 syntax, which this version does not read"
  return tag

def ntIri (what : String) : Parse IRI := do
  let start := (← get).pos
  if !is (← peek) '<' then failFound s!"expected {what}"
  let s ← iriRef
  if !hasScheme s then
    rewind start
    fail s!"<{s}> is relative; N-Triples and N-Quads need absolute IRIs"
  return ⟨s⟩

def ntNode (what : String) : Parse Node := do
  if is (← peek) '_' && is (← peekAt 1) ':' then blankLabel
  else if is (← peek) '<' then return .iri (← ntIri what)
  else failFound s!"expected {what}"

def ntObject : Parse Term := do
  if !is (← peek) '"' then return .node (← ntNode "an IRI, a blank node or a literal as the object")
  if is (← peekAt 1) '"' && is (← peekAt 2) '"' then fail "a triple-quoted string needs a .ttl or .trig file"
  let s ← quotedString false
  if is (← peek) '@' then return .lang s (← langTag)
  else if is (← peek) '^' && is (← peekAt 1) '^' then
    skipBytes 2
    return .typed s (← ntIri "a datatype IRI after '^^'")
  else return .typed s (xsd "string")

partial def ntDocument : Parse Unit := do
  skipSpace
  if ← atEnd then return
  let subject ← ntNode "an IRI or a blank node as the subject"
  skipBlanks
  let predicate ← ntIri "an IRI as the predicate"
  skipBlanks
  let object ← ntObject
  skipBlanks
  let named := is (← peek) '<' || (is (← peek) '_' && is (← peekAt 1) ':')
  let graph ← if !named then pure none
    else if (← get).graphs then some <$> ntNode "an IRI or a blank node as the graph name"
    else fail "a graph name needs an .nq file; N-Triples has three terms"
  skipBlanks
  expect '.' "at the end of the statement"
  skipBlanks
  if is (← peek) '#' then
    modify fun r => { r with pos := scanWhile (fun b => !is b '\n' && !is b '\r') r.src r.pos }
  unless (← atEnd) || is (← peek) '\n' || is (← peek) '\r' do
    failFound "expected the end of the line after '.'"
  modify fun r => { r with quads := r.quads.push { subject, predicate, object, graph } }
  ntDocument

def runReader (document : Parse Unit) (graphs : Bool) (file : Nat) (path base : String)
    (src : ByteArray) : Except SyntaxError (Array Quad) :=
  let bom := src.size ≥ 3 && src.get! 0 == 0xEF && src.get! 1 == 0xBB && src.get! 2 == 0xBF
  match document.run { src, path, file, base, graphs, pos := if bom then 3 else 0 } with
  | .ok _ r => .ok r.quads
  | .error e _ => .error e

end Leanonia.Rdf

namespace Leanonia.Rdf

def resolve (ref : String) : Parse IRI := do return ⟨resolveIri (← get).base ref⟩

def localEscapes : List Char := "_~.-!$&'()*+,;=/?#@%".toList

partial def localRunEnd (src : ByteArray) (i stop : Nat) : Nat :=
  let (c, width) := codePoint src i
  if c == '.'.toNat then localRunEnd src (i + 1) stop
  else if isPnChars c || c == ':'.toNat then localRunEnd src (i + width) (i + width)
  else stop

partial def localName : Parse String := do
  let mut out := ByteArray.empty
  let mut first := true
  repeat
    let (src, pos) ← cursor
    let dotsEnd := if first then pos else scanWhile (is · '.') src pos
    let (c, width) := codePoint src dotsEnd
    let after := byteAt src (dotsEnd + 1)
    if c == ':'.toNat || (if first then isPnCharsU c || isAsciiDigit c else isPnChars c) then
      let stop := localRunEnd src (dotsEnd + width) (dotsEnd + width)
      out := out ++ src.extract pos stop
      skipBytes (stop - pos)
    else if c == '%'.toNat then
      if (hexValue after).isNone || (hexValue (byteAt src (dotsEnd + 2))).isNone then
        skipBytes (dotsEnd - pos)
        fail "expected two hexadecimal digits after '%'"
      out := out ++ src.extract pos (dotsEnd + 3)
      skipBytes (dotsEnd + 3 - pos)
    else if c == '\\'.toNat && localEscapes.any (is after ·) then
      out := (out ++ src.extract pos dotsEnd).push after
      skipBytes (dotsEnd + 2 - pos)
    else break
    first := false
  text out

inductive Word where
  | iri (i : IRI)
  | keyword (w : String)

def word : Parse Word := do
  let (src, start) ← cursor
  if is (byteAt src start) '<' then return .iri (← resolve (← iriRef))
  let stop := prefixEnd src start
  let pfx ← text (src.extract start stop)
  skipBytes (stop - start)
  if !is (byteAt src stop) ':' then return .keyword pfx
  skipBytes 1
  let name ← localName
  match (← get).prefixes.get? pfx with
  | some ns => return .iri ⟨ns ++ name⟩
  | none =>
    rewind start
    fail s!"undefined prefix '{pfx}:'"

def exponentEnd? (src : ByteArray) (i : Nat) : Option Nat :=
  if is (byteAt src i) 'e' || is (byteAt src i) 'E' then
    let digits := if is (byteAt src (i + 1)) '+' || is (byteAt src (i + 1)) '-' then i + 2 else i + 1
    if isDigit (byteAt src digits) then some (scanWhile isDigit src digits) else none
  else none

def numberLiteral : Parse Term := do
  let r ← get
  let src := r.src
  let signEnd := if is (byteAt src r.pos) '+' || is (byteAt src r.pos) '-' then r.pos + 1 else r.pos
  let intEnd := scanWhile isDigit src signEnd
  let whole := intEnd > signEnd
  let fracEnd :=
    if is (byteAt src intEnd) '.' && isDigit (byteAt src (intEnd + 1)) then
      scanWhile isDigit src (intEnd + 1)
    else if whole && is (byteAt src intEnd) '.' && (exponentEnd? src (intEnd + 1)).isSome then
      intEnd + 1
    else intEnd
  let dotted := fracEnd > intEnd
  if !whole && !dotted then failFound "expected a number"
  let (stop, datatype) := match exponentEnd? src fracEnd with
    | some e => (e, "double")
    | none => (fracEnd, if dotted then "decimal" else "integer")
  let lexical ← text (src.extract r.pos stop)
  skipBytes (stop - r.pos)
  return .typed lexical (xsd datatype)

def collectionList (items : Array Term) : Parse Node := do
  if items.isEmpty then return .iri (rdf "nil")
  let cells ← items.mapM fun _ => freshBlank
  for k in [0:items.size] do
    emit cells[k]! (rdf "first") items[k]!
    emit cells[k]! (rdf "rest") (.node (if k + 1 < cells.size then cells[k + 1]! else .iri (rdf "nil")))
  return cells[0]!

mutual

partial def term (what : String) : Parse Term := do
  let b ← peek
  if is b '<' && is (← peekAt 1) '<' then fail "'<<' is RDF 1.2 syntax, which this version does not read"
  else if is b '_' && is (← peekAt 1) ':' then return .node (← blankLabel)
  else if is b '[' then return .node (← propertyListNode)
  else if is b '(' then return .node (← collectionNode)
  else if is b '"' || is b '\'' then
    let s ← quotedString true
    if is (← peek) '@' then return .lang s (← langTag)
    else if is (← peek) '^' && is (← peekAt 1) '^' then
      skipBytes 2
      let start := (← get).pos
      match ← word with
      | .iri datatype => return .typed s datatype
      | .keyword _ =>
        rewind start
        failFound "expected a datatype IRI after '^^'"
    else return .typed s (xsd "string")
  else if isDigit b || is b '+' || is b '-' || (is b '.' && isDigit (← peekAt 1)) then
    numberLiteral
  else
    let start := (← get).pos
    match ← word with
    | .iri i => return .node (.iri i)
    | .keyword "true" => return .typed "true" (xsd "boolean")
    | .keyword "false" => return .typed "false" (xsd "boolean")
    | .keyword _ =>
      rewind start
      failFound s!"expected {what}"

partial def propertyListNode : Parse Node := do
  skipBytes 1
  skipSpace
  let node ← freshBlank
  if !is (← peek) ']' then
    predicateObjectList node
    skipSpace
  expect ']' "to close the blank node"
  return node

partial def collectionNode : Parse Node := do
  skipBytes 1
  skipSpace
  let mut items := #[]
  while !is (← peek) ')' do
    if ← atEnd then failFound "expected ')' to close the collection"
    items := items.push (← term "an object")
    skipSpace
  skipBytes 1
  collectionList items

partial def predicateObjectList (subject : Node) : Parse Unit := do
  repeat
    let predicate ← verb
    skipSpace
    objectList subject predicate
    skipSpace
    if !is (← peek) ';' then break
    while is (← peek) ';' do
      skipBytes 1
      skipSpace
    let b ← peek
    if is b '.' || is b ']' || is b '}' || (← atEnd) then break

partial def verb : Parse IRI := do
  let start := (← get).pos
  match ← word with
  | .iri i => return i
  | .keyword "a" => return rdf "type"
  | .keyword _ =>
    rewind start
    failFound "expected a predicate"

partial def objectList (subject : Node) (predicate : IRI) : Parse Unit := do
  repeat
    emit subject predicate (← term "an object")
    skipSpace
    if !is (← peek) ',' then break
    skipBytes 1
    skipSpace

end

def subject : Parse Node := do
  let start := (← get).pos
  match ← term "a subject" with
  | .node n => return n
  | _ =>
    rewind start
    failFound "expected a subject"

def standaloneAt : Parse Bool := do
  let r ← get
  return is (byteAt r.src r.pos) '[' && !is (byteAt r.src (spaceEnd r.src (r.pos + 1))) ']'

def triplesAfter (subject : Node) (standalone : Bool) : Parse Unit := do
  skipSpace
  let b ← peek
  if !(standalone && (is b '.' || is b '}')) then predicateObjectList subject

def graphLabel : Parse Node := do
  let start := (← get).pos
  if is (← peek) '(' || (← standaloneAt) then failFound "expected a graph name"
  match ← term "a graph name" with
  | .node n => return n
  | _ =>
    rewind start
    failFound "expected a graph name"

def keywordAt (kw : String) (exact : Bool := false) : Parse Bool := do
  let (src, pos) ← cursor
  let lower (b : UInt8) : UInt8 := if !exact && 'A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8 then b + 32 else b
  let (same, stop) := kw.foldl (fun (same, i) c => (same && lower (byteAt src i) == c.toUInt8, i + 1))
    (true, pos)
  let (next, _) := codePoint src stop
  return same && !(isPnChars next || next == ':'.toNat)

def prefixDirective : Parse Unit := do
  skipSpace
  let r ← get
  let stop := prefixEnd r.src r.pos
  if !is (byteAt r.src stop) ':' then failFound "expected a prefix such as ex: after the directive"
  let pfx ← text (r.src.extract r.pos stop)
  skipBytes (stop + 1 - r.pos)
  skipSpace
  if !is (← peek) '<' then failFound s!"expected the namespace IRI of '{pfx}:'"
  let ns ← resolve (← iriRef)
  modify fun r => { r with prefixes := r.prefixes.insert pfx ns.val }

def baseDirective : Parse Unit := do
  skipSpace
  if !is (← peek) '<' then failFound "expected the base IRI"
  let b ← resolve (← iriRef)
  modify fun r => { r with base := b.val }

partial def graphBlock (graph : Option Node) : Parse Unit := do
  skipSpace
  expect '{' "to open the graph"
  modify fun r => { r with graph }
  repeat
    skipSpace
    if is (← peek) '}' then break
    let standalone ← standaloneAt
    triplesAfter (← subject) standalone
    skipSpace
    if is (← peek) '.' then skipBytes 1
    else if !is (← peek) '}' then failFound "expected '.' or '}' after the triples"
  skipBytes 1
  modify fun r => { r with graph := none }

partial def turtleDocument : Parse Unit := do
  skipSpace
  if ← atEnd then return
  let b ← peek
  let graphs := (← get).graphs
  if is b '@' then
    if ← keywordAt "@prefix" (exact := true) then
      skipBytes 7
      prefixDirective
      skipSpace
      expect '.' "after @prefix"
    else if ← keywordAt "@base" (exact := true) then
      skipBytes 5
      baseDirective
      skipSpace
      expect '.' "after @base"
    else failFound "expected @prefix or @base"
  else if ← keywordAt "prefix" then
    skipBytes 6
    prefixDirective
  else if ← keywordAt "base" then
    skipBytes 4
    baseDirective
  else if ← keywordAt "graph" then
    if !graphs then fail "GRAPH needs a .trig file"
    skipBytes 5
    skipSpace
    graphBlock (some (← graphLabel))
  else if ← keywordAt "version" then
    fail "VERSION is RDF 1.2 syntax, which this version does not read"
  else if is b '{' then
    if !graphs then fail "a graph block needs a .trig file"
    graphBlock none
  else
    let start := (← get).pos
    let standalone ← standaloneAt
    let subject ← subject
    skipSpace
    if graphs && is (← peek) '{' then
      if standalone || is b '(' then
        rewind start
        fail "a graph name is an IRI, a blank node label or []"
      graphBlock (some subject)
    else
      triplesAfter subject standalone
      skipSpace
      expect '.' "at the end of the triples"
  turtleDocument

end Leanonia.Rdf

namespace Leanonia.Import
open Rdf

def hrdf (s : String) : IRI := ⟨"http://example.org/hrdf-core#" ++ s⟩
def qudt (s : String) : IRI := ⟨"http://qudt.org/schema/qudt/" ++ s⟩

inductive Format where
  | nTriples | nQuads | turtle | trig
  deriving DecidableEq, Repr

def Format.ofPath (path : String) : Option Format :=
  let p := path.toLower
  if p.endsWith ".nt" then some .nTriples
  else if p.endsWith ".nq" then some .nQuads
  else if p.endsWith ".ttl" then some .turtle
  else if p.endsWith ".trig" then some .trig
  else none

def parse (format : Format) (file : Nat) (path base : String) (src : ByteArray) :
    Except SyntaxError (Array Quad) :=
  match format with
  | .nTriples => runReader ntDocument false file path base src
  | .nQuads => runReader ntDocument true file path base src
  | .turtle => runReader turtleDocument false file path base src
  | .trig => runReader turtleDocument true file path base src

structure Input where
  files : List String

  quads : Array Quad

inductive ReadError where
  | unreadable (path message : String)
  | unknownFormat (path : String)
  | syntax (e : SyntaxError)

def ReadError.show : ReadError → String
  | .unreadable path message => s!"{path}: cannot read the file: {message}"
  | .unknownFormat path => s!"{path}: unknown format (use .nt, .nq, .ttl or .trig)"
  | .syntax e => e.show

def dedup (quads : Array Quad) : Array Quad := Id.run do
  let mut seen : Std.HashSet Quad := Std.HashSet.emptyWithCapacity quads.size
  let mut out : Array Quad := Array.mkEmpty quads.size
  for q in quads do
    if !seen.contains q then
      seen := seen.insert q
      out := out.push q
  return out

def fileIri (path : System.FilePath) : IO String := do
  let cwd ← IO.currentDir
  let full := if path.isAbsolute then path else cwd / path
  let slashed := full.toString.map fun c => if c == '\\' then '/' else c
  let escaped := slashed.foldl (fun acc c =>
    if c.toNat ≤ 0x20 || "<>\"{}|^`%".contains c then acc ++ "%" ++ ((Util.hex4 c.toNat).drop 2).toString
    else acc.push c) ""
  return (if escaped.startsWith "/" then "file://" else "file:///") ++ escaped

def read (paths : List String) : IO (Except (List ReadError) Input) := do
  let mut all : Array Quad := #[]
  let mut errors : Array ReadError := #[]
  for (path, k) in paths.zipIdx do
    let some format := Format.ofPath path
      | errors := errors.push (.unknownFormat path)
    match ← (IO.FS.readBinFile path).toBaseIO with
    | .error e => errors := errors.push (.unreadable path (toString e))
    | .ok bytes =>
      match parse format (k + 1) path (← fileIri path) bytes with
      | .ok quads => all := all ++ quads
      | .error e => errors := errors.push (.syntax e)
  if errors.isEmpty then return .ok { files := paths, quads := dedup all }
  else return .error errors.toList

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
    (natOf (whole ++ frac) |>.orElse fun _ => if whole.isEmpty then natOf frac else none).map
      fun m => { mantissa := if negative then -(m : Int) else m, scale := frac.length }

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

def datatypes : List (String × (String → Option Literal)) := [
  ("string", fun s => some (.string s)),
  ("boolean", fun s => (parseBoolean s).map .boolean),
  ("integer", fun s => (parseInteger s).map .integer),
  ("decimal", fun s => (parseDecimal s).map .decimal),
  ("date", fun s => ((parseDate s).filter Date.valid).map .date) ]

def literal (lexical : String) (datatype : IRI) : Literal :=
  match datatypes.find? (fun (name, _) => xsd name == datatype) with
  | some (_, read) => (read lexical).getD (.raw lexical datatype)
  | none => .raw lexical datatype

def valueOf : Term → Value IRI
  | .node n => .node n.toIri
  | .typed lexical datatype => .lit (literal lexical datatype)
  | .lang lexical tag => .lit (.langString lexical tag)

def amountOf : Term → Option Decimal
  | .typed s dt =>
    if dt == xsd "integer" then (parseInteger s).map fun i => ⟨i, 0⟩
    else if dt == xsd "decimal" then parseDecimal s
    else if dt == xsd "double" then parseDouble s
    else none
  | _ => none

def nodeOf? : Term → Option Node
  | .node n => some n
  | _ => none

structure Index where
  voids : Std.HashSet Node := {}
  unknowns : Std.HashSet Node := {}
  amounts : Std.HashMap Node (Array Term) := {}
  units : Std.HashMap Node (Array Term) := {}
  objects : Std.HashSet Node := {}

def Index.build (quads : Array Quad) : Index :=
  quads.foldl (fun ix q =>
    let ix := match q.object with
      | .node n => { ix with objects := ix.objects.insert n }
      | _ => ix
    if q.predicate == rdf "type" && q.object == .node (.iri (hrdf "Void")) then
      { ix with voids := ix.voids.insert q.subject }
    else if q.predicate == rdf "type" && q.object == .node (.iri (hrdf "Unknown")) then
      { ix with unknowns := ix.unknowns.insert q.subject }
    else if q.predicate == qudt "numericValue" then
      { ix with amounts := ix.amounts.alter q.subject fun ts => some ((ts.getD #[]).push q.object) }
    else if q.predicate == qudt "unit" then
      { ix with units := ix.units.alter q.subject fun ts => some ((ts.getD #[]).push q.object) }
    else ix) {}

def Index.isValueNode (ix : Index) (n : Node) : Bool :=
  ix.objects.contains n && (ix.amounts.contains n || ix.units.contains n)

def Index.quantity? (ix : Index) (n : Node) : Option Literal :=
  let amounts := ix.amounts.getD n #[]
  let units := ix.units.getD n #[]
  if amounts.isEmpty && units.isEmpty then none
  else
    let unit := match units.toList with
      | [.node u] => some u.toIri
      | _ => none
    let shown := match amounts.toList with
      | t :: _ => match valueOf t with
        | .lit l => l
        | .node i => .raw i.val (qudt "numericValue")
      | [] => .raw "" (qudt "numericValue")
    match amounts.toList.map amountOf, unit with
    | [some d], some u => some (.quantity ⟨d, u⟩)
    | _, _ => some (.rawQuantity shown unit)

def Index.cell (ix : Index) : Term → Slot IRI (Value IRI)
  | .node n =>
    if n == .iri (hrdf "Absent") then .absent
    else if ix.voids.contains n then .void n.toIri
    else if ix.unknowns.contains n then
      .unknown (match n with
        | .iri i => some i
        | .blank _ => none)
    else match ix.quantity? n with
      | some l => .filled (.lit l)
      | none => .filled (.node n.toIri)
  | t => .filled (valueOf t)

inductive Position where
  | type | predicate
  deriving DecidableEq, Hashable, Repr

def Position.name : Position → String
  | .type => "type"
  | .predicate => "predicate"

inductive Issue (O : Ontology) where

  | unknown (position : Position) (iri : IRI)

  | foreign (position : Position) (iri : IRI) (owner : Context O.Aspect)

  | unknownGraph (graph : IRI) (quads : Nat)

  | malformed (message : String)

structure Diagnostic (O : Ontology) where

  context : Option (Context O.Aspect)

  entity : IRI
  issue : Issue O

structure Entity (S : Schema) where
  subject : IRI
  types : Array S.Class := #[]
  stmts : Array (Stmt S) := #[]

def markerTypes : List IRI := [hrdf "Void", hrdf "Unknown", hrdf "Event"]
def eventPredicates : List IRI :=
  [hrdf "fills", hrdf "with", hrdf "begins", hrdf "ends", hrdf "status"]

def owners (O : Ontology) : Std.HashMap IRI (Context O.Aspect) :=
  O.contexts.foldl (fun m c =>
    let S := O.schemaOf c
    let m := S.classes.foldl (fun m k => m.insert (S.classIri k) c) m
    S.properties.foldl (fun m p => m.insert (S.propertyIri p) c) m) {}

def convert (O : Ontology) (ix : Index) (owner : Std.HashMap IRI (Context O.Aspect))
    (c : Context O.Aspect) (quads : Array Quad) :
    List (Entry (O.schemaOf c)) × Array (Diagnostic O) := Id.run do
  let S := O.schemaOf c
  let classOf : Std.HashMap IRI S.Class := S.classes.foldl (fun m k => m.insert (S.classIri k) k) {}
  let propertyOf : Std.HashMap IRI S.Property :=
    S.properties.foldl (fun m p => m.insert (S.propertyIri p) p) {}

  let mut rows : Array (Entity S) := #[]
  let mut index : Std.HashMap Node Nat := {}
  let mut accepts : Array (Entry S) := #[]
  let mut diagnostics : Array (Diagnostic O) := #[]
  for q in quads do
    let entity := q.subject.toIri
    let vocabulary (position : Position) (i : IRI) : Diagnostic O :=
      { context := some c, entity
        issue := match owner.get? i with
          | some o => .foreign position i o
          | none => .unknown position i }
    let malformed (message : String) : Diagnostic O :=
      { context := some c, entity, issue := .malformed message }
    let mut change : Option (Entity S → Entity S) := none
    if q.predicate == rdf "type" then
      match q.object with
      | .node (.iri i) =>
        if markerTypes.contains i || (i == qudt "QuantityValue" && ix.isValueNode q.subject) then
          continue
        match classOf.get? i with
        | some k => change := some fun e => { e with types := e.types.push k }
        | none => diagnostics := diagnostics.push (vocabulary .type i)
      | _ => diagnostics := diagnostics.push (malformed "rdf:type needs a class IRI")
    else if q.predicate == hrdf "accepts" && ix.voids.contains q.subject then
      match q.object with
      | .node (.iri i) =>
        match classOf.get? i with
        | some k => accepts := accepts.push (.accepts entity [k])
        | none => diagnostics := diagnostics.push (vocabulary .type i)
      | _ => diagnostics := diagnostics.push (malformed "hrdf:accepts needs a class IRI")
    else if eventPredicates.contains q.predicate then continue
    else if (q.predicate == qudt "numericValue" || q.predicate == qudt "unit") &&
        ix.isValueNode q.subject then continue
    else
      match propertyOf.get? q.predicate with
      | some p => change := some fun e => { e with stmts := e.stmts.push (.raw p (ix.cell q.object)) }
      | none => diagnostics := diagnostics.push (vocabulary .predicate q.predicate)
    if let some f := change then
      let k := index.getD q.subject rows.size
      if k == rows.size then
        rows := rows.push { subject := entity }
        index := index.insert q.subject k
      rows := rows.modify k f
  let nodes := rows.toList.map fun e => Entry.node e.subject e.types.toList e.stmts.toList
  return (nodes ++ accepts.toList, diagnostics)

structure EventParts where
  fills : Array Term := #[]
  withs : Array Term := #[]
  begins : Array Term := #[]
  ends : Array Term := #[]
  statuses : Array Term := #[]

def events (O : Ontology) (ix : Index) (quads : Array Quad) :
    List (Event IRI) × List (IRI × Status) × Array (Diagnostic O) := Id.run do
  let mut parts : Std.HashMap Node EventParts := {}
  let mut order : Array Node := #[]
  for q in quads do
    let isEvent := q.predicate == rdf "type" && q.object == .node (.iri (hrdf "Event"))
    if !(isEvent || eventPredicates.contains q.predicate) then continue
    if !parts.contains q.subject then order := order.push q.subject
    let p := parts.getD q.subject {}
    let p :=
      if q.predicate == hrdf "fills" then { p with fills := p.fills.push q.object }
      else if q.predicate == hrdf "with" then { p with withs := p.withs.push q.object }
      else if q.predicate == hrdf "begins" then { p with begins := p.begins.push q.object }
      else if q.predicate == hrdf "ends" then { p with ends := p.ends.push q.object }
      else if q.predicate == hrdf "status" then { p with statuses := p.statuses.push q.object }
      else p
    parts := parts.insert q.subject p
  let mut evs : Array (Event IRI) := #[]
  let mut statuses : Array (IRI × Status) := #[]
  let mut diagnostics : Array (Diagnostic O) := #[]
  for n in order do
    let p := parts.getD n {}
    let id := n.toIri
    let bad (message : String) : Diagnostic O :=
      { context := none, entity := id, issue := .malformed message }
    let fills ← match p.fills.toList, p.withs.toList with
      | [], [] => pure []
      | [.node v], [x] => pure [(v.toIri, match ix.cell x with
          | .filled value => value
          | _ => valueOf x)]
      | [_], [_] =>
        diagnostics := diagnostics.push (bad "hrdf:fills needs a node, not a literal")
        pure []
      | fs, ws =>
        diagnostics := diagnostics.push (bad
          s!"an event fills one slot with one value; found {fs.length} hrdf:fills and {ws.length} hrdf:with")
        pure []
    for (name, ts) in [("hrdf:begins", p.begins), ("hrdf:ends", p.ends)] do
      if ts.any fun t => (nodeOf? t).isNone then
        diagnostics := diagnostics.push (bad s!"{name} needs a node, not a literal")
    let iris (ts : Array Term) : List IRI := ts.toList.filterMap fun t => (nodeOf? t).map Node.toIri
    evs := evs.push { id, fills, begins := iris p.begins, ends := iris p.ends }
    for s in p.statuses do
      if s == .node (.iri (hrdf "Committed")) then statuses := statuses.push (id, .committed)
      else if s == .node (.iri (hrdf "Aborted")) then statuses := statuses.push (id, .aborted)
      else diagnostics := diagnostics.push (bad "hrdf:status must be hrdf:Committed or hrdf:Aborted")
  return (evs.toList, statuses.toList, diagnostics)

structure Imported (O : Ontology) where
  records : Records O
  diagnostics : Array (Diagnostic O)

  quads : Nat

  contexts : List (Context O.Aspect)

def lookupAspect {O : Ontology} :
    List ((a : O.Aspect) × List (Entry (O.schema a))) → (a : O.Aspect) → List (Entry (O.schema a))
  | [], _ => []
  | ⟨b, es⟩ :: rest, a => if h : b = a then h ▸ es else lookupAspect rest a

def records (O : Ontology) (input : Input) : Imported O := Id.run do
  let owner := owners O
  let rank : Std.HashMap IRI Nat :=
    O.aspects.zipIdx.foldl (fun m (a, k) => m.insert (O.graphIri a) (k + 1)) {}
  let mut parts : Array (Array Quad) := Array.replicate (O.aspects.length + 1) #[]
  let mut known : Array Quad := #[]
  let mut graphs : Array (IRI × IRI) := #[]
  let mut graphQuads : Std.HashMap IRI Nat := {}
  for q in input.quads do
    let k? := match q.graph with
      | none => some 0
      | some g => rank.get? g.toIri
    match k?, q.graph with
    | some k, _ =>
      parts := parts.modify k (·.push q)
      known := known.push q
    | none, g =>
      let g := (g.map Node.toIri).getD default
      let n := graphQuads.getD g 0
      if n == 0 then graphs := graphs.push (g, q.subject.toIri)
      graphQuads := graphQuads.insert g (n + 1)
  let ix := Index.build known
  let (base, baseDiagnostics) := convert O ix owner .base parts[0]!
  let aspectParts : List (((a : O.Aspect) × List (Entry (O.schema a))) × Array (Diagnostic O)) :=
    O.aspects.zipIdx.map fun (a, k) =>
      let (entries, ds) := convert O ix owner (.aspect a) parts[k + 1]!
      (⟨a, entries⟩, ds)
  let (evs, statuses, eventDiagnostics) := events O ix known
  let graphDiagnostics : Array (Diagnostic O) := graphs.map fun (g, first) =>
    { context := none, entity := first, issue := .unknownGraph g (graphQuads.getD g 0) }
  return {
    records := { base, aspects := lookupAspect (aspectParts.map (·.1)), events := evs, statuses }
    diagnostics := baseDiagnostics ++ (aspectParts.map (·.2)).foldl (· ++ ·) #[] ++
      eventDiagnostics ++ graphDiagnostics
    quads := input.quads.size
    contexts := O.contexts.zipIdx.filterMap fun (c, k) => if parts[k]!.isEmpty then none else some c }

end Leanonia.Import

namespace Leanonia.Util

def thousands (n : Nat) : String :=
  if n < 1000 then toString n else thousands (n / 1000) ++ "," ++ zeroPad 3 (n % 1000)

def count (n : Nat) (one many : String) : String :=
  if n = 1 then s!"1 {one}" else s!"{thousands n} {many}"

end Leanonia.Util

namespace Leanonia.M3
open Import

structure ReadLine where
  quads : Nat
  contexts : List String
  unknownGraphs : Nat

structure VocabRow where
  contextRank : Nat
  context : String
  iri : IRI
  usedAs : String
  uses : Nat
  entity : IRI

structure Report extends Leanonia.Report where
  read : Option ReadLine := none
  unknown : Option (List VocabRow) := none

def contextLabel (O : Ontology) : Option (Context O.Aspect) → Nat × String
  | some c => (O.contexts.idxOf c, O.contextName c)
  | none => (O.contexts.length, "-")

def usedAs {O : Ontology} (position : Position) : Option (Context O.Aspect) → String
  | some owner => s!"{position.name}, declared in {O.contextName owner}"
  | none => position.name

def Report.addImport {O : Ontology} (r : Report) (imported : Imported O) (strict : Bool) :
    Report := Id.run do
  let short := Util.abbreviate O.prefixes
  let mut rows : Array Row := #[]
  let mut strictSeen : Std.HashSet (Nat × String × String × String) := {}
  let mut vocab : Array VocabRow := #[]
  let mut vocabIndex : Std.HashMap (Nat × String × String) Nat := {}
  let mut unknownGraphs := 0
  for dg in imported.diagnostics do
    let (contextRank, context) := contextLabel O dg.context
    let row (entity : IRI) (rule detail : String) : Row :=
      { contextRank, context, entity, ruleRank := 0, rule, detail }
    match dg.issue with
    | .malformed message => rows := rows.push (row dg.entity "import" message)
    | .unknownGraph g n =>
      unknownGraphs := unknownGraphs + 1
      if strict then
        rows := rows.push
          (row g "vocabulary" s!"unknown graph, {Util.count n "quad" "quads"} not checked")
      else vocab := vocab.push { contextRank, context, iri := g, usedAs := "graph", uses := n
                                 entity := dg.entity }
    | .unknown position iri | .foreign position iri _ =>
      let owner := match dg.issue with
        | .foreign _ _ o => some o
        | _ => none
      let used := usedAs position owner
      if strict then
        if !strictSeen.contains (contextRank, dg.entity.val, used, iri.val) then
          strictSeen := strictSeen.insert (contextRank, dg.entity.val, used, iri.val)
          let declared := (owner.map fun o => s!", declared in {O.contextName o}").getD ""
          rows := rows.push (row dg.entity "vocabulary" s!"unknown {position.name} {short iri}{declared}")
      else
        match vocabIndex.get? (contextRank, iri.val, used) with
        | some k => vocab := vocab.modify k fun v => { v with uses := v.uses + 1 }
        | none =>
          vocabIndex := vocabIndex.insert (contextRank, iri.val, used) vocab.size
          vocab := vocab.push { contextRank, context, iri, usedAs := used, uses := 1
                                entity := dg.entity }
  return { r with
    violations := r.violations.map (fun v => { v with ruleRank := v.ruleRank + 1 }) ++ rows.toList
    read := some { quads := imported.quads, contexts := imported.contexts.map O.contextName
                   unknownGraphs }
    unknown := if strict then none else some vocab.toList }

def VocabRow.order (a b : VocabRow) : Ordering :=
  (compare a.contextRank b.contextRank).then <| (compare a.usedAs b.usedAs).then
    (compare a.iri.val b.iri.val)

def VocabRow.sort (rows : List VocabRow) : List VocabRow :=
  rows.mergeSort fun a b => a.order b != .gt

def Report.table (r : Report) : String :=
  let m2 := r.toReport.sorted
  let short := Util.abbreviate r.prefixes
  let block (title : String) (header : List String) (rows : List (List String)) : List String :=
    s!"{title}: {Util.thousands rows.length}" ::
      if rows.isEmpty then [] else Util.columns (header :: rows)
  let read := match r.read with
    | none => []
    | some l =>
      let contexts := Util.count l.contexts.length "context" "contexts" ++
        (if l.contexts.isEmpty then "" else s!" ({", ".intercalate l.contexts})")
      let graphs := if l.unknownGraphs == 0 then ""
        else ", " ++ Util.count l.unknownGraphs "unknown graph" "unknown graphs"
      [s!"read: {Util.count l.quads "quad" "quads"}, {contexts}{graphs}"]
  let checked := s!"checked: {Util.count m2.entities "entity" "entities"} in " ++
    s!"{Util.count m2.contexts.length "context" "contexts"} ({", ".intercalate m2.contexts})"
  let unknown := match r.unknown with
    | none => []
    | some rows => block "unknown vocabulary" ["context", "iri", "used as", "uses", "first entity"]
        ((VocabRow.sort rows).map fun u =>
          [u.context, short u.iri, u.usedAs, Util.thousands u.uses, short u.entity])
  "\n".intercalate (read ++ [checked] ++
    block "violations" ["context", "entity", "rule", "detail"]
      (m2.violations.map fun v => [v.context, short v.entity, v.rule, v.detail]) ++
    block "pending" ["context", "entity", "void", "detail"]
      (m2.pending.map fun p =>
        [p.context, short p.entity, short p.void, s!"waiting for an event to fill {p.propertyName}"]) ++
    unknown) ++ "\n"

def Report.json (r : Report) : String :=
  let m2 := r.toReport.sorted
  let str := Util.jsonString
  let (readField, unknownField) : List String × List String := match r.read with
    | none => ([], [])
    | some l =>
      ([s!"  \"read\": " ++ Util.jsonObject [("quads", toString l.quads),
          ("contexts", "[" ++ ", ".intercalate (l.contexts.map str) ++ "]"),
          ("unknownGraphs", toString l.unknownGraphs)]],
       ["  \"unknown\": " ++ Util.jsonArray ((VocabRow.sort (r.unknown.getD [])).map fun u =>
          Util.jsonObject [("context", str u.context), ("iri", str u.iri.val),
            ("usedAs", str u.usedAs), ("uses", toString u.uses), ("entity", str u.entity.val)])])
  "{\n" ++ ",\n".intercalate (readField ++ [
    s!"  \"contexts\": [{", ".intercalate (m2.contexts.map str)}]",
    s!"  \"entities\": {m2.entities}",
    "  \"violations\": " ++ Util.jsonArray (m2.violations.map fun v => Util.jsonObject
      [("context", str v.context), ("entity", str v.entity.val), ("rule", str v.rule),
       ("detail", str v.detail)]),
    "  \"pending\": " ++ Util.jsonArray (m2.pending.map fun p => Util.jsonObject
      [("context", str p.context), ("entity", str p.entity.val), ("void", str p.void.val),
       ("property", str p.property.val)])] ++ unknownField) ++ "\n}\n"

end Leanonia.M3

namespace Leanonia.M3
open Import

def usage : String :=
  "usage: <exe> vocab | <exe> check [<file>...] [--json] [--strict-vocabulary] | " ++
    "<exe> quads <file>..."

structure CheckArgs where
  files : List String := []
  json : Bool := false
  strictVocabulary : Bool := false

def CheckArgs.parse : List String → Option CheckArgs
  | [] => some {}
  | "--json" :: rest => (CheckArgs.parse rest).bind fun a =>
    if a.json then none else some { a with json := true }
  | "--strict-vocabulary" :: rest => (CheckArgs.parse rest).bind fun a =>
    if a.strictVocabulary then none else some { a with strictVocabulary := true }
  | arg :: rest =>
    if arg.startsWith "--" then none else (CheckArgs.parse rest).map fun a => { a with files := arg :: a.files }

def checkFiles (O : Ontology) (a : CheckArgs) : IO UInt32 := do
  match ← Import.read a.files with
  | .error errors =>
    for e in errors do IO.eprintln e.show
    return 2
  | .ok input =>
    let imported := Import.records O input
    let d := imported.records.build
    let report := ({ toReport := Leanonia.Report.of d (check d) } : Report).addImport imported
      a.strictVocabulary
    IO.print (if a.json then report.json else report.table)
    return report.toReport.exitCode

def printQuads (files : List String) : IO UInt32 := do
  match ← Import.read files with
  | .error errors =>
    for e in errors do IO.eprintln e.show
    return 2
  | .ok input =>
    let out ← IO.getStdout
    for q in input.quads do out.putStrLn q.nquads
    return 0

def cli (O : Ontology) (app : App O) (args : List String) : IO UInt32 := do
  let problems := O.problems
  unless problems.isEmpty do
    for p in problems do IO.eprintln p
    return 2
  match args with
  | ["vocab"] =>
    for (ctx, kind, iri) in O.vocabulary do
      IO.println s!"{ctx}\t{kind}\t{iri}"
    return 0
  | "check" :: rest =>
    match CheckArgs.parse rest with
    | some { files := [], json, strictVocabulary := false } => runCheck app json
    | some { files := [], .. } | none =>
      IO.eprintln usage
      return 2
    | some a => checkFiles O a
  | "quads" :: files@(_ :: _) =>
    if files.any (·.startsWith "--") then
      IO.eprintln usage
      return 2
    printQuads files
  | _ =>
    IO.eprintln usage
    return 2

end Leanonia.M3

namespace Usage
open Leanonia

def samples : String :=
  "docs/design/m3-samples/"

def showParse (format : Import.Format) (text : String) : String :=
  match Import.parse format 1 "inline" "http://example.org/doc" text.toUTF8 with
  | .ok quads => "\n".intercalate (quads.toList.map Rdf.Quad.nquads)
  | .error e => e.show

def run (act : IO UInt32) : IO Unit := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let code ← IO.withStdout (.ofBuffer out) <| IO.withStderr (.ofBuffer err) act
  IO.print (String.fromUTF8! (← out.get).data)
  let stderr := String.fromUTF8! (← err.get).data
  unless stderr.isEmpty do IO.print ("[stderr]\n" ++ stderr)
  IO.println s!"[exit {code}]"

def plant (args : List String) : IO Unit := run (M3.cli Plant.ontology Plant.app args)

#eval IO.println <| showParse .nTriples
  "# comment\n<http://ex.org/s> <http://ex.org/p> \"chat\"@fr .\n_:b <http://ex.org/p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> . # end\n<http://ex.org/s> <http://ex.org/p> \"caf\\u00E9 \\\"x\\\"\" ."
#eval IO.println <| showParse .nQuads
  "<http://ex.org/s> <http://ex.org/p> <http://ex.org/o> <http://ex.org/g> .\n_:b <http://ex.org/p> _:c _:g ."
#eval IO.println <| showParse .turtle
  "@prefix ex: <http://ex.org/> .\nPREFIX 한: <http://ex.org/한국어/>\nex:s a ex:C ; ex:n 1, 2.5, 1.e5, -6.5E-1, true ;\n  ex:list (ex:a ex:b) ; ex:q [ ex:r \"\"\"long\nstring\"\"\"@en-US ] ;\n  ex:names ex:b\\,ex:c, ex:a%20b, 한:카페인, ex:dot.in.name ;\n  ex:last 7."
#eval IO.println <| showParse .trig
  "PREFIX ex: <http://ex.org/>\nex:top ex:p 1 .\nGRAPH ex:g { ex:s ex:p ex:o . ex:s ex:q [ ex:r 2 ] }\nex:h { ex:s ex:p \"no keyword\" }\n{ ex:d ex:p \"default graph block\" }\n[] { ex:in ex:anon ex:graph }"

#guard (Import.parse .turtle 1 "inline" "http://example.org/doc"
  "@prefix ex: <http://ex.org/> . ex:s ex:p ex:b\\,ex:c .".toUTF8).toOption.map (·.size) == some 1

#guard showParse .turtle "@prefix ex: <http://ex.org/> . ex:s ex:p ex:a\\~b\\/c ." ==
  "<http://ex.org/s> <http://ex.org/p> <http://ex.org/a~b/c> ."

#guard Rdf.resolveIri "http://a/b/c/d;p?q" "g" == "http://a/b/c/g"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "../g" == "http://a/b/g"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "../../../g" == "http://a/g"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "//g" == "http://g"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "?y" == "http://a/b/c/d;p?y"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "#s" == "http://a/b/c/d;p?q#s"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "" == "http://a/b/c/d;p?q"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "." == "http://a/b/c/"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "g;x=1/../y" == "http://a/b/c/y"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "./g/." == "http://a/b/c/g/"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "g?y/./x" == "http://a/b/c/g?y/./x"
#guard Rdf.resolveIri "http://a/b/c/d;p?q" "g#s/../x" == "http://a/b/c/g#s/../x"

#guard Import.literal "85.0" (Rdf.xsd "decimal") == .decimal 85.0
#guard Import.literal "abc" (Rdf.xsd "decimal") == .raw "abc" (Rdf.xsd "decimal")
#guard Import.literal "007" (Rdf.xsd "integer") == .integer 7
#guard Import.literal "TRUE" (Rdf.xsd "boolean") == .raw "TRUE" (Rdf.xsd "boolean")
#guard Import.literal "2026-02-30" (Rdf.xsd "date") == .raw "2026-02-30" (Rdf.xsd "date")
#guard Import.literal "2026-01-01Z" (Rdf.xsd "date") == .raw "2026-01-01Z" (Rdf.xsd "date")
#guard Import.literal "6.5E1" (Rdf.xsd "double") == .raw "6.5E1" (Rdf.xsd "double")
#guard Import.amountOf (.typed "6.5E1" (Rdf.xsd "double")) == some 65
#guard Import.amountOf (.typed "1.25E-3" (Rdf.xsd "double")) == some 0.00125
#guard Import.amountOf (.typed "1E999999999" (Rdf.xsd "double")) == none
#guard Util.thousands 40212 == "40,212"

def plantReport : Leanonia.Report := Report.of Plant.records.build (check Plant.records.build)
#guard ({ toReport := plantReport } : M3.Report).table == plantReport.table
#guard ({ toReport := plantReport } : M3.Report).json == plantReport.json

def errorSamples : List (Import.Format × String) := [
    (.turtle, "@prefix ex: <http://ex.org/> .\nex:a ex:b ex:c\nex:d ex:e ex:f ."),
    (.turtle, "@prefix ex: <http://ex.org/> .\nex:카페인 ex:농도 1 2 ."),
    (.turtle, "@prefix ex: <http://ex.org/> .\nex:s ex:p \"unterminated ."),
    (.turtle, "@PREFIX ex: <http://ex.org/> ."),
    (.turtle, "PREFIX ex: <http://ex.org/> .\nex:a ex:b ex:c ."),
    (.turtle, "@prefix ex: <http://ex.org/> .\nex:s ex:p ex:a×b ."),
    (.turtle, "ex:a ex:b ex:c ."),
    (.turtle, "PREFIX ex: <http://ex.org/>\nGRAPH ex:g { ex:a ex:b ex:c }"),
    (.turtle, "PREFIX ex: <http://ex.org/>\nex:a ex:b <<( ex:s ex:p ex:o )>> ."),
    (.nTriples, "<http://ex.org/s> ex:p <http://ex.org/o> ."),
    (.nTriples, "<http://ex.org/s> <http://ex.org/p> <o> ."),
    (.nTriples, "<http://x/a> <http://x/b> 12 ."),
    (.nTriples, "<http://x/a> <http://x/b> <http://x/c> . <http://x/a> <http://x/b> <http://x/d> ."),
    (.nTriples, "<http://x/a> <http://x/b> <http://x/c> <http://x/g> .")]

#eval do
  for (format, text) in errorSamples do IO.println (showParse format text)

#eval plant ["check", samples ++ "broken.ttl"]
#eval plant ["check", samples ++ "broken.ttl", samples ++ "line3.ttl", samples ++ "broken.nt"]

#eval plant ["check", samples ++ "line3.ttl"]
#eval plant ["check", samples ++ "line3.ttl", "--json"]
#eval plant ["check", "--strict-vocabulary", samples ++ "line3.ttl"]

#eval plant ["check", samples ++ "line3.trig"]
#eval plant ["check", samples ++ "line3.trig", "--json", "--strict-vocabulary"]

#eval plant ["quads", samples ++ "line3.ttl"]
#eval plant ["check", samples ++ "line3.ttl", samples ++ "line3.trig"]
#eval plant ["check", samples ++ "line3.ttl", "--yaml"]

def stmtLine {S : Schema} (subject : IRI) : Stmt S → String
  | .slot p s => s!"{subject} {S.propertyIri p} {repr (s.map id (S.range p).encode)}"
  | .raw p s => s!"{subject} {S.propertyIri p} {repr s}"

def entryLines {S : Schema} : Entry S → List String
  | .node subject types stmts =>
    types.map (s!"{subject} a {S.classIri ·}") ++ stmts.map (stmtLine subject)
  | .accepts v classes => classes.map (s!"{v} accepts {S.classIri ·}")

def recordLines {O : Ontology} (r : Records O) : List String :=
  let contexts := O.contexts.flatMap fun c =>
    let entries : List (Entry (O.schemaOf c)) := match c with
      | .base => r.base
      | .aspect a => r.aspects a
    entries.flatMap fun e => (entryLines e).map (O.contextName c ++ " " ++ ·)
  let events := r.events.map fun ev =>
    s!"event {ev.id} fills {repr ev.fills} begins {ev.begins} ends {ev.ends}"
  ((contexts ++ events ++
    r.statuses.map (fun (p : IRI × Status) => s!"status {p.1} {repr p.2}")).eraseDups).mergeSort

def compareWith {O : Ontology} (expected : Records O) (files : List String) : IO Unit := do
  match ← Import.read files with
  | .error errors => for e in errors do IO.println e.show
  | .ok input =>
    let imported := Import.records O input
    let got := recordLines imported.records
    let want := recordLines expected
    IO.println s!"{input.quads.size} quads, {got.length} lines imported, {want.length} lines in Lean"
    IO.println s!"same records: {got == want}"
    for l in want.filter (!got.contains ·) do IO.println s!"  only in Lean:   {l}"
    for l in got.filter (!want.contains ·) do IO.println s!"  only imported: {l}"
    let unknown := (imported.diagnostics.toList.filterMap fun dg => match dg.issue with
      | .unknown position iri => some s!"{position.name} {iri.localName}"
      | _ => none).eraseDups
    IO.println s!"unknown vocabulary ({unknown.length}): {unknown}"

#eval compareWith Caffeine.records [samples ++ "caffeine.ttl"]
#eval compareWith Caffeine.invalidRecords [samples ++ "caffeine-invalid.ttl"]

#eval compareWith Library.records [samples ++ "library.ttl"]
#eval run (M3.cli Library.ontology Library.app ["check", samples ++ "library.ttl"])

end Usage
