import Std.Data.HashMap
import Leanonia.Value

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
def hrdf (s : String) : IRI := ⟨"http://example.org/hrdf-core#" ++ s⟩
def qudt (s : String) : IRI := ⟨"http://qudt.org/schema/qudt/" ++ s⟩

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

inductive ErrorKind where
  | syntax | invalid | unsupported
  deriving DecidableEq, Inhabited, Repr

def ErrorKind.label : ErrorKind → String
  | .syntax => "syntax error"
  | .invalid => "error"
  | .unsupported => "not supported"

structure SyntaxError where
  file : String
  line : Nat
  column : Nat
  message : String
  kind : ErrorKind := .syntax
  deriving Inhabited, Repr

def SyntaxError.show (e : SyntaxError) : String :=
  s!"{e.file}:{e.line}:{e.column}: {e.kind.label}: {e.message}"

structure Warning where
  file : String
  line : Nat
  column : Nat
  key : String
  message : String
  deriving BEq, Repr, Inhabited

def Warning.show (w : Warning) : String :=
  let message := (w.message.replace "\n" "\\n").replace "\r" "\\r"
  s!"{w.file}:{w.line}:{w.column}: warning: {message}"

def warned (ws : Array Warning) (file key : String) : Bool :=
  ws.any fun w => w.file == file && w.key == key

def addWarning (ws : Array Warning) (w : Warning) : Array Warning :=
  if warned ws w.file w.key then ws else ws.push w

def byPosition (ws : Array Warning) : Array Warning :=
  let files := ws.foldl (fun fs w => if fs.contains w.file then fs else fs.push w.file) #[]
  files.flatMap fun f => (ws.filter (·.file == f)).qsort fun a b =>
    a.line < b.line || (a.line == b.line && a.column < b.column)

structure Warned (α : Type) where
  warnings : Array Warning := #[]
  result : α

def Warned.map {α β : Type} (f : α → β) (w : Warned α) : Warned β :=
  { warnings := w.warnings, result := f w.result }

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
  let trail := if segments.getLast? == some "." || segments.getLast? == some ".." then [""] else []
  let joined := "/".intercalate (kept ++ trail)
  let lead := if path.startsWith "/" && !joined.startsWith "/" then "/" else ""
  lead ++ joined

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
  warnings : Array Warning := #[]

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
  else if is b '\n' || is b '\r' then "the end of the line"
  else if b ≤ 0x20 then (Char.ofNat b.toNat).quote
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

def failWith {α : Type} (kind : ErrorKind) (pos : Nat) (message : String) : Parse α := do
  let r ← get
  let (line, column) := lineColumn r.src pos
  throw { file := r.path, line, column, message, kind }

def fail {α : Type} (message : String) : Parse α := do failWith .syntax (← get).pos message

def failAt {α : Type} (pos : Nat) (message : String) : Parse α := failWith .syntax pos message
def invalidAt {α : Type} (pos : Nat) (message : String) : Parse α := failWith .invalid pos message
def unsupportedAt {α : Type} (pos : Nat) (message : String) : Parse α :=
  failWith .unsupported pos message

-- ANCHOR: warn-at
def warnAt (pos : Nat) (key message : String) : Parse Unit := do
  let r ← get
  unless warned r.warnings r.path key do
    let (line, column) := lineColumn r.src pos
    set { r with warnings := r.warnings.push { file := r.path, line, column, key, message } }
-- ANCHOR_END: warn-at

def failFound {α : Type} (expected : String) : Parse α := do
  let r ← get
  fail s!"{expected}, found {found r.src r.pos}"

def rewind (pos : Nat) : Parse Unit := modify fun r => { r with pos }

def within {α : Type} (path : String) (src : ByteArray) (act : Parse α) : Parse α := do
  let saved ← get
  set { saved with src, path, pos := 0 }
  let a ← act
  modify fun r => { r with src := saved.src, path := saved.path, pos := saved.pos }
  return a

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
    else if allowLong then fail "line break in a string; use \\n or a triple-quoted string"
    else fail "line break in a string; use \\n"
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
  if !is (← peek) '"' then
    return .node (← ntNode "an IRI, a blank node or a literal as the object")
  if is (← peekAt 1) '"' && is (← peekAt 2) '"' then
    fail "a triple-quoted string needs a .ttl or .trig file"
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

def runParse {α : Type} (act : Parse α) (reader : Reader) : Warned (Except SyntaxError α) :=
  match act.run reader with
  | .ok a r => { warnings := r.warnings, result := .ok a }
  | .error e r => { warnings := r.warnings, result := .error e }

def runReader (document : Parse Unit) (graphs : Bool) (file : Nat) (path base : String)
    (src : ByteArray) : Warned (Except SyntaxError (Array Quad)) :=
  let bom := src.size ≥ 3 && src.get! 0 == 0xEF && src.get! 1 == 0xBB && src.get! 2 == 0xBF
  runParse (do document; return (← get).quads)
    { src, path, file, base, graphs, pos := if bom then 3 else 0 }

end Leanonia.Rdf
