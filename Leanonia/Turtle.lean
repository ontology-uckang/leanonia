import Leanonia.Rdf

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
    let digits :=
      if is (byteAt src (i + 1)) '+' || is (byteAt src (i + 1)) '-' then i + 2 else i + 1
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
    emit cells[k]! (rdf "rest")
      (.node (if k + 1 < cells.size then cells[k + 1]! else .iri (rdf "nil")))
  return cells[0]!

mutual

partial def term (what : String) : Parse Term := do
  let b ← peek
  if is b '<' && is (← peekAt 1) '<' then
    fail "'<<' is RDF 1.2 syntax, which this version does not read"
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
  let lower (b : UInt8) : UInt8 :=
    if !exact && 'A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8 then b + 32 else b
  let (same, stop) :=
    kw.foldl (fun (same, i) c => (same && lower (byteAt src i) == c.toUInt8, i + 1)) (true, pos)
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
