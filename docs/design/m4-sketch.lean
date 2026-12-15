import Leanonia
import Plant
import Library
import Caffeine

namespace Leanonia.Rdf

def failAt {α : Type} (pos : Nat) (message : String) : Parse α := do
  rewind pos
  fail message

def invalidAt {α : Type} (pos : Nat) (message : String) : Parse α := failAt pos message

def unsupportedAt {α : Type} (pos : Nat) (message : String) : Parse α := failAt pos message

def within {α : Type} (path : String) (src : ByteArray) (act : Parse α) : Parse α := do
  let saved ← get
  set { saved with src, path, pos := 0 }
  let a ← act
  modify fun r => { r with src := saved.src, path := saved.path, pos := saved.pos }
  return a

end Leanonia.Rdf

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
  | v => failAt v.pos s!"{what} must be true or false, found {v.kind}"

def stringOf (v : Json) (what : String) : Parse String :=
  match v with
  | .str _ s => pure s
  | v => failAt v.pos s!"{what} must be a string, found {v.kind}"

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
  else
    let stop := scanWhile (fun b => b > 0x20 && !"{}[],:\"".toList.any (is b ·)) src i
    (String.fromUTF8? (src.extract i (min stop (i + 20)))).getD s!"the byte {b}"

def failFound {α : Type} (expected : String) : Parse α := do
  let r ← get
  fail s!"{expected}, found {found r.src r.pos}"

def hex4 (src : ByteArray) (i : Nat) : Option Nat :=
  [0, 1, 2, 3].foldlM (fun n k => (hexValue (byteAt src (i + k))).map (n * 16 + ·)) 0

def escape : Parse ByteArray := do
  let r ← get
  let e := byteAt r.src (r.pos + 1)
  let simple : Option Char :=
    if is e '"' then some '"' else if is e '\\' then some '\\' else if is e '/' then some '/'
    else if is e 'b' then some '\x08' else if is e 'f' then some '\x0c'
    else if is e 'n' then some '\n' else if is e 'r' then some '\r' else if is e 't' then some '\t'
    else none
  if let some c := simple then
    skipBytes 2
    return c.toString.toUTF8
  if !is e 'u' then fail s!"unknown escape \\{Char.ofNat e.toNat}"
  let some hi := hex4 r.src (r.pos + 2) | fail "expected four hexadecimal digits after \\u"
  if 0xDC00 ≤ hi && hi ≤ 0xDFFF then fail "\\u{Util.hex4 hi} is a low surrogate without a high one"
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
    else if is b '\\' then out := out ++ (← escape)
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
  if depth > maxDepth then fail s!"JSON nested deeper than {maxDepth} levels"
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


namespace Leanonia.JsonLd
open Rdf

def keywords : List String :=
  ["@base", "@container", "@context", "@direction", "@graph", "@id", "@import", "@included",
   "@index", "@json", "@language", "@list", "@nest", "@none", "@prefix", "@propagate",
   "@protected", "@reverse", "@set", "@type", "@value", "@version", "@vocab"]

def isKeyword (s : String) : Bool := keywords.contains s

def looksLikeKeyword (s : String) : Bool :=
  match s.toList with
  | '@' :: rest => !rest.isEmpty && rest.all Char.isAlpha
  | _ => false

def numberParts (lexical : String) : Bool × List Char × Int :=
  let (negative, unsigned) := match lexical.toList with
    | '-' :: r => (true, String.ofList r)
    | r => (false, String.ofList r)
  let (mantissa, exponent) := match unsigned.splitOn "e", unsigned.splitOn "E" with
    | [m, e], _ => (m, e)
    | _, [m, e] => (m, e)
    | _, _ => (unsigned, "0")
  let (whole, frac) := match mantissa.splitOn "." with
    | [w, f] => (w, f)
    | _ => (mantissa, "")
  let significant := (whole ++ frac).toList.dropWhile (· == '0')
  let trailing := (significant.reverse.takeWhile (· == '0')).length
  let exponent := if exponent.startsWith "+" then (exponent.drop 1).toString else exponent
  (negative, significant.take (significant.length - trailing),
   exponent.toInt?.getD 0 - frac.length + trailing)

structure ScopedContext where
  json : Json
  base : String
  path : String
  src : ByteArray
  deriving Inhabited

inductive Container where
  | none | set | list | language | index
  | unsupported (what : String)
  deriving BEq, Inhabited

structure Definition where
  iri : Option String
  reverse : Bool := false
  typeMap : Option String := none
  container : Container := .none
  language : Option (Option String) := none
  context : Option ScopedContext := none
  isPrefix : Bool := false
  isProtected : Bool := false
  deriving Inhabited

def Definition.same (a b : Definition) : Bool :=
  a.iri == b.iri && a.reverse == b.reverse && a.typeMap == b.typeMap &&
    a.container == b.container && a.language == b.language && a.context.isSome == b.context.isSome

structure Context where
  terms : Std.HashMap String Definition := {}
  vocab : Option String := none
  base : Option String := none
  language : Option String := none
  deriving Inhabited

structure ContextFile where
  path : String
  src : ByteArray
  json : Json

structure Env where
  document : String
  files : Std.HashMap String ContextFile := {}

def expandIri (ctx : Context) (value : String) (vocab docRelative : Bool) : Option String := Id.run do
  if isKeyword value then return some value
  if looksLikeKeyword value then return none
  if let some d := ctx.terms.get? value then
    if let some i := d.iri then
      if isKeyword i then return some i
    if vocab then return d.iri
  match value.splitOn ":" with
  | pre :: rest@(_ :: _) =>
    let suffix := ":".intercalate rest
    if pre == "_" || suffix.startsWith "//" then return some value
    if let some { iri := some i, isPrefix := true, .. } := ctx.terms.get? pre then
      return some (i ++ suffix)
    if hasScheme value then return some value
  | _ => pure ()
  match vocab, ctx.vocab, docRelative, ctx.base with
  | true, some v, _, _ => return some (v ++ value)
  | _, _, true, some b => return some (resolveIri b value)
  | _, _, _, _ => return some value

structure Defining where
  ctx : Context
  done : Std.HashMap String Bool := {}

def endsWithGenDelim (s : String) : Bool :=
  match s.toList.getLast? with
  | some c => ":/?#[]@".contains c
  | none => false

def termKeys : List String :=
  ["@id", "@reverse", "@type", "@container", "@language", "@direction", "@context", "@prefix",
   "@protected", "@nest", "@index"]

def containerOf (names : List String) : Option Container :=
  match names.filter (· != "@set") with
  | [] => some (if names.isEmpty then .none else .set)
  | ["@list"] => if names.contains "@set" then none else some .list
  | ["@language"] => some .language
  | ["@index"] => some .index
  | other =>
    if other.all (["@id", "@type", "@graph", "@index"].contains ·) then
      some (.unsupported ("@container " ++ ", ".intercalate other))
    else none

def validDirection : Json → Bool
  | .null _ => true
  | .str _ s => s == "ltr" || s == "rtl"
  | _ => false

partial def defineTerm (localContext : Std.HashMap String (Nat × Json)) (protectDefault override : Bool)
    (baseUrl : String) (d : Defining) (term : String) (keyPos : Nat) : Parse Defining := do
  match d.done.get? term with
  | some true => return d
  | some false => invalidAt keyPos s!"cyclic IRI mapping: the definition of \"{term}\" depends on itself"
  | none => pure ()
  let some (_, value) := localContext.get? term | return d
  if isKeyword term then invalidAt keyPos s!"keyword redefinition: {term} cannot be defined"
  if looksLikeKeyword term then return { d with done := d.done.insert term true }
  let dependOn (d : Defining) (name : String) : Parse Defining :=
    match localContext.get? name with
    | some (p, _) =>
      if isKeyword name then pure d else defineTerm localContext protectDefault override baseUrl d name p
    | none => pure d
  let expandHere (d : Defining) (s : String) : Parse (Defining × Option String) := do
    let d ← dependOn d s
    let d ← match s.splitOn ":" with
      | pre :: _ :: _ => dependOn d pre
      | _ => pure d
    return (d, expandIri d.ctx s true false)
  let fromTerm (d : Defining) : Parse (Defining × String) := do
    match term.splitOn ":" with
    | pre :: rest@(_ :: _) =>
      let d ← dependOn d pre
      match d.ctx.terms.get? pre with
      | some { iri := some i, .. } => return (d, i ++ ":".intercalate rest)
      | _ => return (d, term)
    | _ =>
      match d.ctx.vocab with
      | some v => return (d, v ++ term)
      | none =>
        invalidAt keyPos s!"invalid IRI mapping: \"{term}\" has no @id and no @vocab expands it"
  let mut d := { d with done := d.done.insert term false }
  let simple := match value with
    | .str .. => true
    | _ => false
  let fields : Array (String × Nat × Json) ← match value with
    | .null p => pure #[("@id", p, value)]
    | .str p _ => pure #[("@id", p, value)]
    | .obj _ fs => pure fs
    | v => invalidAt v.pos s!"invalid term definition: \"{term}\" must map to a string, an object or null, found {v.kind}"
  for (k, p, _) in fields do
    unless termKeys.contains k do invalidAt p s!"invalid term definition: unknown key \"{k}\""
  let mut t : Definition := { iri := none }
  match Json.get? fields "@reverse", Json.get? fields "@id" with
  | some r, _ =>
    if (Json.get? fields "@id").isSome || (Json.get? fields "@nest").isSome then
      invalidAt r.pos "invalid reverse property: @reverse cannot be used with @id or @nest"
    let s ← Json.stringOf r "@reverse"
    let (d', iri) ← expandHere d s
    d := d'
    match iri with
    | some i =>
      if isKeyword i || !i.contains ':' then invalidAt r.pos s!"invalid IRI mapping: \"{s}\" is not an IRI"
      t := { t with iri := some i, reverse := true }
    | none => invalidAt r.pos s!"invalid IRI mapping: \"{s}\" is not an IRI"
  | none, some (.null _) => pure ()
  | none, some (.str p s) =>
    if s == term then
      let (d', i) ← fromTerm d
      d := d'
      t := { t with iri := some i }
    else
      let (d', iri) ← expandHere d s
      d := d'
      match iri with
      | some i =>
        if i == "@context" then invalidAt p "invalid keyword alias: @context cannot be aliased"
        if !isKeyword i && !i.contains ':' then invalidAt p s!"invalid IRI mapping: \"{s}\" is not an IRI"
        t := { t with iri := some i
                      isPrefix := simple && !term.contains ':' && !term.contains '/' &&
                        (i.startsWith "_:" || endsWithGenDelim i) }
      | none => invalidAt p s!"invalid IRI mapping: \"{s}\" is not an IRI"
  | none, some v => invalidAt v.pos "invalid IRI mapping: @id must be a string or null"
  | none, none =>
    let (d', i) ← fromTerm d
    d := d'
    t := { t with iri := some i }
  if let some v := Json.get? fields "@type" then
    let s ← Json.stringOf v "@type"
    let (d', ty) ← expandHere d s
    d := d'
    match ty with
    | some ty =>
      unless ["@id", "@vocab", "@none", "@json"].contains ty || hasScheme ty do
        invalidAt v.pos s!"invalid type mapping: \"{s}\" is not @id, @vocab, @none, @json or an IRI"
      t := { t with typeMap := some ty }
    | none => invalidAt v.pos s!"invalid type mapping: \"{s}\" is not an IRI"
  if let some c := Json.get? fields "@container" then
    let names ← match c with
      | .str _ s => pure [s]
      | .arr _ xs => xs.toList.mapM (Json.stringOf · "a container")
      | x => invalidAt x.pos "invalid container mapping: expected a string or an array"
    match containerOf names with
    | some k => t := { t with container := k }
    | none => invalidAt c.pos s!"invalid container mapping: {names}"
    if t.reverse && !(t.container == .none || t.container == .set || t.container == .index) then
      invalidAt c.pos "invalid reverse property: only @set and @index containers are allowed"
  if (Json.get? fields "@index").isSome then
    t := { t with container := .unsupported "@index in a term definition (a property-valued index)" }
  if let some l := Json.get? fields "@language" then
    match l with
    | .null _ => t := { t with language := some none }
    | .str _ s => t := { t with language := some (some s) }
    | v => invalidAt v.pos "invalid language mapping: expected a string or null"
  if let some v := Json.get? fields "@direction" then
    unless validDirection v do invalidAt v.pos "invalid base direction: expected \"ltr\", \"rtl\" or null"
  if let some c := Json.get? fields "@context" then
    let r ← get
    t := { t with context := some { json := c, base := baseUrl, path := r.path, src := r.src } }
  if let some v := Json.get? fields "@prefix" then
    if term.contains ':' || term.contains '/' then
      invalidAt v.pos "invalid @prefix value: a compact IRI or an IRI cannot be a prefix"
    t := { t with isPrefix := ← Json.boolOf v "@prefix" }
  t := { t with isProtected := ← match Json.get? fields "@protected" with
    | some v => Json.boolOf v "@protected"
    | none => pure protectDefault }
  if let some v := Json.get? fields "@nest" then
    let s ← Json.stringOf v "@nest"
    if isKeyword s && s != "@nest" then invalidAt v.pos "invalid @nest value: only @nest or a term"
  if let some previous := d.ctx.terms.get? term then
    if previous.isProtected && !override && !previous.same t then
      invalidAt keyPos s!"protected term redefinition: \"{term}\" is protected"
  return { ctx := { d.ctx with terms := d.ctx.terms.insert term t }, done := d.done.insert term true }

def contextKeys : List String :=
  ["@base", "@direction", "@import", "@language", "@propagate", "@protected", "@version", "@vocab"]

def contextObject (active : Context) (fs : Array (String × Nat × Json))
    (baseUrl : String) (fromFile override : Bool) : Parse Context := do
  let mut ctx := active
  if let some v := Json.get? fs "@version" then
    unless (match v with | .num _ n => numberParts n == (false, ['1', '1'], -1) | _ => false) do
      invalidAt v.pos "invalid @version value: only 1.1 is allowed"
  if let some v := Json.get? fs "@import" then
    unsupportedAt v.pos "@import; copy the terms of the imported context into this one"
  if let some v := Json.get? fs "@propagate" then
    unless ← Json.boolOf v "@propagate" do unsupportedAt v.pos "@propagate: false"
  if let some v := Json.get? fs "@base" then
    if !fromFile then
      match v, ctx.base with
      | .null _, _ => ctx := { ctx with base := none }
      | .str _ s, some b => ctx := { ctx with base := some (resolveIri b s) }
      | .str _ s, none =>
        if hasScheme s then ctx := { ctx with base := some s }
        else invalidAt v.pos "invalid base IRI: a relative @base needs a base to resolve against"
      | x, _ => invalidAt x.pos "invalid base IRI: expected a string or null"
  if let some v := Json.get? fs "@vocab" then
    match v with
    | .null _ => ctx := { ctx with vocab := none }
    | .str _ s =>
      match expandIri ctx s true true with
      | some i =>
        if i.startsWith "_:" || hasScheme i then ctx := { ctx with vocab := some i }
        else invalidAt v.pos s!"invalid vocab mapping: \"{s}\" is not an IRI"
      | none => invalidAt v.pos s!"invalid vocab mapping: \"{s}\" is not an IRI"
    | x => invalidAt x.pos "invalid vocab mapping: expected a string or null"
  if let some v := Json.get? fs "@language" then
    match v with
    | .null _ => ctx := { ctx with language := none }
    | .str _ s => ctx := { ctx with language := some s }
    | x => invalidAt x.pos "invalid default language: expected a string or null"
  if let some v := Json.get? fs "@direction" then
    unless validDirection v do invalidAt v.pos "invalid base direction: expected \"ltr\", \"rtl\" or null"
  let protectDefault ← match Json.get? fs "@protected" with
    | some v => Json.boolOf v "@protected"
    | none => pure false
  let localContext := fs.foldl (fun m (k, p, v) => m.insert k (p, v)) {}
  let mut d : Defining := { ctx }
  for (k, p, _) in fs do
    unless contextKeys.contains k do
      d ← defineTerm localContext protectDefault override baseUrl d k p
  return d.ctx

partial def processContext (env : Env) (active : Context) (localContext : Json) (baseUrl : String)
    (stack : List String) (fromFile override : Bool) : Parse Context := do
  let items := match localContext with
    | .arr _ xs => xs
    | x => #[x]
  let mut result := active
  for item in items do
    match item with
    | .null p =>
      if !override && result.terms.fold (fun b _ t => b || t.isProtected) false then
        invalidAt p "invalid context nullification: the active context has protected terms"
      result := { base := some env.document }
    | .str p ref =>
      let iri := resolveIri baseUrl ref
      if iri.startsWith "http://www.w3.org/ns/csvw" then
        invalidAt p s!"the context {iri} marks CSVW metadata; pass the CSV file it describes instead"
      if !iri.startsWith "file:" then
        unsupportedAt p (s!"the remote context <{iri}>; leanonia reads no network, so save the " ++
          "context next to the document and refer to it by a relative path")
      if stack.contains iri then invalidAt p s!"recursive context inclusion: {ref} includes itself"
      let some f := env.files.get? iri | invalidAt p s!"the context file {ref} was not loaded"
      let inner ← within f.path f.src do
        match f.json with
        | .obj _ fs => match Json.get? fs "@context" with
          | some c => pure c
          | none => invalidAt f.json.pos "invalid remote context: the file has no @context entry"
        | v => invalidAt v.pos "invalid remote context: a context file must hold a JSON object"
      result ← within f.path f.src
        (processContext env result inner iri (iri :: stack) true override)
    | .obj _ fs => result ← contextObject result fs baseUrl fromFile override
    | v => invalidAt v.pos s!"invalid local context: expected an object, a string or null, found {v.kind}"
  return result

def withContext (env : Env) (ctx : Context) (fields : Array (String × Nat × Json)) :
    Parse Context :=
  match Json.get? fields "@context" with
  | some c => processContext env ctx c env.document [] false false
  | none => pure ctx

inductive Key where
  | keyword (k : String)
  | property (iri : String) (d : Definition)
  | drop

def expandKey (ctx : Context) (key : String) (pos : Nat) : Parse Key := do
  if isKeyword key then return .keyword key
  if let some d := ctx.terms.get? key then
    return match d.iri with
      | some i => if isKeyword i then .keyword i else .property i d
      | none => .drop
  if looksLikeKeyword key then return .drop
  match expandIri ctx key true false with
  | some i =>
    if i.startsWith "_:" then
      invalidAt pos s!"the key \"{key}\" expands to a blank node; a property must be an IRI"
    if !hasScheme i then
      invalidAt pos (s!"the key \"{key}\" does not expand to an IRI: define it in the context " ++
        "or set @vocab (JSON-LD would drop it silently)")
    return .property i { iri := some i }
  | none => return .drop

structure Entries where
  keywords : Array (String × Nat × Json) := #[]
  properties : Array (String × Definition × Nat × Json) := #[]

def Entries.get? (e : Entries) (k : String) : Option (Nat × Json) :=
  (e.keywords.find? (·.1 == k)).map (·.2)

def entries (ctx : Context) (fields : Array (String × Nat × Json)) : Parse Entries := do
  for (key, _, v) in fields do
    if key == "@type" || (ctx.terms.get? key).any (·.iri == some "@type") then
      for t in v.items do
        if let .str p s := t then
          if let some { context := some _, .. } := ctx.terms.get? s then
            unsupportedAt p s!"a type-scoped context (the type \"{s}\" has its own @context)"
  let mut e : Entries := {}
  for (key, pos, v) in fields do
    if key == "@context" then continue
    match ← expandKey ctx key pos with
    | .keyword k =>
      if k != "@nest" && e.keywords.any (·.1 == k) then
        invalidAt pos s!"colliding keywords: {k} is given twice"
      e := { e with keywords := e.keywords.push (k, pos, v) }
    | .property i d => e := { e with properties := e.properties.push (i, d, pos, v) }
    | .drop => pure ()
  return e

def checkOnly (e : Entries) (allowed : List String) (what : String) : Parse Unit := do
  for (k, p, _) in e.keywords do
    unless allowed.contains k do invalidAt p s!"invalid {what}: {k} cannot be used here"
  if let some (_, _, p, _) := e.properties[0]? then
    invalidAt p s!"invalid {what}: properties cannot be used here"

def blankOf (label : String) : Parse Node := do
  let name := if label.all (fun c => c.isAlphanum || c == '_' || c == '-') then label
    else String.join (label.toList.map fun c => if c.isAlphanum then c.toString else s!"_{c.toNat}_")
  return .blank s!"f{(← get).file}.{name}"

def nodeOf (ctx : Context) (s : String) (pos : Nat) (vocab : Bool) : Parse Node := do
  match expandIri ctx s vocab true with
  | some i =>
    if i.startsWith "_:" then blankOf (i.drop 2).toString
    else if hasScheme i then return .iri ⟨i⟩
    else invalidAt pos s!"\"{s}\" is a relative IRI and there is no base to resolve it against"
  | none => invalidAt pos s!"\"{s}\" does not expand to an IRI"

def numberTerm (lexical : String) (datatype : Option String) : Rdf.Term :=
  let (negative, digits, e) := numberParts lexical
  let double := datatype == some (xsd "double").val
  let sign := if negative && !digits.isEmpty then "-" else ""
  if datatype == some (xsd "decimal").val && !lexical.any (fun c => c == 'e' || c == 'E') then
    .typed lexical (xsd "decimal")
  else if digits.isEmpty then
    .typed (if double then "0.0E0" else "0") ⟨datatype.getD (xsd "integer").val⟩
  else if e < 0 || digits.length + e ≥ 22 || double then
    let rest := if digits.tail.isEmpty then "0" else String.ofList digits.tail
    .typed s!"{sign}{digits.head!}.{rest}E{e + digits.tail.length}"
      ⟨datatype.getD (xsd "double").val⟩
  else
    .typed (sign ++ String.ofList digits ++ String.ofList (List.replicate e.toNat '0'))
      ⟨datatype.getD (xsd "integer").val⟩

def scalarTerm (ctx : Context) (d : Definition) (v : Json) : Parse Rdf.Term := do
  let coerced : Option String := match d.typeMap with
    | some t => if t.startsWith "@" then none else some t
    | none => none
  match v with
  | .str p s =>
    match d.typeMap with
    | some "@id" => return .node (← nodeOf ctx s p false)
    | some "@vocab" => return .node (← nodeOf ctx s p true)
    | _ =>
      if let some t := coerced then return .typed s ⟨t⟩
      match d.language, ctx.language with
      | some (some l), _ => return .lang s l
      | some none, _ => return .typed s (xsd "string")
      | none, some l => return .lang s l
      | none, none => return .typed s (xsd "string")
  | .num _ lexical => return numberTerm lexical coerced
  | .bool _ b => return .typed (toString b) ⟨coerced.getD (xsd "boolean").val⟩
  | x => invalidAt x.pos s!"expected a value, found {x.kind}"

def languageMap (ctx : Context) (fs : Array (String × Nat × Json)) : Parse (Array Rdf.Term) := do
  let mut out := #[]
  for (lang, _, v) in fs do
    let plain := lang == "@none" || expandIri ctx lang true false == some "@none"
    for x in v.items do
      match x with
      | .str _ s => out := out.push (if plain then .typed s (xsd "string") else .lang s lang)
      | x => invalidAt x.pos "invalid language map value: expected a string"
  return out

def valueObject (ctx : Context) (e : Entries) : Parse (Option Rdf.Term) := do
  checkOnly e ["@value", "@type", "@language", "@direction", "@index"] "value object"
  let some (_, v) := e.get? "@value" | return none
  let datatype ← match e.get? "@type" with
    | some (_, .str p t) =>
      match expandIri ctx t true true with
      | some "@json" => unsupportedAt p "@json literals"
      | some i =>
        if hasScheme i then pure (some i)
        else invalidAt p s!"invalid typed value: \"{t}\" does not expand to an IRI"
      | none => invalidAt p s!"invalid typed value: \"{t}\" does not expand to an IRI"
    | some (_, x) => invalidAt x.pos "invalid typed value: @type must be a string"
    | none => pure none
  let language ← match e.get? "@language" with
    | some (_, .str p l) =>
      if datatype.isSome then invalidAt p "invalid value object: @type and @language cannot be used together"
      pure (some l)
    | some (_, x) => invalidAt x.pos "invalid language-tagged string: @language must be a string"
    | none => pure none
  match v, language with
  | .null _, _ => return none
  | .str _ s, some l => return some (.lang s l)
  | .str _ s, none => return some (.typed s ⟨datatype.getD (xsd "string").val⟩)
  | .num _ lexical, none => return some (numberTerm lexical datatype)
  | .bool _ b, none => return some (.typed (toString b) ⟨datatype.getD (xsd "boolean").val⟩)
  | x, some _ => invalidAt x.pos "invalid language-tagged value: @language needs a string @value"
  | x, none => invalidAt x.pos s!"invalid value object value: found {x.kind}"

mutual

partial def objects (env : Env) (ctx : Context) (d : Definition) (v : Json) :
    Parse (Array Rdf.Term) := do
  if let .unsupported what := d.container then unsupportedAt v.pos what
  if d.typeMap == some "@json" then unsupportedAt v.pos "@json literals"
  match v with
  | .null _ => return #[]
  | .arr _ xs =>
    if d.container == .list then return #[.node (← listOf env ctx d xs)]
    xs.foldlM (fun acc x => return acc ++ (← objects env ctx d x)) #[]
  | .obj _ fs =>
    if d.container == .language then languageMap ctx fs
    else if d.container == .index then
      fs.foldlM (fun acc (_, _, x) => return acc ++ (← objects env ctx { d with container := .none } x)) #[]
    else
      let (terms, isList) ← objectValue env ctx d fs
      if d.container == .list && !isList then return #[.node (← collectionList terms)]
      return terms
  | x =>
    let t ← scalarTerm ctx d x
    if d.container == .list then return #[.node (← collectionList #[t])]
    return #[t]

partial def listOf (env : Env) (ctx : Context) (d : Definition) (items : Array Json) :
    Parse Node := do
  let mut terms : Array Rdf.Term := #[]
  for x in items do
    match x with
    | .arr _ ys => terms := terms.push (.node (← listOf env ctx d ys))
    | x => terms := terms ++ (← objects env ctx { d with container := .none } x)
  collectionList terms

partial def objectValue (env : Env) (outer : Context) (d : Definition)
    (fs : Array (String × Nat × Json)) : Parse (Array Rdf.Term × Bool) := do
  let ctx ← withContext env outer fs
  let e ← entries ctx fs
  if (e.get? "@value").isSome then
    return (match ← valueObject ctx e with
      | some t => #[t]
      | none => #[], false)
  if let some (_, items) := e.get? "@list" then
    checkOnly e ["@list", "@index"] "list object"
    return (#[.node (← listOf env ctx d items.items)], true)
  if let some (_, items) := e.get? "@set" then
    checkOnly e ["@set", "@index"] "set object"
    let inner := { d with container := .none }
    return (← items.items.foldlM (fun acc x => return acc ++ (← objects env ctx inner x)) #[], false)
  return (#[.node (← nodeObject env ctx e)], false)

partial def nodeObject (env : Env) (ctx : Context) (e : Entries) : Parse Node := do
  let subject ← match e.get? "@id" with
    | some (_, .str p s) => nodeOf ctx s p false
    | some (_, x) => invalidAt x.pos "invalid @id value: expected a string"
    | none => freshBlank
  if let some (_, types) := e.get? "@type" then
    for ty in types.items do
      let .str p s := ty | invalidAt ty.pos "invalid type value: expected a string"
      emit subject (rdf "type") (.node (← nodeOf ctx s p true))
  for (k, p, v) in e.keywords do
    match k with
    | "@id" | "@type" | "@index" => pure ()
    | "@graph" => graphContent env ctx (some subject) v
    | "@reverse" => reverseMap env ctx subject v
    | "@nest" => nested env ctx subject v
    | "@included" => unsupportedAt p "@included"
    | _ => invalidAt p s!"invalid node object: {k} cannot be used in a node object"
  for (iri, d, _, v) in e.properties do
    property env ctx subject iri d v
  return subject

partial def property (env : Env) (ctx : Context) (subject : Node) (iri : String)
    (d : Definition) (v : Json) : Parse Unit := do
  let inner ← match d.context with
    | some c => within c.path c.src (processContext env ctx c.json c.base [] false true)
    | none => pure ctx
  for t in (← objects env inner d v) do
    if d.reverse then
      match t with
      | .node n => emit n ⟨iri⟩ (.node subject)
      | _ => invalidAt v.pos "invalid reverse property value: a reverse property needs nodes, not literals"
    else emit subject ⟨iri⟩ t

partial def reverseMap (env : Env) (ctx : Context) (subject : Node) (v : Json) : Parse Unit := do
  let .obj _ fs := v | invalidAt v.pos "invalid @reverse value: expected an object"
  let e ← entries ctx fs
  if let some (k, p, _) := e.keywords[0]? then
    invalidAt p s!"invalid reverse property map: {k} cannot be used in @reverse"
  for (iri, d, _, x) in e.properties do
    property env ctx subject iri { d with reverse := !d.reverse } x

partial def nested (env : Env) (ctx : Context) (subject : Node) (v : Json) : Parse Unit := do
  for x in v.items do
    let .obj _ fs := x | invalidAt x.pos "invalid @nest value: expected an object"
    let e ← entries ctx fs
    for (k, p, y) in e.keywords do
      if k == "@nest" then nested env ctx subject y
      else invalidAt p s!"invalid @nest value: {k} cannot be used in a nested object"
    for (iri, d, _, y) in e.properties do
      property env ctx subject iri d y

partial def graphContent (env : Env) (ctx : Context) (name : Option Node) (v : Json) :
    Parse Unit := do
  let saved := (← get).graph
  if let some g := name then modify fun r => { r with graph := some g }
  for x in v.items do element env ctx x
  modify fun r => { r with graph := saved }

partial def element (env : Env) (outer : Context) (v : Json) : Parse Unit := do
  match v with
  | .arr _ xs => for x in xs do element env outer x
  | .obj _ fs =>
    let ctx ← withContext env outer fs
    elementWith env ctx (← entries ctx fs)
  | _ => pure ()

partial def elementWith (env : Env) (ctx : Context) (e : Entries) : Parse Unit := do
  if (e.get? "@value").isSome || (e.get? "@list").isSome then return
  if let some (_, items) := e.get? "@set" then
    for x in items.items do element env ctx x
    return
  discard <| nodeObject env ctx e

end

def document (env : Env) (v : Json) : Parse Unit := do
  let initial : Context := { base := some env.document }
  match v with
  | .obj _ fs =>
    let ctx ← withContext env initial fs
    let e ← entries ctx fs
    match e.keywords.toList.map (·.1), e.properties.isEmpty, e.get? "@graph" with
    | ["@graph"], true, some (_, items) => graphContent env ctx none items
    | _, _, _ => elementWith env ctx e
  | _ => element env initial v

def quads (file : Nat) (path base : String) (src : ByteArray) (doc : Json)
    (files : Std.HashMap String ContextFile) : Except SyntaxError (Array Quad) :=
  match (document { document := base, files } doc).run { src, path, file, base, graphs := true } with
  | .ok _ r => .ok r.quads
  | .error e _ => .error e

partial def contextRefs (v : Json) (acc : Array (String × Nat)) : Array (String × Nat) :=
  match v with
  | .arr _ xs => xs.foldl (fun a x => contextRefs x a) acc
  | .obj _ fs => fs.foldl (fun a (k, _, x) =>
      let a := if k == "@context" then
        x.items.foldl (fun a i => match i with
          | .str p s => a.push (s, p)
          | _ => a) a
      else a
      contextRefs x a) acc
  | _ => acc

def percentDecode (s : String) : String := Id.run do
  let bytes := s.toUTF8
  let mut out := ByteArray.empty
  let mut i := 0
  while i < bytes.size do
    let b := bytes.get! i
    match is b '%', hexValue (byteAt bytes (i + 1)), hexValue (byteAt bytes (i + 2)) with
    | true, some h, some l =>
      out := out.push (h * 16 + l).toUInt8
      i := i + 3
    | _, _, _ =>
      out := out.push b
      i := i + 1
  return (String.fromUTF8? out).getD s

def pathOfFileIri (iri : String) : String :=
  let rest := (iri.drop "file://".length).toString
  let rest := match rest.toList with
    | '/' :: d :: ':' :: _ => if d.isAlpha then (rest.drop 1).toString else rest
    | _ => rest
  percentDecode rest

partial def loadContexts (path iri : String) (src : ByteArray) (doc : Json)
    (files : Std.HashMap String ContextFile) :
    IO (Except SyntaxError (Std.HashMap String ContextFile)) := do
  let mut files := files
  for (ref, pos) in contextRefs doc #[] do
    let target := resolveIri iri ref
    if !target.startsWith "file:" || files.contains target then continue
    let file := if hasScheme ref then pathOfFileIri target
      else match (System.FilePath.mk path).parent with
        | some dir => dir.toString ++ "/" ++ percentDecode ref
        | none => percentDecode ref
    match ← (IO.FS.readBinFile file).toBaseIO with
    | .error e =>
      let (line, column) := lineColumn src pos
      return .error { file := path, line, column
                      message := s!"cannot read the context file {ref}: {e}" }
    | .ok bytes =>
      match Json.parse file bytes with
      | .error e => return .error e
      | .ok json =>
        files := files.insert target { path := file, src := bytes, json }
        match ← loadContexts file target bytes json files with
        | .error e => return .error e
        | .ok more => files := more
  return .ok files

end Leanonia.JsonLd

namespace Leanonia.Csvw
open Rdf

structure Dialect where
  delimiter : UInt8 := ','.toUInt8
  header : Bool := true
  skipRows : Nat := 0
  commentPrefix : String := "#"
  trim : Bool := true

structure Cell where
  text : String
  pos : Nat
  deriving Inhabited

structure Row where
  source : Nat
  pos : Nat
  cells : Array Cell

def lineEndAt (src : ByteArray) (i : Nat) : Bool :=
  i ≥ src.size || is (byteAt src i) '\n' || (is (byteAt src i) '\r' && is (byteAt src (i + 1)) '\n')

def skipLineEnd : Parse Unit := do
  let (src, pos) ← cursor
  if is (byteAt src pos) '\r' && is (byteAt src (pos + 1)) '\n' then skipBytes 2
  else if is (byteAt src pos) '\n' then skipBytes 1

def startsWithAt (src : ByteArray) (i : Nat) (s : String) : Bool :=
  let bytes := s.toUTF8
  (List.range bytes.size).all fun k => byteAt src (i + k) == bytes.get! k

partial def quoted (start : Nat) (out : ByteArray) : Parse ByteArray := do
  let (src, pos) ← cursor
  let stop := scanWhile (fun b => !is b '"') src pos
  let out := out ++ src.extract pos stop
  if stop ≥ src.size then failAt start "unterminated quoted cell: the quote that opens here is never closed"
  if is (byteAt src (stop + 1)) '"' then
    rewind (stop + 2)
    quoted start (out.push '"'.toUInt8)
  else
    rewind (stop + 1)
    return out

def cell (d : Dialect) : Parse Cell := do
  let (src, start) ← cursor
  if is (byteAt src start) '"' then
    skipBytes 1
    let bytes ← quoted start ByteArray.empty
    let (src, pos) ← cursor
    unless lineEndAt src pos || byteAt src pos == d.delimiter do
      failFound s!"expected '{Char.ofNat d.delimiter.toNat}' or the end of the line after a quoted cell"
    return { text := ← text bytes, pos := start }
  let stop := scanWhile (fun b => b != d.delimiter && !is b '\n') src start
  let stop := if stop > start && is (byteAt src (stop - 1)) '\r' && is (byteAt src stop) '\n'
    then stop - 1 else stop
  rewind stop
  let t ← text (src.extract start stop)
  return { text := if d.trim then t.trimAscii.toString else t, pos := start }

partial def rows (d : Dialect) : Parse (Array Row) := do
  let mut out : Array Row := #[]
  let mut source := 0
  repeat
    let (src, pos) ← cursor
    if pos ≥ src.size then break
    source := source + 1
    if source ≤ d.skipRows || lineEndAt src pos ||
        (!d.commentPrefix.isEmpty && startsWithAt src pos d.commentPrefix) then
      rewind (scanWhile (fun b => !is b '\n') src pos)
      skipLineEnd
      continue
    let mut cells : Array Cell := #[]
    repeat
      cells := cells.push (← cell d)
      let (src, pos) ← cursor
      if pos < src.size && byteAt src pos == d.delimiter then skipBytes 1 else break
    skipLineEnd
    out := out.push { source, pos, cells }
  return out

structure VarSpec where
  name : String
  prefixLength : Option Nat := none
  explode : Bool := false

inductive Part where
  | literal (s : String)
  | expression (op : Char) (vars : List VarSpec)

abbrev Template := List Part

inductive Val where
  | str (s : String)
  | list (items : List String)

def parseVar (spec : String) : Except String VarSpec := do
  let cs := spec.toList
  let (cs, explode) := if cs.getLast? == some '*' then (cs.dropLast, true) else (cs, false)
  let (name, prefixLength) ← match (String.ofList cs).splitOn ":" with
    | [n] => pure (n, none)
    | [n, len] => match len.toNat? with
      | some k => if 0 < k && k < 10000 then pure (n, some k) else throw s!"bad prefix length in {spec}"
      | none => throw s!"bad prefix length in {spec}"
    | _ => throw s!"bad variable {spec}"
  if name.isEmpty || !name.all (fun c => c.isAlphanum || c == '_' || c == '.' || c == '%') then
    throw s!"bad variable name \"{name}\""
  return { name, prefixLength, explode }

partial def parseTemplate (cs : List Char) (lit : String) (acc : Array Part) :
    Except String Template :=
  let flush (acc : Array Part) : Array Part := if lit.isEmpty then acc else acc.push (.literal lit)
  match cs with
  | [] => .ok (flush acc).toList
  | '{' :: rest =>
    match rest.dropWhile (· != '}') with
    | [] => .error "a '{' is never closed"
    | _ :: after => do
      let inside := rest.takeWhile (· != '}')
      let (op, body) := match inside with
        | c :: r => if "+#./;?&".contains c then (c, r) else (' ', inside)
        | [] => (' ', [])
      let vars ← ((String.ofList body).splitOn ",").mapM parseVar
      parseTemplate after "" ((flush acc).push (.expression op vars))
  | '}' :: _ => .error "a '}' has no '{'"
  | c :: rest => parseTemplate rest (lit.push c) acc

def isUnreserved (c : Char) : Bool := (c.isAlphanum && c.toNat < 128) || "-._~".contains c
def isReserved (c : Char) : Bool := ":/?#[]@!$&'()*+,;=%".contains c

def pctEncode (allowReserved : Bool) (s : String) : String :=
  s.foldl (fun acc c =>
    if isUnreserved c || (allowReserved && isReserved c) then acc.push c
    else c.toString.toUTF8.foldl (fun a b => a ++ "%" ++ ((Util.hex4 b.toNat).drop 2).toString) acc) ""

def operator (op : Char) : String × String × Bool × String × Bool :=
  match op with
  | '+' => ("", ",", false, "", true)
  | '#' => ("#", ",", false, "", true)
  | '.' => (".", ".", false, "", false)
  | '/' => ("/", "/", false, "", false)
  | ';' => (";", ";", true, "", false)
  | '?' => ("?", "&", true, "=", false)
  | '&' => ("&", "&", true, "=", false)
  | _ => ("", ",", false, "", false)

def expandExpression (op : Char) (vars : List VarSpec) (lookup : String → Option Val) : String :=
  let (first, sep, named, ifEmpty, allowReserved) := operator op
  let pair (name value : String) : String :=
    if named then name ++ (if value.isEmpty then ifEmpty else "=" ++ value) else value
  let parts := vars.filterMap fun v =>
    match lookup v.name with
    | none | some (.list []) => none
    | some (.str s) =>
      let s := match v.prefixLength with
        | some n => String.ofList (s.toList.take n)
        | none => s
      some (pair v.name (pctEncode allowReserved s))
    | some (.list items) =>
      if v.explode then some (sep.intercalate (items.map (pair v.name <| pctEncode allowReserved ·)))
      else some (pair v.name (",".intercalate (items.map (pctEncode allowReserved))))
  if parts.isEmpty then "" else first ++ sep.intercalate parts

def expand (t : Template) (lookup : String → Option Val) : String :=
  t.foldl (fun acc p => match p with
    | .literal s => acc ++ s
    | .expression op vars => acc ++ expandExpression op vars lookup) ""

def prefixes : List (String × String) := [
  ("as", "https://www.w3.org/ns/activitystreams#"), ("cc", "http://creativecommons.org/ns#"),
  ("csvw", "http://www.w3.org/ns/csvw#"), ("ctag", "http://commontag.org/ns#"),
  ("dc", "http://purl.org/dc/terms/"), ("dc11", "http://purl.org/dc/elements/1.1/"),
  ("dcat", "http://www.w3.org/ns/dcat#"), ("dcterms", "http://purl.org/dc/terms/"),
  ("dqv", "http://www.w3.org/ns/dqv#"), ("duv", "https://www.w3.org/ns/duv#"),
  ("foaf", "http://xmlns.com/foaf/0.1/"), ("gr", "http://purl.org/goodrelations/v1#"),
  ("grddl", "http://www.w3.org/2003/g/data-view#"), ("ical", "http://www.w3.org/2002/12/cal/icaltzd#"),
  ("jsonld", "http://www.w3.org/ns/json-ld#"), ("ldp", "http://www.w3.org/ns/ldp#"),
  ("ma", "http://www.w3.org/ns/ma-ont#"), ("oa", "http://www.w3.org/ns/oa#"),
  ("odrl", "http://www.w3.org/ns/odrl/2/"), ("og", "http://ogp.me/ns#"),
  ("org", "http://www.w3.org/ns/org#"), ("owl", "http://www.w3.org/2002/07/owl#"),
  ("prov", "http://www.w3.org/ns/prov#"), ("qb", "http://purl.org/linked-data/cube#"),
  ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"), ("rdfa", "http://www.w3.org/ns/rdfa#"),
  ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"), ("rev", "http://purl.org/stuff/rev#"),
  ("rif", "http://www.w3.org/2007/rif#"), ("rr", "http://www.w3.org/ns/r2rml#"),
  ("schema", "http://schema.org/"), ("sd", "http://www.w3.org/ns/sparql-service-description#"),
  ("sioc", "http://rdfs.org/sioc/ns#"), ("skos", "http://www.w3.org/2004/02/skos/core#"),
  ("skosxl", "http://www.w3.org/2008/05/skos-xl#"), ("sosa", "http://www.w3.org/ns/sosa/"),
  ("ssn", "http://www.w3.org/ns/ssn/"), ("time", "http://www.w3.org/2006/time#"),
  ("v", "http://rdf.data-vocabulary.org/#"), ("vcard", "http://www.w3.org/2006/vcard/ns#"),
  ("void", "http://rdfs.org/ns/void#"), ("wdr", "http://www.w3.org/2007/05/powder#"),
  ("wrds", "http://www.w3.org/2007/05/powder-s#"), ("xhv", "http://www.w3.org/1999/xhtml/vocab#"),
  ("xml", "http://www.w3.org/XML/1998/namespace"), ("xsd", "http://www.w3.org/2001/XMLSchema#")]

def toIri (tableUrl expanded : String) : String :=
  let expanded := match expanded.splitOn ":" with
    | pre :: rest@(_ :: _) =>
      let name := ":".intercalate rest
      match prefixes.lookup pre with
      | some ns => if name.startsWith "//" then expanded else ns ++ name
      | none => expanded
    | _ => expanded
  resolveIri tableUrl expanded

def xsdNames : List String :=
  ("anyAtomicType anyURI base64Binary boolean byte date dateTime dateTimeStamp dayTimeDuration " ++
   "decimal double duration float gDay gMonth gMonthDay gYear gYearMonth hexBinary int integer " ++
   "language long Name negativeInteger NMTOKEN nonNegativeInteger nonPositiveInteger " ++
   "normalizedString positiveInteger QName short string time token unsignedByte unsignedInt " ++
   "unsignedLong unsignedShort yearMonthDuration").splitOn " "

def datatypeIri : String → Option String
  | "number" => some (xsd "double").val
  | "binary" => some (xsd "base64Binary").val
  | "datetime" => some (xsd "dateTime").val
  | "any" => some (xsd "anyAtomicType").val
  | "xml" => some (rdf "XMLLiteral").val
  | "html" => some (rdf "HTML").val
  | "json" => some "http://www.w3.org/ns/csvw#JSON"
  | n => if xsdNames.contains n then some (xsd n).val else none

def stringLike (base : String) : Bool :=
  ["string", "normalizedString", "token", "language", "Name", "NMTOKEN", "anyURI", "QName",
   "xml", "html", "json", "any", "anyAtomicType"].contains base

structure Column where
  number : Nat
  name : String
  titles : List String
  virtual : Bool
  suppress : Bool
  datatype : String
  stringLike : Bool
  lang : Option String
  nulls : List String
  defaultValue : String
  separator : Option String
  ordered : Bool
  aboutUrl : Option Template
  propertyUrl : Option Template
  valueUrl : Option Template
  unit : Option Template

structure Table where
  url : String
  columns : Array Column
  dialect : Dialect
  suppress : Bool

abbrev Fields := Array (String × Nat × Json)

def inheritedKeys : List String :=
  ["aboutUrl", "datatype", "default", "lang", "null", "ordered", "propertyUrl", "required",
   "separator", "textDirection", "valueUrl"]

def checkKeys (fs : Fields) (allowed : List String) (what : String) : Parse Unit := do
  for (k, p, _) in fs do
    if ["transformations", "foreignKeys"].contains k then unsupportedAt p s!"\"{k}\""
    unless allowed.contains k || inheritedKeys.contains k || k.contains ':' do
      invalidAt p s!"unknown property \"{k}\" in {what}"

def inherited (levels : List Fields) (key : String) : Option Json :=
  levels.findSome? (Json.get? · key)

def templateOf (v : Json) : Parse Template := do
  let s ← Json.stringOf v "a URI template"
  match parseTemplate s.toList "" #[] with
  | .ok t => pure t
  | .error e => invalidAt v.pos s!"invalid URI template \"{s}\": {e}"

def datatypeOf (v : Json) : Parse (String × Bool) := do
  match v with
  | .str _ name =>
    match datatypeIri name with
    | some iri => pure (iri, stringLike name)
    | none => invalidAt v.pos s!"unknown datatype \"{name}\""
  | .obj _ fs =>
    for (k, p, _) in fs do
      unless ["@id", "@type", "base"].contains k do
        unsupportedAt p s!"the datatype property \"{k}\""
    let base ← match Json.get? fs "base" with
      | some b => Json.stringOf b "base"
      | none => pure "string"
    let some baseIri := datatypeIri base | invalidAt v.pos s!"unknown datatype \"{base}\""
    match Json.get? fs "@id" with
    | some x =>
      let iri ← Json.stringOf x "@id"
      if hasScheme iri then pure (iri, stringLike base)
      else invalidAt x.pos "the @id of a datatype must be an absolute IRI"
    | none => pure (baseIri, stringLike base)
  | x => invalidAt x.pos "a datatype must be a name or an object"

def strings (v : Json) (what : String) : Parse (List String) :=
  match v with
  | .obj _ langs => langs.toList.foldlM (fun acc (_, _, x) =>
      return acc ++ (← x.items.toList.mapM (Json.stringOf · what))) []
  | x => x.items.toList.mapM (Json.stringOf · what)

def unitKey : String := "http://qudt.org/schema/qudt/unit"

def column (levels : List Fields) (number : Nat) (v : Json) : Parse Column := do
  let .obj _ fs := v | invalidAt v.pos s!"a column must be an object, found {v.kind}"
  checkKeys fs ["@id", "@type", "name", "titles", "virtual", "suppressOutput"] "a column"
  let all := fs :: levels
  let flag (key : String) : Parse Bool := match inherited [fs] key with
    | some x => Json.boolOf x key
    | none => pure false
  let titles ← match Json.get? fs "titles" with
    | some x => strings x "a title"
    | none => pure []
  let name ← match Json.get? fs "name" with
    | some x => Json.stringOf x "name"
    | none => pure (match titles with
      | t :: _ => pctEncode false t
      | [] => s!"_col.{number}")
  let (datatype, stringy) ← match inherited all "datatype" with
    | some d => datatypeOf d
    | none => pure ((xsd "string").val, true)
  let template (key : String) : Parse (Option Template) := (inherited all key).mapM templateOf
  let unit ← (Json.get? fs unitKey).mapM fun x => match x with
    | .obj _ u => match Json.get? u "@id" with
      | some t => templateOf t
      | none => invalidAt x.pos "write the unit as {\"@id\": \"<unit IRI or URI template>\"}"
    | _ => invalidAt x.pos "write the unit as {\"@id\": \"<unit IRI or URI template>\"}"
  if let some x := inherited all "required" then discard <| Json.boolOf x "required"
  return {
    number, name, titles, datatype, unit
    virtual := ← flag "virtual"
    suppress := ← flag "suppressOutput"
    stringLike := stringy
    lang := ← (inherited all "lang").mapM (Json.stringOf · "lang")
    nulls := ← match inherited all "null" with
      | some x => strings x "null"
      | none => pure [""]
    defaultValue := ← match inherited all "default" with
      | some x => Json.stringOf x "default"
      | none => pure ""
    separator := ← match inherited all "separator" with
      | some (.null _) | none => pure none
      | some x => some <$> Json.stringOf x "separator"
    ordered := ← match inherited all "ordered" with
      | some x => Json.boolOf x "ordered"
      | none => pure false
    aboutUrl := ← template "aboutUrl"
    propertyUrl := ← template "propertyUrl"
    valueUrl := ← template "valueUrl" }

def dialectOf (v : Json) : Parse Dialect := do
  let .obj _ fs := v | invalidAt v.pos "a dialect must be an object"
  let mut d : Dialect := {}
  for (k, p, x) in fs do
    match k, x with
    | "@id", _ | "@type", _ | "skipBlankRows", _ => pure ()
    | "delimiter", .str _ s =>
      if s.utf8ByteSize != 1 then invalidAt x.pos "the delimiter must be one ASCII character"
      d := { d with delimiter := s.toUTF8.get! 0 }
    | "header", _ => d := { d with header := ← Json.boolOf x "header" }
    | "headerRowCount", .num _ "0" => d := { d with header := false }
    | "headerRowCount", .num _ "1" => d := { d with header := true }
    | "skipRows", .num _ n =>
      match n.toNat? with
      | some k => d := { d with skipRows := k }
      | none => invalidAt x.pos "skipRows must be a whole number"
    | "commentPrefix", _ => d := { d with commentPrefix := ← Json.stringOf x "commentPrefix" }
    | "trim", _ => d := { d with trim := ← Json.boolOf x "trim" }
    | "encoding", .str _ e =>
      unless e.toLower == "utf-8" do unsupportedAt x.pos s!"the encoding \"{e}\"; leanonia reads utf-8"
    | "quoteChar", .str _ "\"" | "doubleQuote", .bool _ true => pure ()
    | _, _ =>
      if k.contains ':' then pure ()
      else if ["delimiter", "headerRowCount", "skipRows", "encoding", "quoteChar", "doubleQuote",
          "lineTerminators", "skipColumns", "skipInitialSpace"].contains k then
        unsupportedAt x.pos s!"this value of the dialect property \"{k}\""
      else invalidAt p s!"unknown dialect property \"{k}\""
  return d

def csvwContext : String := "http://www.w3.org/ns/csvw"

def metadataBase (metaIri : String) (top : Fields) : Parse String := do
  let some c := Json.get? top "@context" |
    invalidAt 0 s!"CSVW metadata needs \"@context\": \"{csvwContext}\""
  match c with
  | .str _ s => if s == csvwContext then pure metaIri else invalidAt c.pos s!"the @context must be \"{csvwContext}\""
  | .arr _ xs =>
    match xs.toList with
    | [.str _ s, .obj _ fs] =>
      if s != csvwContext then invalidAt c.pos s!"the @context must start with \"{csvwContext}\""
      for (k, p, _) in fs do
        unless k == "@base" || k == "@language" do invalidAt p s!"\"{k}\" is not allowed in the @context of CSVW metadata"
      match Json.get? fs "@base" with
      | some b => return resolveIri metaIri (← Json.stringOf b "@base")
      | none => return metaIri
    | _ => invalidAt c.pos s!"the @context must be \"{csvwContext}\" or [\"{csvwContext}\", {"{...}"}]"
  | x => invalidAt x.pos s!"the @context must be \"{csvwContext}\""

def tableOf (csvIri : String) (group : Fields) (fs : Fields) (pos : Nat) : Parse Table := do
  let schema ← match Json.get? fs "tableSchema" <|> Json.get? group "tableSchema" with
    | some (.obj _ s) => pure s
    | some (.str p _) => unsupportedAt p "a tableSchema given by URL; write the schema inline"
    | some x => invalidAt x.pos "tableSchema must be an object"
    | none => invalidAt pos "the table has no tableSchema"
  checkKeys schema ["@id", "@type", "columns", "primaryKey", "rowTitles"] "a table schema"
  let dialect ← match Json.get? fs "dialect" <|> Json.get? group "dialect" with
    | some d => dialectOf d
    | none => pure {}
  let columnsJson ← match Json.get? schema "columns" with
    | some (.arr _ cs) => pure cs
    | some x => invalidAt x.pos "columns must be an array"
    | none => invalidAt pos "the table schema has no columns"
  let mut columns : Array Column := #[]
  for (c, k) in columnsJson.toList.zipIdx do
    let col ← column [schema, fs, group] (k + 1) c
    if !col.virtual && columns.any (·.virtual) then
      invalidAt c.pos "a column that is not virtual must come before the virtual columns"
    columns := columns.push col
  let suppress ← match Json.get? fs "suppressOutput" with
    | some x => Json.boolOf x "suppressOutput"
    | none => pure false
  return { url := csvIri, columns, dialect, suppress }

def describe (metaIri csvIri : String) (metadata : Json) : Parse (Option Table) := do
  let .obj _ top := metadata | invalidAt metadata.pos "CSVW metadata must be a JSON object"
  let base ← metadataBase metaIri top
  let tableKeys := ["@id", "@type", "url", "tableSchema", "dialect", "notes", "suppressOutput",
    "tableDirection"]
  let (group, tables) ← match Json.get? top "tables" with
    | some (.arr _ ts) =>
      checkKeys top ["@context", "@id", "@type", "tables", "tableSchema", "dialect", "notes",
        "tableDirection"] "a table group"
      pure (top, ts)
    | some x => invalidAt x.pos "tables must be an array"
    | none => pure (#[], #[metadata])
  for t in tables do
    let .obj _ fs := t | invalidAt t.pos "a table must be an object"
    checkKeys fs (if group.isEmpty then "@context" :: tableKeys else tableKeys) "a table"
    let some u := Json.get? fs "url" | invalidAt t.pos "the table has no url"
    let url ← Json.stringOf u "url"
    if resolveIri base url == csvIri then return some (← tableOf csvIri group fs t.pos)
  return none

def marker (s : String) : Parse (Option Rdf.Term) := do
  let names (state : String) : Bool := s == "hrdf:" ++ state || s == (Import.hrdf state).val
  if names "Absent" then return some (.node (.iri (Import.hrdf "Absent")))
  if names "Unknown" then
    let b ← freshBlank
    emit b (rdf "type") (.node (.iri (Import.hrdf "Unknown")))
    return some (.node b)
  return none

def item (col : Column) (iriOf : Template → Node) (s : String) : Parse Rdf.Term := do
  if let some m := ← marker s then return m
  let lit : Rdf.Term := match col.lang with
    | some l => if col.datatype == (xsd "string").val then .lang s l else .typed s ⟨col.datatype⟩
    | none => .typed s ⟨col.datatype⟩
  match col.unit with
  | some u =>
    let v ← freshBlank
    emit v (Import.qudt "numericValue") lit
    emit v (Import.qudt "unit") (.node (iriOf u))
    return .node v
  | none => return lit

def cellValue (col : Column) (raw : String) : Option Val :=
  let raw := if col.stringLike then raw else raw.trimAscii.toString
  let raw := if raw.isEmpty then col.defaultValue else raw
  if col.nulls.contains raw then none
  else match col.separator with
    | some sep => some (.list (((raw.splitOn sep).map (·.trimAscii.toString)).filter
        (!col.nulls.contains ·)))
    | none => some (.str raw)

def checkHeader (t : Table) (header : Row) : Parse Unit := do
  let real := t.columns.filter (!·.virtual)
  if header.cells.size != real.size then
    invalidAt header.pos s!"the header has {header.cells.size} cells, the metadata describes {real.size} columns"
  for (c, col) in header.cells.zip real do
    unless col.titles.contains c.text || c.text == col.name do
      invalidAt c.pos s!"the header cell \"{c.text}\" does not match column {col.number} (\"{col.name}\") of the metadata"

def emitRows (t : Table) (data : Array Row) : Parse Unit := do
  let byName : Std.HashMap String Nat := t.columns.foldl (fun m c => m.insert c.name (c.number - 1)) {}
  let width := (t.columns.filter (!·.virtual)).size
  for (row, k) in data.toList.zipIdx do
    if row.cells.size != width then
      invalidAt row.pos s!"this row has {row.cells.size} cells, the metadata describes {width} columns"
    let values : Array (Option Val) := t.columns.map fun c =>
      if c.virtual then none else cellValue c row.cells[c.number - 1]!.text
    let mut rowSubject : Option Node := none
    for c in t.columns do
      if t.suppress || c.suppress then continue
      let lookup (name : String) : Option Val := match name with
        | "_row" => some (.str (toString (k + 1)))
        | "_sourceRow" => some (.str (toString row.source))
        | "_column" | "_sourceColumn" => some (.str (toString c.number))
        | "_name" => some (.str c.name)
        | n => (byName.get? n).bind (values[·]!)
      let iriOf (template : Template) : Node := .iri ⟨toIri t.url (expand template lookup)⟩
      let subject ← match c.aboutUrl, rowSubject with
        | some a, _ => pure (iriOf a)
        | none, some s => pure s
        | none, none => freshBlank
      if c.aboutUrl.isNone then rowSubject := some subject
      let predicate : IRI := match c.propertyUrl with
        | some p => ⟨toIri t.url (expand p lookup)⟩
        | none => ⟨t.url ++ "#" ++ pctEncode false c.name⟩
      let objects : Array Rdf.Term ← match c.virtual, values[c.number - 1]!, c.valueUrl with
        | true, _, some v => pure #[.node (iriOf v)]
        | true, _, none | false, none, _ => pure #[]
        | false, some (.str s), some v => do
          match ← marker s with
          | some m => pure #[m]
          | none => pure #[.node (iriOf v)]
        | false, some (.str s), none => do pure #[← item c iriOf s]
        | false, some (.list _), some v => pure #[.node (iriOf v)]
        | false, some (.list items), none => do
          let terms ← items.toArray.mapM (item c iriOf)
          if c.ordered then pure #[.node (← collectionList terms)] else pure terms
      for o in objects do emit subject predicate o

def tableFor (csvIri metaPath metaIri : String) (metadata : ByteArray) :
    Except SyntaxError (Option Table) := do
  let json ← Json.parse metaPath metadata
  match (describe metaIri csvIri json).run
      { src := metadata, path := metaPath, file := 0, base := metaIri, graphs := false } with
  | .ok table _ => .ok table
  | .error e _ => .error e

def quads (file : Nat) (csvPath csvIri : String) (csv : ByteArray) (table : Table) :
    Except SyntaxError (Array Quad) :=
  let act : Parse Unit := do
    let all ← rows table.dialect
    let (header, data) := if table.dialect.header then (all[0]?, all.extract 1 all.size) else (none, all)
    if let some h := header then checkHeader table h
    emitRows table data
  match act.run { src := csv, path := csvPath, file, base := csvIri, graphs := false
                  pos := Json.bomEnd csv } with
  | .ok _ r => .ok r.quads
  | .error e _ => .error e

end Leanonia.Csvw

namespace Leanonia.M4
open Rdf Import

inductive Format where
  | nTriples | nQuads | turtle | trig | jsonLd | csvw
  deriving DecidableEq, Repr

def Format.extensions : List (String × Format) :=
  [(".nt", .nTriples), (".nq", .nQuads), (".ttl", .turtle), (".trig", .trig),
   (".jsonld", .jsonLd), (".json", .jsonLd), (".csv", .csvw)]

def Format.ofPath (path : String) : Option Format :=
  (Format.extensions.find? fun (ext, _) => path.toLower.endsWith ext).map (·.2)

inductive ReadError where
  | unreadable (path message : String)
  | unknownFormat (path : String)
  | syntax (e : SyntaxError)
  | noMetadata (path : String) (tried others : List String)
  | contextOutsideCsv (path : String)

def ReadError.show : ReadError → String
  | .unreadable path message => s!"{path}: cannot read the file: {message}"
  | .unknownFormat path =>
    s!"{path}: unknown format (use {", ".intercalate (Format.extensions.map (·.1))})"
  | .syntax e => e.show
  | .noMetadata path tried others =>
    let note := match others with
      | [] => ""
      | [o] => s!"; {o} describes other files"
      | os => s!"; {" and ".intercalate os} describe other files"
    s!"{path}: no CSVW metadata describes this file (looked for {" and ".intercalate tried}{note})"
  | .contextOutsideCsv path =>
    s!"{path}: --context applies to CSV files; name the graph inside a TriG, N-Quads or JSON-LD file"

structure Source where
  path : String
  context : Option IRI := none

def metadataPaths (path : String) : List String :=
  let dir := match (System.FilePath.mk path).parent with
    | some d => d.toString ++ "/"
    | none => ""
  [path ++ "-metadata.json", dir ++ "csv-metadata.json"]

def readBytes (path : String) : IO (Except ReadError ByteArray) := do
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .ok bytes => return .ok bytes
  | .error e => return .error (.unreadable path (toString e))

def documentIri (path : String) : IO String := do
  let iri ← fileIri path
  return "file://" ++ removeDots (iri.drop "file://".length).toString

def readFile (format : Format) (file : Nat) (path : String) : IO (Except ReadError (Array Quad)) := do
  let bytes ← match ← readBytes path with
    | .ok b => pure b
    | .error e => return .error e
  let base ← documentIri path
  let text (f : Import.Format) := (parse f file path base bytes).mapError .syntax
  match format with
  | .nTriples => return text .nTriples
  | .nQuads => return text .nQuads
  | .turtle => return text .turtle
  | .trig => return text .trig
  | .jsonLd =>
    match Json.parse path bytes with
    | .error e => return .error (.syntax e)
    | .ok doc =>
      match ← JsonLd.loadContexts path base bytes doc {} with
      | .error e => return .error (.syntax e)
      | .ok files => return (JsonLd.quads file path base bytes doc files).mapError .syntax
  | .csvw =>
    let tried := metadataPaths path
    let mut others : List String := []
    for candidate in tried do
      unless ← System.FilePath.pathExists candidate do continue
      let metadata ← match ← readBytes candidate with
        | .ok b => pure b
        | .error e => return .error e
      match Csvw.tableFor base candidate (← documentIri candidate) metadata with
      | .error e => return .error (.syntax e)
      | .ok (some table) => return (Csvw.quads file path base bytes table).mapError .syntax
      | .ok none => others := others ++ [candidate]
    return .error (.noMetadata path tried others)

def intoContext (context : Option IRI) (quads : Array Quad) : Array Quad :=
  match context with
  | some g => quads.map ({ · with graph := some (.iri g) })
  | none => quads

def read (sources : List Source) : IO (Except (List ReadError) Input) := do
  let mut all : Array Quad := #[]
  let mut errors : Array ReadError := #[]
  for (source, k) in sources.zipIdx do
    let some format := Format.ofPath source.path
      | errors := errors.push (.unknownFormat source.path)
    if source.context.isSome && format != .csvw then
      errors := errors.push (.contextOutsideCsv source.path)
    else
      match ← readFile format (k + 1) source.path with
      | .ok quads => all := all ++ intoContext source.context quads
      | .error e => errors := errors.push e
  if errors.isEmpty then return .ok { files := sources.map (·.path), quads := dedup all }
  else return .error errors.toList

def usage : String :=
  "usage: <exe> vocab | <exe> check [<file> [--context <graph IRI>]]... [--json] " ++
    "[--strict-vocabulary] | <exe> quads (<file> [--context <graph IRI>])..."

structure CheckArgs where
  sources : List Source := []
  json : Bool := false
  strictVocabulary : Bool := false

def CheckArgs.parse : List String → Except String CheckArgs
  | [] => pure {}
  | "--json" :: rest => do
    let a ← CheckArgs.parse rest
    if a.json then throw "--json is given twice"
    return { a with json := true }
  | "--strict-vocabulary" :: rest => do
    let a ← CheckArgs.parse rest
    if a.strictVocabulary then throw "--strict-vocabulary is given twice"
    return { a with strictVocabulary := true }
  | "--context" :: _ =>
    throw "--context names the graph of the file before it, and no file comes before it"
  | [path, "--context"] => throw s!"--context after {path} needs a graph IRI"
  | path :: "--context" :: graph :: rest => do
    if path.startsWith "--" then throw s!"unknown option {path}"
    if !hasScheme graph then throw s!"--context needs an absolute graph IRI, not \"{graph}\""
    if rest.head? == some "--context" then throw s!"{path} has two --context options"
    let a ← CheckArgs.parse rest
    return { a with sources := ⟨path, some ⟨graph⟩⟩ :: a.sources }
  | path :: rest => do
    if path.startsWith "--" then throw s!"unknown option {path}"
    let a ← CheckArgs.parse rest
    return { a with sources := ⟨path, none⟩ :: a.sources }

def unknownContexts (O : Ontology) (sources : List Source) : List String :=
  let known := O.aspects.map O.graphIri
  (sources.filterMap (·.context)).filter (!known.contains ·) |>.map fun g =>
    s!"--context {g.val} names no context of {O.name}; use one of: " ++
      ", ".intercalate (known.map (·.val))

def checkFiles (O : Ontology) (a : CheckArgs) : IO UInt32 := do
  match ← read a.sources with
  | .error errors =>
    for e in errors do IO.eprintln e.show
    return 2
  | .ok input =>
    let imported := Import.records O input
    let d := imported.records.build
    let report := (Report.of d (check d)).addImport imported a.strictVocabulary
    IO.print (if a.json then report.json else report.table)
    return report.exitCode

def printQuads (sources : List Source) : IO UInt32 := do
  match ← read sources with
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
  let usageError (message : String) : IO UInt32 := do
    unless message.isEmpty do IO.eprintln message
    IO.eprintln usage
    return 2
  match args with
  | ["vocab"] =>
    for (ctx, kind, iri) in O.vocabulary do
      IO.println s!"{ctx}\t{kind}\t{iri}"
    return 0
  | command :: rest =>
    match CheckArgs.parse rest with
    | .error message => usageError message
    | .ok a =>
      let unknown := unknownContexts O a.sources
      unless unknown.isEmpty do
        for message in unknown do IO.eprintln message
        return 2
      match command, a with
      | "check", { sources := [], json, strictVocabulary := false } => runCheck app json
      | "check", { sources := [], .. } =>
        usageError "--strict-vocabulary needs files: the Lean data has no unknown vocabulary"
      | "check", _ => checkFiles O a
      | "quads", { sources := sources@(_ :: _), json := false, strictVocabulary := false } =>
        printQuads sources
      | _, _ => usageError ""
  | [] => usageError ""

end Leanonia.M4

namespace Usage
open Leanonia

def samples : String :=
  "docs/design/m4-samples/"

def run (act : IO UInt32) : IO Unit := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let code ← IO.withStdout (.ofBuffer out) <| IO.withStderr (.ofBuffer err) act
  IO.print (String.fromUTF8! (← out.get).data)
  let stderr := String.fromUTF8! (← err.get).data
  unless stderr.isEmpty do IO.print ("[stderr]\n" ++ stderr)
  IO.println s!"[exit {code}]"

def plant (args : List String) : IO Unit := run (M4.cli Plant.ontology Plant.app args)

def showJson (text : String) : String :=
  match Json.parse "inline.json" text.toUTF8 with
  | .ok v => s!"ok: {v.kind}"
  | .error e => e.show

def showJsonLd (doc : String) : IO Unit := do
  let src := doc.toUTF8
  match Json.parse "inline.jsonld" src with
  | .error e => IO.println e.show
  | .ok json =>
    match JsonLd.quads 1 "inline.jsonld" "http://example.org/doc" src json {} with
    | .ok qs => for q in qs do IO.println q.nquads
    | .error e => IO.println e.show

def showCsvw (csv metadata : String) : IO Unit := do
  let table := Csvw.tableFor "http://example.org/t.csv" "t.csv-metadata.json"
    "http://example.org/t.csv-metadata.json" metadata.toUTF8
  match table with
  | .error e => IO.println e.show
  | .ok none => IO.println "the metadata does not describe t.csv"
  | .ok (some t) =>
    match Csvw.quads 1 "t.csv" "http://example.org/t.csv" csv.toUTF8 t with
    | .ok qs => for q in qs do IO.println q.nquads
    | .error e => IO.println e.show

#eval showJson "{\"a\": [1, -2.5e3, true, null, \"x\\u00e9\\ud83d\\ude00\"]}"
#eval showJson "{\"a\": 1,\n \"a\": 2}"
#eval showJson "{\"a\": 1\n \"b\": 2}"
#eval showJson "[01]"
#eval showJson "\"\\ud83d\""
#eval showJson "{\"a\": \"no end}"
#eval showJson "\uFEFF[]"

#eval showJsonLd r#"{
  "@context": {"ex": "http://example.org/", "@vocab": "http://example.org/v#", "@language": "en",
    "id": "@id", "type": "@type",
    "knows": {"@id": "ex:knows", "@type": "@id"},
    "status": {"@id": "ex:status", "@type": "@vocab"}, "Active": "ex:Active",
    "age": {"@id": "ex:age", "@type": "http://www.w3.org/2001/XMLSchema#integer"},
    "code": {"@id": "ex:code", "@language": null}},
  "id": "ex:alice", "type": "Person", "name": "Alice", "knows": "ex:bob",
  "status": "Active", "age": "42", "code": "A-1"
}"#

#eval showJsonLd r#"{
  "@context": {"@vocab": "http://example.org/v#", "xsd": "http://www.w3.org/2001/XMLSchema#",
    "dec": {"@id": "http://example.org/v#dec", "@type": "xsd:decimal"}},
  "@id": "http://example.org/n",
  "int": 12, "whole": 85.0, "frac": 1.5, "small": 0.1, "big": 1e21, "neg": -0.0, "yes": true,
  "dec": [85.0, 79.9, 2.5e-1], "decText": {"@value": "85.0", "@type": "xsd:decimal"},
  "nick": {"@value": "Ali", "@language": "fr"}, "date": {"@value": "2026-03-01", "@type": "xsd:date"}
}"#

#eval showJsonLd r#"{
  "@context": {"ex": "http://example.org/"},
  "@graph": [
    {"@id": "ex:a", "ex:p": "in the default graph"},
    {"@id": "ex:g", "ex:about": "a triple about the graph, in the default graph",
     "@graph": [{"@id": "ex:b", "ex:p": "in graph g"}]},
    {"@graph": {"@id": "ex:c", "ex:p": "in a graph named by a blank node"}}]
}"#

#eval showJsonLd r#"{
  "@context": {"ex": "http://example.org/", "steps": {"@id": "ex:steps", "@container": "@list"}},
  "@id": "ex:recipe",
  "steps": ["mix", ["heat", "stir"], []],
  "ex:tags": {"@set": ["a", "b"]},
  "ex:empty": {"@list": []}
}"#

#eval showJsonLd r#"{
  "@context": {"ex": "http://example.org/", "parent": {"@reverse": "ex:child"}},
  "@id": "ex:kid",
  "parent": [{"@id": "ex:mom"}, {"@id": "ex:dad", "ex:name": "Dad"}],
  "@reverse": {"ex:owns": {"@id": "ex:owner"}}
}"#

#eval showJsonLd r#"{
  "@context": {"ex": "http://example.org/", "@base": "http://example.org/base/",
    "label": {"@id": "ex:label", "@container": "@language"},
    "byYear": {"@id": "ex:reading", "@container": "@index"},
    "meta": "@nest",
    "owner": {"@id": "ex:owner", "@context": {"name": "ex:ownerName"}}},
  "@id": "item/1",
  "label": {"en": "Press", "ko": ["프레스", "압착기"]},
  "byYear": {"2025": {"@id": "_:r1"}, "2026": "high"},
  "meta": {"ex:checked": true},
  "owner": {"@id": "_:r1", "name": "Kim"}
}"#

#eval showJsonLd r#"{
  "@context": [{"ex": "http://example.org/", "name": "ex:first"}, null,
               {"@vocab": "http://example.org/second#"}],
  "@id": "http://example.org/x", "name": "now from @vocab"
}"#
#eval showJsonLd r#"{
  "@context": [{"@protected": true, "name": "http://example.org/name"},
               {"name": "http://example.org/other"}],
  "name": "x"
}"#

#eval showJsonLd r#"{"@context": "https://schema.org/", "name": "Press 1"}"#
#eval showJsonLd r#"{"@context": "http://www.w3.org/ns/csvw", "url": "readings.csv"}"#
#eval showJsonLd r#"{"@context": {"@import": "base.jsonld"}, "@id": "http://example.org/a"}"#
#eval showJsonLd r#"{"@context": {"@propagate": false}, "@id": "http://example.org/a"}"#
#eval showJsonLd r#"{"@context": {"ex": "http://example.org/",
  "byId": {"@id": "ex:member", "@container": "@id"}},
  "@id": "ex:team", "byId": {"ex:kim": {"ex:name": "Kim"}}}"#
#eval showJsonLd r#"{"@context": {"ex": "http://example.org/", "data": {"@id": "ex:data", "@type": "@json"}},
  "@id": "ex:a", "data": {"any": "json"}}"#
#eval showJsonLd r#"{"@context": {"ex": "http://example.org/",
  "Press": {"@id": "ex:Press", "@context": {"size": "ex:pressSize"}}},
  "@id": "ex:p1", "@type": "Press", "size": 3}"#
#eval showJsonLd r#"{"@context": {"ex": "http://example.org/"}, "@id": "ex:a", "ex:p": 1, "temprature": 85}"#
#eval showJsonLd "{\"@context\": {\"ex\": \"http://example.org/\"},\n \"@id\": \"ex:a\",\n \"ex:p\": [1, 2,]}"

#eval plant ["quads", samples ++ "errors/uses-bad-context.jsonld"]
#eval plant ["quads", samples ++ "errors/missing-context.jsonld"]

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

def compareWith {O : Ontology} (expected : Records O) (sources : List M4.Source) : IO Unit := do
  match ← M4.read sources with
  | .error errors => for e in errors do IO.println e.show
  | .ok input =>
    let imported := Import.records O input
    let got := recordLines imported.records
    let want := recordLines expected
    IO.println s!"{input.quads.size} quads, {got.length} lines imported, {want.length} lines in Lean"
    IO.println s!"same records: {got == want}"
    for l in want.filter (!got.contains ·) do IO.println s!"  only in Lean:   {l}"
    for l in got.filter (!want.contains ·) do IO.println s!"  only imported: {l}"

#eval plant ["quads", samples ++ "line3.jsonld"]
#eval compareWith Plant.records [{ path := samples ++ "line3.jsonld" }]
#eval compareWith Library.records [{ path := samples ++ "library.jsonld" }]
#eval compareWith Caffeine.records [{ path := samples ++ "caffeine.jsonld" }]

#eval compareWith Plant.records [
  { path := samples ++ "plant/equipment.csv" }, { path := samples ++ "plant/anomalies.csv" },
  { path := samples ++ "plant/failures.csv", context := some ⟨"http://example.org/plant/graph/maintenance"⟩ },
  { path := samples ++ "plant/defects.csv", context := some ⟨"http://example.org/plant/graph/quality"⟩ },
  { path := samples ++ "plant/hazards.csv", context := some ⟨"http://example.org/plant/graph/safety"⟩ }]

#eval plant ["quads", samples ++ "readings.csv"]
#eval plant ["quads", samples ++ "defects.csv"]
#eval plant ["quads", samples ++ "hazards.csv", samples ++ "failures.csv"]

#eval showCsvw "code,name,parts,note\nP 1,Press,a b c,n/a\nP 2,Pump,,hello\n" r#"{
  "@context": ["http://www.w3.org/ns/csvw", {"@language": "en"}],
  "url": "t.csv",
  "tableSchema": {
    "aboutUrl": "http://example.org/{code}",
    "columns": [
      {"name": "code", "titles": "code", "propertyUrl": "http://example.org/q{?code,_row}"},
      {"name": "name", "titles": "name", "lang": "en", "propertyUrl": "schema:name"},
      {"name": "parts", "titles": "parts", "separator": " ", "ordered": true,
       "propertyUrl": "http://example.org/parts",
       "valueUrl": "http://example.org/kit{/parts*}"},
      {"name": "note", "titles": "note", "null": "n/a"},
      {"virtual": true, "propertyUrl": "http://example.org/row{#_row}",
       "valueUrl": "http://example.org/{_name}/{+code}"}]}}"#

#eval showCsvw "id,tags,steps\nx1,red;blue,mix;heat;cool\n" r#"{
  "@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id}", "columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "tags", "separator": ";", "propertyUrl": "http://example.org/tag"},
    {"name": "steps", "separator": ";", "ordered": true, "propertyUrl": "http://example.org/steps"}]}}"#

#eval showCsvw "id,temp\na1,85.0\na2,\n" r#"{
  "@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [
    {"name": "id", "suppressOutput": true},
    {"name": "temp", "datatype": "decimal", "aboutUrl": "http://example.org/{id}-temp",
     "propertyUrl": "http://qudt.org/schema/qudt/numericValue"},
    {"virtual": true, "aboutUrl": "http://example.org/{id}",
     "propertyUrl": "http://example.org/plant#temperature",
     "valueUrl": "http://example.org/{id}-temp"},
    {"virtual": true, "aboutUrl": "http://example.org/{id}-temp",
     "propertyUrl": "http://qudt.org/schema/qudt/unit",
     "valueUrl": "http://qudt.org/vocab/unit/DEG_C"}]}}"#

#eval plant ["quads", samples ++ "broken.csv"]
#eval plant ["quads", samples ++ "orphan/orphan.csv"]
#eval showCsvw "id,temp\na1,85.0\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id"}, {"name": "temp", "datatype": "decimals"}]}}"#
#eval showCsvw "id,temp\na1,85.0\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id", "titel": "id"}, {"name": "temp"}]}}"#
#eval showCsvw "id,temperature\na1,85.0\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id"}, {"name": "temp", "titles": "temp"}]}}"#
#eval showCsvw "id,temp\na1,85.0,extra\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"columns": [{"name": "id"}, {"name": "temp"}]}}"#
#eval showCsvw "id,temp\na1,85.0\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "other.csv",
  "tableSchema": {"columns": [{"name": "id"}, {"name": "temp"}]}}"#
#eval showCsvw "id,temp\na1,85.0\n" r#"{"@context": "http://www.w3.org/ns/csvw", "url": "t.csv",
  "tableSchema": {"aboutUrl": "http://example.org/{id", "columns": [{"name": "id"}, {"name": "temp"}]}}"#

#eval plant ["check", samples ++ "line3.jsonld"]
#eval plant ["check", samples ++ "line3.jsonld", samples ++ "voids.jsonld", samples ++ "readings.csv",
  samples ++ "defects.csv", "--context", "http://example.org/plant/graph/quality",
  samples ++ "hazards.csv", "--context", "http://example.org/plant/graph/safety"]
#eval plant ["check", samples ++ "readings.csv", samples ++ "voids.jsonld", "--json"]
#eval plant ["quads", "docs/design/m3-samples/line3.ttl", "--context",
  "http://example.org/plant/graph/safety"]
#eval plant ["check", "--context", "http://example.org/plant/graph/safety", samples ++ "hazards.csv"]
#eval plant ["check", samples ++ "hazards.csv", "--context", "http://example.org/plant/graph/safty"]
#eval plant ["check", samples ++ "hazards.csv", "--context", "safety"]
#eval plant ["check", samples ++ "hazards.csv", "--context"]
#eval plant ["check", samples ++ "hazards.csv", "--context", "http://example.org/plant/graph/safety",
  "--context", "http://example.org/plant/graph/quality"]
#eval plant ["check", "--strict-vocabulary"]
#eval plant ["check", samples ++ "hazards.csv", "--verbose"]
#eval plant ["check", samples ++ "broken.csv", samples ++ "line3.jsonld", samples ++ "notes.txt"]

end Usage
