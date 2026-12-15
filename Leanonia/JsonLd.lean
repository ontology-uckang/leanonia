import Leanonia.Turtle
import Leanonia.Json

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
  linked : Bool := true
  reversed : Bool := false

def expandIri (ctx : Context) (value : String) (vocab docRelative : Bool) :
    Option String := Id.run do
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

def checkDirection (v : Json) : Parse Unit :=
  match v with
  | .null _ => pure ()
  | .str _ "ltr" | .str _ "rtl" => pure ()
  | v => invalidAt v.pos "invalid base direction: expected \"ltr\", \"rtl\" or null"

partial def defineTerm (localContext : Std.HashMap String (Nat × Json))
    (protectDefault override : Bool) (baseUrl : String) (d : Defining) (term : String)
    (keyPos : Nat) : Parse Defining := do
  match d.done.get? term with
  | some true => return d
  | some false =>
    invalidAt keyPos s!"cyclic IRI mapping: the definition of \"{term}\" depends on itself"
  | none => pure ()
  let some (_, value) := localContext.get? term | return d
  if isKeyword term then invalidAt keyPos s!"keyword redefinition: {term} cannot be defined"
  if looksLikeKeyword term then
    warnAt keyPos term s!"ignored the term \"{term}\": it has the form of a keyword"
    return { d with done := d.done.insert term true }
  let dependOn (d : Defining) (name : String) : Parse Defining :=
    match localContext.get? name with
    | some (p, _) =>
      if isKeyword name then pure d
      else defineTerm localContext protectDefault override baseUrl d name p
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
    | v => invalidAt v.pos (s!"invalid term definition: \"{term}\" must map to a string, " ++
      s!"an object or null, found {v.kind}")
  for (k, p, _) in fields do
    unless termKeys.contains k do invalidAt p s!"invalid term definition: unknown key \"{k}\""
  let mut t : Definition := { iri := none }
  match Json.get? fields "@reverse", Json.get? fields "@id" with
  | some r, _ =>
    if (Json.get? fields "@id").isSome || (Json.get? fields "@nest").isSome then
      invalidAt r.pos "invalid reverse property: @reverse cannot be used with @id or @nest"
    let s ← Json.stringOf r "@reverse"
    if looksLikeKeyword s && !isKeyword s then
      warnAt r.pos term
        s!"ignored the term \"{term}\": its @reverse \"{s}\" has the form of a keyword"
      return { ctx := { d.ctx with terms := d.ctx.terms.erase term }
               done := d.done.insert term true }
    let (d', iri) ← expandHere d s
    d := d'
    match iri with
    | some i =>
      unless i.startsWith "_:" || hasScheme i do
        invalidAt r.pos s!"invalid IRI mapping: \"{s}\" is not an IRI"
      t := { t with iri := some i, reverse := true }
    | none => invalidAt r.pos s!"invalid IRI mapping: \"{s}\" is not an IRI"
  | none, some (.null _) => pure ()
  | none, some (.str p s) =>
    if s == term then
      let (d', i) ← fromTerm d
      d := d'
      t := { t with iri := some i }
    else if looksLikeKeyword s && !isKeyword s then
      warnAt p term s!"ignored the term \"{term}\": its @id \"{s}\" has the form of a keyword"
      return { ctx := { d.ctx with terms := d.ctx.terms.erase term }
               done := d.done.insert term true }
    else
      let (d', iri) ← expandHere d s
      d := d'
      match iri with
      | some i =>
        if i == "@context" then invalidAt p "invalid keyword alias: @context cannot be aliased"
        unless isKeyword i || i.startsWith "_:" || hasScheme i do
          invalidAt p s!"invalid IRI mapping: \"{s}\" is not an IRI"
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
    t := { t with
      container := .unsupported "@index in a term definition (a property-valued index)" }
  if let some l := Json.get? fields "@language" then
    match l with
    | .null _ => t := { t with language := some none }
    | .str _ s => t := { t with language := some (some s) }
    | v => invalidAt v.pos "invalid language mapping: expected a string or null"
  if let some v := Json.get? fields "@direction" then checkDirection v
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
    if previous.isProtected && !override then
      unless previous.same t do
        invalidAt keyPos s!"protected term redefinition: \"{term}\" is protected"
      t := previous
  return { ctx := { d.ctx with terms := d.ctx.terms.insert term t }
           done := d.done.insert term true }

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
  if let some v := Json.get? fs "@direction" then checkDirection v
  let protectDefault ← match Json.get? fs "@protected" with
    | some v => Json.boolOf v "@protected"
    | none => pure false
  let localContext := fs.foldl (fun m (k, p, v) => m.insert k (p, v)) {}
  let mut d : Defining := { ctx }
  for (k, p, _) in fs do
    unless contextKeys.contains k do
      d ← defineTerm localContext protectDefault override baseUrl d k p
  return d.ctx

def asArray (v : Json) : Array Json :=
  match v with
  | .arr _ xs => xs
  | x => #[x]

partial def processContext (env : Env) (active : Context) (localContext : Json) (baseUrl : String)
    (stack : List String) (fromFile override : Bool) : Parse Context := do
  let mut result := active
  for item in asArray localContext do
    match item with
    | .null p =>
      if !override && result.terms.fold (fun b _ t => b || t.isProtected) false then
        invalidAt p "invalid context nullification: the active context has protected terms"
      result := { base := some env.document }
    | .str p ref =>
      let iri := resolveIri baseUrl ref
      if iri.startsWith "http://www.w3.org/ns/csvw" then
        invalidAt p
          s!"the context {iri} marks CSVW metadata; pass the CSV file it describes instead"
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
    | v =>
      invalidAt v.pos
        s!"invalid local context: expected an object, a string or null, found {v.kind}"
  return result

def withContext (env : Env) (ctx : Context) (fields : Array (String × Nat × Json)) :
    Parse Context :=
  match Json.get? fields "@context" with
  | some c => processContext env ctx c env.document [] false false
  | none => pure ctx

-- ANCHOR: expand-key
inductive Key where
  | keyword (k : String)
  | property (iri : String) (d : Definition)
  | nullTerm
  | dropped (reason : String)

def expandKey (ctx : Context) (key : String) : Key :=
  match expandIri ctx key true false, ctx.terms.get? key with
  | none, some _ => .nullTerm
  | none, none => .dropped s!"it has the form of a keyword, and JSON-LD has no keyword {key}"
  | some i, d =>
    if isKeyword i then .keyword i
    else if i.contains ':' then .property i (d.getD { iri := some i })
    else .dropped "it does not expand to an IRI (define it in the context or set @vocab)"
-- ANCHOR_END: expand-key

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
    match expandKey ctx key with
    | .keyword k =>
      if k == "@nest" && (ctx.terms.get? key).any (·.context.isSome) then
        unsupportedAt pos s!"a scoped context on the term \"{key}\", which stands for @nest"
      if k != "@nest" && e.keywords.any (·.1 == k) then
        invalidAt pos s!"colliding keywords: {k} is given twice"
      if k == "@index" && !(v matches .str ..) then
        invalidAt v.pos "invalid @index value: @index must be a string"
      e := { e with keywords := e.keywords.push (k, pos, v) }
    | .property i d =>
      unless hasScheme i do
        warnAt pos key (s!"the key \"{key}\" expands to {i}, which is not an absolute IRI: " ++
          "it gives no triple, and the nodes in its value are kept")
      e := { e with properties := e.properties.push (i, d, pos, v) }
    | .nullTerm => pure ()
    | .dropped reason => warnAt pos key s!"ignored the key \"{key}\": {reason}"
  return e

def checkOnly (e : Entries) (allowed : List String) (what : String) : Parse Unit := do
  for (k, p, _) in e.keywords do
    unless allowed.contains k do invalidAt p s!"invalid {what}: {k} cannot be used here"
  if let some (_, _, p, _) := e.properties[0]? then
    invalidAt p s!"invalid {what}: properties cannot be used here"

def blankOf (label : String) : Parse Node := do
  let name := if label.all (fun c => c.isAlphanum || c == '_' || c == '-') then label
    else String.join (label.toList.map fun c =>
      if c.isAlphanum then c.toString else s!"_{c.toNat}_")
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
      | .null _ => pure ()
      | x => invalidAt x.pos "invalid language map value: expected a string"
  return out

def valueObject (ctx : Context) (e : Entries) : Parse (Option Rdf.Term) := do
  checkOnly e ["@value", "@type", "@language", "@direction", "@index"] "value object"
  let some (_, v) := e.get? "@value" | return none
  if let some (_, d) := e.get? "@direction" then checkDirection d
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
      if datatype.isSome then
        invalidAt p "invalid value object: @type and @language cannot be used together"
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

def dropLanguageOnly (e : Entries) : Parse Bool := do
  match e.keywords.toList, e.properties.isEmpty with
  | [("@language", p, v)], true =>
    unless v matches .str .. do
      invalidAt v.pos "invalid language-tagged string: @language must be a string"
    warnAt p "@language" "ignored a map whose only entry is @language: it has no @value"
    return true
  | _, _ => return false

def listNode (env : Env) (items : Array Rdf.Term) : Parse Node :=
  if env.linked then collectionList items else pure (.iri (rdf "nil"))

def invalidReverseValue {α : Type} (pos : Nat) (found : String) : Parse α :=
  invalidAt pos s!"invalid reverse property value: a reverse property needs nodes, not {found}"

def emitTypes (ctx : Context) (subject : Node) (types : Json) : Parse Unit := do
  for ty in asArray types do
    let .str p s := ty | invalidAt ty.pos "invalid type value: expected a string"
    emit subject (rdf "type") (.node (← nodeOf ctx s p true))

def ignoreKeyword (k : String) (keyPos : Nat) (v : Json) : Parse Unit := do
  match k, v with
  | "@language", .str .. | "@direction", .str _ "ltr" | "@direction", .str _ "rtl" => pure ()
  | "@language", v => invalidAt v.pos "invalid language-tagged string: @language must be a string"
  | "@direction", v =>
    invalidAt v.pos "invalid base direction: @direction must be \"ltr\" or \"rtl\""
  | _, _ => pure ()
  warnAt keyPos s!"{k} in a node object"
    s!"ignored the keyword {k} in a node object: JSON-LD 1.1 ignores it there"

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
      let inner := { d with container := .none }
      fs.foldlM (fun acc (_, _, x) => return acc ++ (← objects env ctx inner x)) #[]
    else
      let some (terms, isList) ← objectValue env ctx d v.pos fs | return #[]
      if d.container == .list && !isList then
        if env.reversed then invalidReverseValue v.pos "lists"
        return #[.node (← listNode env terms)]
      return terms
  | x =>
    let t ← scalarTerm ctx d x
    if d.container == .list then return #[.node (← listNode env #[t])]
    return #[t]

partial def listOf (env : Env) (ctx : Context) (d : Definition) (items : Array Json) :
    Parse Node := do
  let mut terms : Array Rdf.Term := #[]
  for x in items do
    match x, d.container with
    | .arr _ ys, .list => terms := terms.push (.node (← listOf env ctx d ys))
    | .obj p fs, _ =>
      if let some (ts, _) := ← objectValue env ctx d p fs then terms := terms ++ ts
    | x, _ => terms := terms ++ (← objects env ctx { d with container := .none } x)
  listNode env terms

partial def objectValue (env : Env) (outer : Context) (d : Definition) (pos : Nat)
    (fs : Array (String × Nat × Json)) : Parse (Option (Array Rdf.Term × Bool)) := do
  let ctx ← withContext env outer fs
  let e ← entries ctx fs
  if (e.get? "@value").isSome then
    return (← valueObject ctx e).map fun t => (#[t], false)
  if ← dropLanguageOnly e then return none
  if let some (_, items) := e.get? "@list" then
    checkOnly e ["@list", "@index"] "list object"
    if env.reversed then invalidReverseValue pos "lists"
    return some (#[.node (← listOf env ctx d items.items)], true)
  if let some (_, items) := e.get? "@set" then
    checkOnly e ["@set", "@index"] "set object"
    let inner := { d with container := .none }
    let terms ← items.items.foldlM (fun acc x => return acc ++ (← objects env ctx inner x)) #[]
    return some (terms, false)
  return some (#[.node (← nodeObject env ctx e)], false)

partial def nodeObject (env : Env) (ctx : Context) (e : Entries) : Parse Node := do
  let subject ← match e.get? "@id" with
    | some (_, .str p s) => nodeOf ctx s p false
    | some (_, x) => invalidAt x.pos "invalid @id value: expected a string"
    | none => freshBlank
  if let some (_, types) := e.get? "@type" then emitTypes ctx subject types
  for (k, p, v) in e.keywords do
    match k with
    | "@id" | "@type" | "@index" => pure ()
    | "@graph" => graphContent env ctx (some subject) v
    | "@reverse" => reverseMap env ctx subject v
    | "@nest" => nested env ctx subject v
    | "@included" => unsupportedAt p "@included"
    | _ => ignoreKeyword k p v
  for (iri, d, _, v) in e.properties do
    property env ctx subject iri d false v
  return subject

partial def property (env : Env) (ctx : Context) (subject : Node) (iri : String)
    (d : Definition) (inReverseMap : Bool) (v : Json) : Parse Unit := do
  let inner ← match d.context with
    | some c => within c.path c.src (processContext env ctx c.json c.base [] false true)
    | none => pure ctx
  let linked := hasScheme iri
  let reversed := d.reverse || inReverseMap
  if reversed && d.container == .list && !(v matches .null _ | .obj ..) then
    invalidReverseValue v.pos "lists"
  for t in (← objects { env with linked, reversed } inner d v) do
    let (s, o) ← match d.reverse, inReverseMap, t with
      | false, false, t => pure (subject, t)
      | true, true, .node n => pure (subject, .node n)
      | _, _, .node n => pure (n, .node subject)
      | _, _, _ => invalidReverseValue v.pos "literals"
    if linked then emit s ⟨iri⟩ o

partial def reverseMap (env : Env) (outer : Context) (subject : Node) (v : Json) :
    Parse Unit := do
  let .obj _ fs := v | invalidAt v.pos "invalid @reverse value: expected an object"
  let ctx ← withContext env outer fs
  let e ← entries ctx fs
  if let some (k, p, _) := e.keywords[0]? then
    invalidAt p s!"invalid reverse property map: {k} cannot be used in @reverse"
  for (iri, d, _, x) in e.properties do
    property env ctx subject iri d true x

partial def nested (env : Env) (ctx : Context) (subject : Node) (v : Json) : Parse Unit := do
  for x in asArray v do
    let .obj _ fs := x | invalidAt x.pos "invalid @nest value: expected an object"
    if let some (_, p, _) := fs.find? (·.1 == "@context") then
      unsupportedAt p "@context inside a nested object (the value of a @nest key)"
    let e ← entries ctx fs
    for (k, p, y) in e.keywords do
      match k with
      | "@nest" => nested env ctx subject y
      | "@type" => emitTypes ctx subject y
      | "@index" => pure ()
      | "@value" | "@list" | "@set" =>
        invalidAt p s!"invalid @nest value: {k} cannot be used in a nested object"
      | "@id" | "@reverse" | "@graph" | "@included" =>
        unsupportedAt p s!"{k} inside a nested object (the value of a @nest key)"
      | _ => ignoreKeyword k p y
    for (iri, d, _, y) in e.properties do
      property env ctx subject iri d false y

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
  if (e.get? "@value").isSome then
    discard <| valueObject ctx e
    return
  if (e.get? "@list").isSome && e.properties.isEmpty &&
      e.keywords.all (["@list", "@index"].contains ·.1) then return
  if ← dropLanguageOnly e then return
  if let some (_, items) := e.get? "@set" then
    checkOnly e ["@set", "@index"] "set object"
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
    (files : Std.HashMap String ContextFile) : Warned (Except SyntaxError (Array Quad)) :=
  runReader (document { document := base, files } doc) true file path base src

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
      return .error { file := path, line, column, kind := .invalid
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
