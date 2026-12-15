import Std.Data.HashMap
import Std.Data.HashSet
import Leanonia.Check
import Leanonia.Import

namespace Leanonia.Shacl

inductive Node (B : Type) where
  | iri (i : IRI)
  | blank (b : B)
  deriving DecidableEq, Repr

inductive Term (B : Type) where
  | node (n : Node B)
  | lit (l : Literal)
  deriving DecidableEq, Repr

structure Triple (B : Type) where
  subject : Node B
  predicate : IRI
  object : Term B
  deriving DecidableEq, Repr

abbrev DataGraph (B : Type) := List (Triple B)

def Term.ofValue {B : Type} : Value IRI → Term B
  | .node i => .node (.iri i)
  | .lit l => .lit l

def rdfType : IRI := Rdf.rdf "type"
def subClassOf : IRI := ⟨"http://www.w3.org/2000/01/rdf-schema#subClassOf"⟩
def numericValue : IRI := Rdf.qudt "numericValue"
def unitOf : IRI := Rdf.qudt "unit"
def hrdfUnknown : IRI := Rdf.hrdf "Unknown"
def hrdfAbsent : IRI := Rdf.hrdf "Absent"
def hrdfVoid : IRI := Rdf.hrdf "Void"

inductive Datatype where
  | string | langString | boolean | integer | decimal | double | date
  deriving DecidableEq, Repr

inductive Op where
  | minInclusive | maxInclusive | minExclusive | maxExclusive
  deriving DecidableEq, Repr

inductive Bound where
  | number (d : Decimal)
  | date (d : Date)
  deriving DecidableEq, Repr

inductive PropertyPath where
  | pred (p : IRI)
  | inv (p : IRI)
  | seq (a b : PropertyPath)
  | oneOrMore (a : PropertyPath)
  deriving DecidableEq, Repr

inductive Shape where
  | any
  | cls (c : IRI)
  | datatype (dt : Datatype)
  | isNode
  | hasValue (v : Value IRI)
  | memberOf (vs : List (Value IRI))
  | compare (op : Op) (b : Bound)
  | not (s : Shape)
  | and (a b : Shape)
  | or (a b : Shape)
  | count (path : PropertyPath) (s : Shape) (min : Nat) (max : Option Nat)
  | all (path : PropertyPath) (s : Shape)
  deriving Repr

inductive TargetDecl where
  | cls (c : IRI)
  | subjectsOf (p : IRI)
  deriving DecidableEq, Repr

structure NamedShape where
  iri : IRI
  targets : List TargetDecl
  body : Shape
  message : String := ""
  deriving Repr

def anyOf : List Shape → Shape
  | [] => .memberOf []
  | [s] => s
  | s :: rest => .or s (anyOf rest)

def unknownShape : Shape := .cls hrdfUnknown
def absentShape : Shape := .hasValue (.node hrdfAbsent)
def voidShape : Shape := .cls hrdfVoid
def filledShape : Shape := .not (.or unknownShape (.or absentShape voidShape))
def markerShape : Shape := .or unknownShape absentShape

def numberLiteral : Shape := .or (.datatype .integer) (.datatype .decimal)

def wellFormedQuantity : Shape :=
  .and (.count (.pred numericValue) .any 1 (some 1))
    (.and (.all (.pred numericValue)
        (.or (.datatype .integer) (.or (.datatype .decimal) (.datatype .double))))
      (.and (.count (.pred unitOf) .any 1 (some 1)) (.all (.pred unitOf) .isNode)))

def quantityNode : Shape :=
  .or (.count (.pred numericValue) .any 1 none) (.count (.pred unitOf) .any 1 none)

def unitInShape (units : List IRI) : Shape :=
  .and (.count (.pred unitOf) .any 1 (some 1)) (.all (.pred unitOf) (.memberOf (units.map .node)))

def amountShape (op : Op) (b : Decimal) : Shape :=
  .and (.or wellFormedQuantity (.all (.pred numericValue) numberLiteral))
    (.and (.count (.pred numericValue) .any 1 none)
      (.all (.pred numericValue) (.compare op (.number b))))

def compareShape (op : Op) (k : Literal) : Shape :=
  match k.magnitude? with
  | none => .memberOf []
  | some (.date b) => .and (.datatype .date) (.compare op (.date b))
  | some (.number b none) => .or (.and numberLiteral (.compare op (.number b))) (amountShape op b)
  | some (.number b (some u)) => .and (unitInShape [u]) (amountShape op b)

section Export
variable (S : Schema)

def exportPath : Path S.Property → PropertyPath
  | .prop p => .pred (S.propertyIri p)
  | .inv p => .inv (S.propertyIri p)
  | .seq a b => .seq (exportPath a) (exportPath b)
  | .plus a => .oneOrMore (exportPath a)

def subclasses (c : S.Class) : List S.Class := S.classes.filter (S.isSubclass · c)

def isAShape (c : S.Class) : Shape := anyOf ((subclasses S c).map fun k => .cls (S.classIri k))

def rangeShape : Range S.Class → Shape
  | .string => .datatype .string
  | .text => .or (.datatype .string) (.datatype .langString)
  | .boolean => .datatype .boolean
  | .integer => .datatype .integer
  | .decimal => .datatype .decimal
  | .date => .datatype .date
  | .quantity _ => wellFormedQuantity
  | .entity c => isAShape S c
  | .anyEntity => .and .isNode (.not quantityNode)

def valueShape : ValueTest S.Class → Shape
  | .isA c => isAShape S c
  | .fits r => rangeShape S r
  | .unitIn units => unitInShape units
  | .atLeast k => compareShape .minInclusive k
  | .atMost k => compareShape .maxInclusive k
  | .greaterThan k => compareShape .minExclusive k
  | .lessThan k => compareShape .maxExclusive k
  | .oneOf values => .memberOf values
  | .not t => .not (valueShape t)
  | .and a b => .and (valueShape a) (valueShape b)
  | .or a b => .or (valueShape a) (valueShape b)

def testShape (path : PropertyPath) : Test S.Class → Shape
  | .stated => .count path .any 1 none
  | .minCount n => .count path (.not absentShape) n none
  | .maxCount n => .count path (.not (.or absentShape voidShape)) 0 (some n)
  | .each t => .all path (.or unknownShape (.or absentShape (.or voidShape (valueShape S t))))
  | .minCountOf n t =>
    .count path (.and (.not absentShape) (.or unknownShape (.or voidShape (valueShape S t)))) n none
  | .maxCountOf n t => .count path (.and filledShape (valueShape S t)) 0 (some n)
  | .consistent => .or (.count path filledShape 0 (some 0)) (.count path markerShape 0 (some 0))

def conditionShape : Condition S.Class S.Property → Shape
  | .always => .any
  | .is c => isAShape S c
  | .some path t => .count (exportPath S path) (.and filledShape (valueShape S t)) 1 none
  | .not c => .not (conditionShape c)
  | .and a b => .and (conditionShape a) (conditionShape b)
  | .or a b => .or (conditionShape a) (conditionShape b)

def exportTarget : Target S.Class S.Property → List TargetDecl
  | .classes cs => (S.classes.filter fun k => cs.any (S.isSubclass k ·)).map (.cls ∘ S.classIri)
  | .subjectsOf p => [.subjectsOf (S.propertyIri p)]

def ruleBody (r : Rule S.Class S.Property) : Shape :=
  match r.when with
  | .always => testShape S (exportPath S r.path) r.test
  | w => .or (.not (conditionShape S w)) (testShape S (exportPath S r.path) r.test)

def exportRule (r : Rule S.Class S.Property) : NamedShape :=
  { iri := ⟨S.shapeNamespace ++ r.name⟩, targets := exportTarget S r.target, body := ruleBody S r
    message := r.message }

def exportSchema : List NamedShape := S.allRules.map (exportRule S)

end Export

def mayEndInMarker {P : Type} : Path P → Bool
  | .prop _ => true
  | .inv _ => false
  | .seq _ b => mayEndInMarker b
  | .plus a => mayEndInMarker a

def startsForward {P : Type} : Path P → Bool
  | .prop _ => true
  | .inv _ => false
  | .seq a _ => startsForward a
  | .plus a => startsForward a

def pathExportable {P : Type} : Path P → Bool
  | .prop _ | .inv _ => true
  | .seq a b => pathExportable a && pathExportable b && (!mayEndInMarker a || startsForward b)
  | .plus a => pathExportable a && (!mayEndInMarker a || startsForward a)

def conditionExportable {C P : Type} : Condition C P → Bool
  | .some path _ => pathExportable path
  | .not c => conditionExportable c
  | .and a b | .or a b => conditionExportable a && conditionExportable b
  | _ => true

def ruleExportable {C P : Type} (r : Rule C P) : Bool :=
  pathExportable r.path && conditionExportable r.when

def isLangString : Value IRI → Bool
  | .lit (.langString _ _) => true
  | _ => false

def reservedProperties : List IRI := [rdfType, subClassOf, numericValue, unitOf]
def reservedClasses : List IRI := [hrdfUnknown, hrdfVoid]
def reservedRuleNames : List String := ["vocabulary", "import"]

def problems (S : Schema) : List String :=
  (S.properties.filter (reservedProperties.contains <| S.propertyIri ·)).map
    (s!"property IRI {S.propertyIri ·} is reserved by RDF, RDFS or QUDT") ++
  (S.classes.filter (reservedClasses.contains <| S.classIri ·)).map
    (s!"class IRI {S.classIri ·} is reserved by H-RDF") ++
  (S.allRules.filter (fun r => !ruleExportable r)).map (fun r =>
    s!"rule {r.name}: an inverse step follows a step that may end at a marker; " ++
      "a SHACL path would continue from the marker") ++
  (S.allRules.filter (fun r => r.listed.any isLangString)).map (fun r =>
    s!"rule {r.name}: oneOf lists a language-tagged string; " ++
      "SHACL engines compare language tags without case") ++
  (S.allRules.filter fun r =>
      reservedRuleNames.contains r.name || "void(".toList.isPrefixOf r.name.toList).map
    (s!"rule name {·.name} is reserved for report rows")

inductive Blank where
  | unknown (u : Option NodeId)
  | void (v : NodeId)
  | quantity (q : Quantity)
  | rawQuantity (amount : Literal) (unit : Option IRI)
  deriving DecidableEq, Hashable, Repr

abbrev RTerm := Term Blank

def litObject : Literal → RTerm
  | .quantity q => .node (.blank (.quantity q))
  | .rawQuantity v u => .node (.blank (.rawQuantity v u))
  | .string s => .lit (.string s)
  | .langString s l => .lit (.langString s l)
  | .boolean b => .lit (.boolean b)
  | .integer i => .lit (.integer i)
  | .decimal d => .lit (.decimal d)
  | .date d => .lit (.date d)
  | .raw lexical dt => .lit (.raw lexical dt)

def object (iri : NodeId → IRI) : Cell → RTerm
  | .filled (.node n) => .node (.iri (iri n))
  | .filled (.lit l) => litObject l
  | .unknown u => .node (.blank (.unknown u))
  | .absent => .node (.iri hrdfAbsent)
  | .void v => .node (.blank (.void v))

def twin : Literal → List Literal
  | .integer i => [.decimal ⟨i * 10, 1⟩]
  | .decimal d => [.decimal ⟨d.mantissa * 10, d.scale + 1⟩]
  | .raw lexical dt => if dt == Rdf.xsd "double" then ((Lexical.parseDouble lexical).map .decimal).toList
    else []
  | _ => []

def rawAmounts (v : Literal) : Option IRI → List Literal
  | some _ => v :: twin v
  | none => [v]

def describe : Cell → List (Triple Blank)
  | .unknown u => [⟨.blank (.unknown u), rdfType, .node (.iri hrdfUnknown)⟩]
  | .void v => [⟨.blank (.void v), rdfType, .node (.iri hrdfVoid)⟩]
  | .filled (.lit (.quantity q)) =>
    [⟨.blank (.quantity q), numericValue, .lit (.decimal q.value)⟩,
     ⟨.blank (.quantity q), unitOf, .node (.iri q.unit)⟩]
  | .filled (.lit (.rawQuantity v u)) =>
    (rawAmounts v u).map (fun a => ⟨.blank (.rawQuantity v u), numericValue, .lit a⟩) ++
      (u.map fun w => ⟨.blank (.rawQuantity v u), unitOf, .node (.iri w)⟩).toList
  | _ => []

section Render
variable {S : Schema}

def cellRows (g : Graph S) : List (NodeId × S.Property × Cell) :=
  let idx := Check.Index.build g
  idx.subjects.flatMap fun e => idx.cells.getD e []

def render (g : Graph S) (iri : NodeId → IRI) : DataGraph Blank :=
  g.types.map (fun (n, k) => ⟨.iri (iri n), rdfType, .node (.iri (S.classIri k))⟩) ++
    (cellRows g).map (fun (e, p, c) => ⟨.iri (iri e), S.propertyIri p, object iri c⟩) ++
    (cellRows g).flatMap (fun (_, _, c) => describe c)

end Render

def sh (s : String) : IRI := ⟨"http://www.w3.org/ns/shacl#" ++ s⟩

def Datatype.iri : Datatype → IRI
  | .string => Rdf.xsd "string"
  | .langString => Rdf.rdf "langString"
  | .boolean => Rdf.xsd "boolean"
  | .integer => Rdf.xsd "integer"
  | .decimal => Rdf.xsd "decimal"
  | .double => Rdf.xsd "double"
  | .date => Rdf.xsd "date"

def Datatype.pattern : Datatype → Option String
  | .integer => some "^[+-]?[0-9]+$"
  | .decimal => some "^[+-]?([0-9]+(\\.[0-9]*)?|\\.[0-9]+)$"
  | .double => some "^[+-]?([0-9]+(\\.[0-9]*)?|\\.[0-9]+)([eE][+-]?0*([0-9]{1,3}|1000))?$"
  | .boolean => some "^(true|false|1|0)$"
  | .date => some "^-?([1-9][0-9]{4,}|[0-9]{4})-[0-9]{2}-[0-9]{2}$"
  | _ => none

def Op.iri : Op → IRI
  | .minInclusive => sh "minInclusive"
  | .maxInclusive => sh "maxInclusive"
  | .minExclusive => sh "minExclusive"
  | .maxExclusive => sh "maxExclusive"

def quantityDatatype : IRI := ⟨"urn:leanonia:quantity"⟩

def litTerm : Literal → Rdf.Term
  | .string s => .typed s (Rdf.xsd "string")
  | .langString s l => .lang s l
  | .boolean b => .typed (if b then "true" else "false") (Rdf.xsd "boolean")
  | .integer i => .typed (toString i) (Rdf.xsd "integer")
  | .decimal d => .typed (toString d) (Rdf.xsd "decimal")
  | .date d => .typed (toString d) (Rdf.xsd "date")
  | .raw lexical dt => .typed lexical dt
  | .quantity q => .typed s!"{q.value} {q.unit}" quantityDatatype
  | .rawQuantity _ _ => .typed "" quantityDatatype

section Turtle
variable (pfx : List (String × String))

def localSafe (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "-" && s.all fun c => c.isAlphanum || c == '_' || c == '-'

def ttlIri (i : IRI) : String :=
  let fits := pfx.filter fun (_, ns) => i.val.startsWith ns && localSafe (i.val.drop ns.length).toString
  match fits.foldl (fun best x => match best with
      | some b => if x.2.length > b.2.length then some x else best
      | none => some x) none with
  | some (p, ns) => p ++ ":" ++ (i.val.drop ns.length).toString
  | none => "<" ++ Rdf.escapeIri i.val ++ ">"

def ttlLiteral (l : Literal) : String :=
  match litTerm l with
  | .typed s dt => "\"" ++ Rdf.escapeString s ++ "\"" ++
      (if dt == Rdf.xsd "string" then "" else "^^" ++ ttlIri pfx dt)
  | .lang s tag => "\"" ++ Rdf.escapeString s ++ "\"@" ++ tag
  | .node n => n.nquads

def ttlValue : Value IRI → String
  | .node i => ttlIri pfx i
  | .lit l => ttlLiteral pfx l

def ttlPath : PropertyPath → String
  | .pred p => ttlIri pfx p
  | .inv p => "[ sh:inversePath " ++ ttlIri pfx p ++ " ]"
  | .seq a b => "( " ++ ttlPath a ++ " " ++ ttlPath b ++ " )"
  | .oneOrMore a => "[ sh:oneOrMorePath " ++ ttlPath a ++ " ]"

def ttlBound : Bound → String
  | .number d => ttlLiteral pfx (.decimal d)
  | .date d => ttlLiteral pfx (.date d)

def orMembers : Shape → List Shape
  | .or a b => orMembers a ++ orMembers b
  | s => [s]

def andMembers : Shape → List Shape
  | .and a b => andMembers a ++ andMembers b
  | s => [s]

def pad (n : Nat) : String := "".pushn ' ' n

def block (indent : Nat) (pairs : List (String × String)) : String :=
  match pairs with
  | [] => "[ ]"
  | [(p, o)] => if o.contains '\n' then "[\n" ++ pad (indent + 2) ++ p ++ " " ++ o ++ "\n" ++ pad indent ++ "]"
    else "[ " ++ p ++ " " ++ o ++ " ]"
  | _ => "[\n" ++ " ;\n".intercalate (pairs.map fun (p, o) => pad (indent + 2) ++ p ++ " " ++ o) ++
    "\n" ++ pad indent ++ "]"

partial def nodePairs (indent : Nat) : Shape → List (String × String)
  | .any => []
  | .cls c => [("sh:class", ttlIri pfx c)]
  | .datatype dt => ("sh:datatype", ttlIri pfx dt.iri) ::
      (dt.pattern.map fun r => ("sh:pattern", ttlLiteral pfx (.string r))).toList
  | .isNode => [("sh:nodeKind", "sh:BlankNodeOrIRI")]
  | .hasValue v => [("sh:hasValue", ttlValue pfx v)]
  | .memberOf vs => [("sh:in", "( " ++ " ".intercalate (vs.map (ttlValue pfx)) ++ " )")]
  | .compare op b => [(ttlIri pfx op.iri, ttlBound pfx b)]
  | .not s => [("sh:not", block (indent + 2) (nodePairs (indent + 2) s))]
  | .and a b => nodePairs indent a ++ nodePairs indent b
  | .or a b => [("sh:or", "(\n" ++ "\n".intercalate ((orMembers (.or a b)).map fun m =>
      pad (indent + 4) ++ block (indent + 4) (nodePairs (indent + 4) m)) ++ "\n" ++ pad (indent + 2) ++ ")")]
  | .count path s mn mx => [("sh:property", block (indent + 2) (propertyPairs (indent + 2) (.count path s mn mx)))]
  | .all path s => [("sh:property", block (indent + 2) (propertyPairs (indent + 2) (.all path s)))]
where

  propertyPairs (indent : Nat) : Shape → List (String × String)
    | .count path s mn mx =>
      let bounds := (if mn > 0 then [(mn, "Min")] else []) ++ (mx.map fun m => (m, "Max")).toList
      ("sh:path", ttlPath pfx path) :: match s with
        | .any => bounds.map fun (n, k) => (s!"sh:{k.toLower}Count", toString n)
        | _ => if bounds.isEmpty then [] else
          ("sh:qualifiedValueShape", block (indent + 2) (nodePairs (indent + 2) s)) ::
            bounds.map fun (n, k) => (s!"sh:qualified{k}Count", toString n)
    | .all path s =>
      ("sh:path", ttlPath pfx path) ::
        if (andMembers s).any (fun m => match m with | .hasValue _ => true | _ => false) then
          [("sh:node", block (indent + 2) (nodePairs (indent + 2) s))]
        else nodePairs indent s
    | s => nodePairs indent s

def namedShape (n : NamedShape) : String :=
  let targets := n.targets.map fun
    | .cls c => ("sh:targetClass", ttlIri pfx c)
    | .subjectsOf p => ("sh:targetSubjectsOf", ttlIri pfx p)
  let message := if n.message.isEmpty then [] else [("sh:message", ttlLiteral pfx (.string n.message))]
  let (kind, body) := match n.body with
    | .count .. | .all .. => ("sh:PropertyShape", nodePairs.propertyPairs pfx 0 n.body)
    | b => ("sh:NodeShape", nodePairs pfx 0 b)
  ttlIri pfx n.iri ++ " a " ++ kind ++ " ;\n" ++
    " ;\n".intercalate ((targets ++ message ++ body).map fun (p, o) => "  " ++ p ++ " " ++ o) ++
    " .\n"

end Turtle

def fixedPrefixes : List (String × String) :=
  [("sh", "http://www.w3.org/ns/shacl#"), ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#"), ("hrdf", "http://example.org/hrdf-core#"),
   ("qudt", "http://qudt.org/schema/qudt/")]

def shapesTurtle (O : Ontology) (c : Context O.Aspect) : String :=
  let S := O.schemaOf c
  let pfx := fixedPrefixes ++ [("shapes", S.shapeNamespace)] ++
    O.prefixes.filter fun (p, _) => !(p == "shapes" || fixedPrefixes.any (·.1 == p))
  let header := pfx.map fun (p, ns) => s!"@prefix {p}: <{Rdf.escapeIri ns}> ."
  "\n".intercalate header ++ "\n\n" ++ "\n".intercalate ((exportSchema S).map (namedShape pfx))

def blankEntity (i : IRI) : String :=
  if i.val.startsWith "_:" then "urn:leanonia:blank:" ++ (i.val.drop 2).toString else i.val

def renderNTriples (triples : List (Triple Blank)) : String := Id.run do
  let mut labels : Std.HashMap Blank Nat := {}
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for t in triples do
    let mut parts : Array String := #[]
    for n in [some t.subject, match t.object with | .node n => some n | .lit _ => none] do
      match n with
      | some (.blank b) =>
        unless labels.contains b do labels := labels.insert b labels.size
      | _ => pure ()
    let node : Node Blank → String := fun
      | .iri i => "<" ++ Rdf.escapeIri (blankEntity i) ++ ">"
      | .blank b => s!"_:b{labels.getD b 0}"
    parts := parts.push (node t.subject)
    parts := parts.push ("<" ++ Rdf.escapeIri t.predicate.val ++ ">")
    parts := parts.push (match t.object with
      | .node n => node n
      | .lit l => (litTerm l).nquads)
    let line := " ".intercalate parts.toList ++ " ."
    unless seen.contains line do
      seen := seen.insert line
      out := out.push line
  return "\n".intercalate out.toList ++ (if out.isEmpty then "" else "\n")

section DataChecks
variable {S : Schema}

def nodes (g : Graph S) : List NodeId :=
  g.types.map (·.1) ++ (cellRows g).flatMap fun (e, _, c) => e :: match c with
    | .filled (.node n) => [n]
    | _ => []

def iriOwners (iri : NodeId → IRI) (ns : List NodeId) : Std.HashMap IRI NodeId :=
  ns.foldl (fun m n => m.insert (iri n) n) {}

def printsAsOther : Literal → Bool
  | .raw lexical dt => Lexical.literal lexical dt != .raw lexical dt
  | .date d => !d.valid
  | .rawQuantity v _ => printsAsOther v
  | _ => false

def dataProblems (g : Graph S) (iri : NodeId → IRI) : List String :=
  let ns := nodes g
  let owner := iriOwners iri ns
  (Util.dedup ((ns.filter fun n => owner[iri n]? != some n).map iri)).map
      (s!"two entities have the IRI {·}") ++
    (if ns.any (iri · == hrdfAbsent) then [s!"an entity has the IRI {hrdfAbsent}"] else []) ++
    (cellRows g).filterMap fun (e, _, c) => match c with
      | .filled (.lit l) =>
        if printsAsOther l then
          some (s!"{iri e}: Lean data writes {(litTerm l).nquads}, " ++
            "which a reader would read as another value")
        else none
      | _ => none

end DataChecks

def fileSafe (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.'

def exportProblems (O : Ontology) : List String :=
  O.contexts.flatMap fun c =>
    (problems (O.schemaOf c)).map (s!"{O.contextName c}: {·}") ++
      (if fileSafe (O.contextName c) then [] else
        [s!"context name {O.contextName c} is not a file name"])

end Leanonia.Shacl
