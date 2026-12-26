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

inductive Xsd where
  | string | langString | boolean | integer | decimal | double | date
  | dateTime (zoned : Bool)
  deriving DecidableEq, Repr

inductive Op where
  | minInclusive | maxInclusive | minExclusive | maxExclusive
  deriving DecidableEq, Repr

inductive Bound where
  | number (d : Decimal)
  | date (d : Date)
  | dateTime (t : DateTime)
  deriving DecidableEq, Repr

inductive PropertyPath where
  | pred (p : IRI)
  | inv (p : IRI)
  | seq (a b : PropertyPath)
  | alternative (a b : PropertyPath)
  | oneOrMore (a : PropertyPath)
  | zeroOrMore (a : PropertyPath)
  deriving DecidableEq, Repr

inductive PairOp where
  | equals | disjoint | lessThan | lessThanOrEquals
  deriving DecidableEq, Repr

inductive Shape where
  | any
  | cls (c : IRI)
  | datatype (dt : Xsd)
  | isNode
  | isIri
  | hasValue (v : Value IRI)
  | memberOf (vs : List (Value IRI))
  | compare (op : Op) (b : Bound)
  | minLength (n : Nat)
  | maxLength (n : Nat)
  | pattern (allowed : List (Char × Char)) (min : Nat) (max : Option Nat)
  | not (s : Shape)
  | and (a b : Shape)
  | or (a b : Shape)
  | count (path : PropertyPath) (s : Shape) (min : Nat) (max : Option Nat)
  | all (path : PropertyPath) (s : Shape)
  | pair (op : PairOp) (path : PropertyPath) (other : IRI)
  | node (s : Shape)
  deriving Repr

inductive TargetDecl where
  | cls (c : IRI)
  | subjectsOf (p : IRI)
  | objectsOf (p : IRI)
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
def nonEntityShape : Shape := .or (.not .isIri) absentShape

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
  | some (.dateTime b) => .and (.datatype (.dateTime b.zoned)) (.compare op (.dateTime b))
  | some (.number b none) => .or (.and numberLiteral (.compare op (.number b))) (amountShape op b)
  | some (.number b (some u)) => .and (unitInShape [u]) (amountShape op b)

def noFilled (path : PropertyPath) : Shape := .count path filledShape 0 (some 0)

def noVoidAt (path : PropertyPath) : Shape := .count path voidShape 0 (some 0)

def orderKinds : List Shape :=
  [numberLiteral, .datatype .date, .datatype (.dateTime true), .datatype (.dateTime false)]

def sameKind (path : PropertyPath) (other : IRI) : Shape :=
  anyOf (orderKinds.map fun k => .and (.all path k) (.all (.pred other) k))

def pairShape (path : PropertyPath) (other : IRI) (sure : Bool) (op : PairOp) : Shape :=
  let compared : Shape := match op with
    | .equals => .or (.and (noFilled path) (noFilled (.pred other))) (.pair op path other)
    | .disjoint => .or (noFilled path) (.or (noFilled (.pred other)) (.pair op path other))
    | .lessThan | .lessThanOrEquals => .or (noFilled path) (.or (noFilled (.pred other))
        (.and (sameKind path other) (.pair op path other)))
  if sure then .and compared (.and (noVoidAt path) (noVoidAt (.pred other))) else compared

def datatypeShape : Datatype → Shape
  | .string => .datatype .string
  | .langString => .datatype .langString
  | .boolean => .datatype .boolean
  | .integer => .datatype .integer
  | .decimal => .datatype .decimal
  | .date => .datatype .date
  | .dateTime => .or (.datatype (.dateTime true)) (.datatype (.dateTime false))
  | .dateTimeStamp => .datatype (.dateTime true)

section Export
variable (S : Schema)

def exportPath : Path S.Property → PropertyPath
  | .prop p => .pred (S.propertyIri p)
  | .inv p => .inv (S.propertyIri p)
  | .seq a b => .seq (exportPath a) (exportPath b)
  | .alternative a b => .alternative (exportPath a) (exportPath b)
  | .plus a => .oneOrMore (exportPath a)
  | .zeroOrMore a => .zeroOrMore (exportPath a)

def subclasses (c : S.Class) : List S.Class := S.classes.filter (S.isSubclass · c)

def isAShape (c : S.Class) : Shape := anyOf ((subclasses S c).map fun k => .cls (S.classIri k))

def rangeShape : Range S.Class → Shape
  | .string => datatypeShape .string
  | .text => .or (datatypeShape .string) (datatypeShape .langString)
  | .langString => datatypeShape .langString
  | .boolean => datatypeShape .boolean
  | .integer => datatypeShape .integer
  | .decimal => datatypeShape .decimal
  | .date => datatypeShape .date
  | .dateTime => datatypeShape .dateTime
  | .dateTimeStamp => datatypeShape .dateTimeStamp
  | .datatypes allowed => anyOf (allowed.map datatypeShape)
  | .quantity _ => wellFormedQuantity
  | .entity c => isAShape S c
  | .anyEntity => .and .isNode (.not quantityNode)

mutual

def valueShape (sure : Bool) : ValueTest S.Class S.Property → Shape
  | .isA c => isAShape S c
  | .fits r => rangeShape S r
  | .unitIn units => unitInShape units
  | .atLeast k => compareShape .minInclusive k
  | .atMost k => compareShape .maxInclusive k
  | .greaterThan k => compareShape .minExclusive k
  | .lessThan k => compareShape .maxExclusive k
  | .oneOf values => .memberOf values
  | .minLength n => .minLength n
  | .maxLength n => .maxLength n
  | .pattern allowed min max => .pattern allowed min max
  | .not t => .not (valueShape (!sure) t)
  | .and a b => .and (valueShape sure a) (valueShape sure b)
  | .or a b => .or (valueShape sure a) (valueShape sure b)
  | .property path t => .node (testShape (exportPath S path) sure t)

def testShape (path : PropertyPath) (sure : Bool) : Test S.Class S.Property → Shape
  | .stated => .count path .any 1 none
  | .minCount n =>
    .count path (if sure then .not (.or absentShape voidShape) else .not absentShape) n none
  | .maxCount n =>
    .count path (if sure then .not absentShape else .not (.or absentShape voidShape)) 0 (some n)
  | .each t => .all path (.or unknownShape (.or absentShape
      (if sure then .and filledShape (valueShape sure t) else .or voidShape (valueShape sure t))))
  | .minCountOf n t =>
    .count path (if sure then .or unknownShape (.and filledShape (valueShape sure t))
      else .and (.not absentShape) (.or unknownShape (.or voidShape (valueShape sure t)))) n none
  | .maxCountOf n t =>
    .count path (if sure then .or voidShape (.and filledShape (valueShape (!sure) t))
      else .and filledShape (valueShape (!sure) t)) 0 (some n)
  | .consistent =>
    .or (.count path (if sure then .not markerShape else filledShape) 0 (some 0))
      (.count path markerShape 0 (some 0))
  | .equals p => pairShape path (S.propertyIri p) sure .equals
  | .disjoint p => pairShape path (S.propertyIri p) sure .disjoint
  | .lessThan p => pairShape path (S.propertyIri p) sure .lessThan
  | .lessThanOrEquals p => pairShape path (S.propertyIri p) sure .lessThanOrEquals
  | .not t => .not (testShape path (!sure) t)

end

def conditionShape (sure : Bool) : Condition S.Class S.Property → Shape
  | .always => .any
  | .is c => isAShape S c
  | .some path t => .count (exportPath S path) (.and filledShape (valueShape S sure t)) 1 none
  | .not c => .not (conditionShape (!sure) c)
  | .and a b => .and (conditionShape sure a) (conditionShape sure b)
  | .or a b => .or (conditionShape sure a) (conditionShape sure b)

def exportTarget : Target S.Class S.Property → List TargetDecl
  | .classes cs => (S.classes.filter fun k => cs.any (S.isSubclass k ·)).map (.cls ∘ S.classIri)
  | .subjectsOf p => [.subjectsOf (S.propertyIri p)]
  | .objectsOf p => [.objectsOf (S.propertyIri p)]

def ruleBody (r : Rule S.Class S.Property) : Shape :=
  match r.when with
  | .always => testShape S (exportPath S r.path) false r.test
  | w => .or (.not (conditionShape S true w)) (testShape S (exportPath S r.path) false r.test)

def guardBody {C P : Type} : Target C P → Shape → Shape
  | .objectsOf _, s => .or nonEntityShape s
  | _, s => s

def exportRule (r : Rule S.Class S.Property) : NamedShape :=
  { iri := ⟨S.shapeNamespace ++ r.name⟩, targets := exportTarget S r.target
    body := guardBody r.target (ruleBody S r), message := r.message }

def exportSchema : List NamedShape := S.allRules.map (exportRule S)

end Export

def mayEndInMarker {P : Type} : Path P → Bool
  | .prop _ => true
  | .inv _ => false
  | .seq a b => mayEndInMarker b || b.nullable && mayEndInMarker a
  | .alternative a b => mayEndInMarker a || mayEndInMarker b
  | .plus a | .zeroOrMore a => mayEndInMarker a

def startsForward {P : Type} : Path P → Bool
  | .prop _ => true
  | .inv _ => false
  | .seq a b => startsForward a && (!a.nullable || startsForward b)
  | .alternative a b => startsForward a && startsForward b
  | .plus a | .zeroOrMore a => startsForward a

def pathExportable {P : Type} : Path P → Bool
  | .prop _ | .inv _ => true
  | .seq a b => pathExportable a && pathExportable b && (!mayEndInMarker a || startsForward b)
  | .alternative a b => pathExportable a && pathExportable b
  | .plus a | .zeroOrMore a => pathExportable a && (!mayEndInMarker a || startsForward a)

def conditionExportable {C P : Type} : Condition C P → Bool
  | .some path _ => pathExportable path
  | .not c => conditionExportable c
  | .and a b | .or a b => conditionExportable a && conditionExportable b
  | _ => true

def comparison? {C P : Type} : Test C P → Option (PairOp × P)
  | .equals p => some (.equals, p)
  | .disjoint p => some (.disjoint, p)
  | .lessThan p => some (.lessThan, p)
  | .lessThanOrEquals p => some (.lessThanOrEquals, p)
  | .not t => comparison? t
  | _ => none

def ordered {C P : Type} (t : Test C P) : Bool :=
  match comparison? t with
  | some (.lessThan, _) | some (.lessThanOrEquals, _) => true
  | _ => false

mutual

def valueNested {C P : Type} : ValueTest C P → List (Path P × Test C P)
  | .not t => valueNested t
  | .and a b | .or a b => valueNested a ++ valueNested b
  | .property path t => (path, t) :: testNested t
  | _ => []

def testNested {C P : Type} : Test C P → List (Path P × Test C P)
  | .each t | .minCountOf _ t | .maxCountOf _ t => valueNested t
  | .not t => testNested t
  | _ => []

end

def nestedShapes {C P : Type} (r : Rule C P) : List (Path P × Test C P) :=
  r.pathTests.flatMap (valueNested ·.2)

def valueProperties {C P : Type} : ValueTest C P → List (Path P × Test C P)
  | .not t => valueProperties t
  | .and a b | .or a b => valueProperties a ++ valueProperties b
  | .property path t => [(path, t)]
  | _ => []

def valueExportable {C P : Type} (t : ValueTest C P) : Bool :=
  (valueNested t).all (pathExportable ·.1)

def ruleExportable {C P : Type} (r : Rule C P) : Bool :=
  pathExportable r.path && conditionExportable r.when && r.pathTests.all (valueExportable ·.2)

def charsetProblem? (allowed : List (Char × Char)) : Option String :=
  if allowed.isEmpty then some "a pattern lists no characters; SHACL engines reject an empty set"
  else if allowed.any fun (lo, hi) => hi < lo then
    some "a pattern has an interval that starts after it ends; SHACL engines reject it"
  else if allowed.any fun (lo, hi) => lo.val < 32 || lo.val ≤ 127 && 127 ≤ hi.val then
    some ("a pattern allows a control character; " ++
      "SHACL engines differ on a line break at the end of a value")
  else none

def lengthProblem? (min : Nat) (max : Option Nat) : Option String :=
  let bound := max.getD min
  if bound < min then
    some (s!"a pattern allows at most {bound} characters but at least {min}; " ++
      "SHACL engines reject it")
  else if 2147483647 < bound then
    some "a pattern repeats more than 2147483647 times; SHACL engines reject it"
  else none

def valueProblems {C P : Type} : ValueTest C P → List String
  | .pattern allowed min max => (charsetProblem? allowed).toList ++ (lengthProblem? min max).toList
  | .minLength 0 => ["minLength is 0; SHACL engines differ on a blank node"]
  | .not t => valueProblems t
  | .and a b | .or a b => valueProblems a ++ valueProblems b
  | _ => []

def objectOrderProblem? {C P : Type} (r : Rule C P) : Option String :=
  let leaves (path : Path P) : Bool := path.nullable || !startsForward path
  match r.target with
  | .objectsOf _ =>
    if leaves r.path && (ordered r.test || (testNested r.test).any (ordered ·.2)) ||
        r.when.pathTests.any fun u => leaves u.1 && (valueNested u.2).any (ordered ·.2) then
      some ("an order comparison on the objects of a property follows a path that may stay at " ++
        "the object or start with an inverse step; " ++
        "SHACL engines stop on a blank node in an order comparison")
    else none
  | _ => none

def nestedOrderProblem? {C P : Type} (r : Rule C P) : Option String :=
  if (nestedShapes r).any fun u => u.1.nullable && ordered u.2 then
    some ("an order comparison in a nested shape follows a path that may stay at the value; " ++
      "SHACL engines also evaluate a nested shape at a marker " ++
      "and stop on a blank node in an order comparison")
  else none

def isLangString : Value IRI → Bool
  | .lit (.langString _ _) => true
  | _ => false

def reservedProperties : List IRI := [rdfType, subClassOf, numericValue, unitOf]
def reservedClasses : List IRI := [hrdfUnknown, hrdfVoid]
def reservedRuleNames : List String := ["vocabulary", "import"]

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
  | .dateTime t => .lit (.dateTime t)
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

def Xsd.iri : Xsd → IRI
  | .string => Rdf.xsd "string"
  | .langString => Rdf.rdf "langString"
  | .boolean => Rdf.xsd "boolean"
  | .integer => Rdf.xsd "integer"
  | .decimal => Rdf.xsd "decimal"
  | .double => Rdf.xsd "double"
  | .date => Rdf.xsd "date"
  | .dateTime _ => Rdf.xsd "dateTime"

def Xsd.pattern : Xsd → Option String
  | .integer => some "^[+-]?[0-9]+$"
  | .decimal => some "^[+-]?([0-9]+(\\.[0-9]*)?|\\.[0-9]+)$"
  | .double => some "^[+-]?([0-9]+(\\.[0-9]*)?|\\.[0-9]+)([eE][+-]?0*([0-9]{1,3}|1000))?$"
  | .boolean => some "^(true|false|1|0)$"
  | .date => some "^-?([1-9][0-9]{4,}|[0-9]{4})-[0-9]{2}-[0-9]{2}$"
  | .dateTime true => some "^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(\\.[0-9]+)?(Z|[+-](0[0-9]|1[0-3]):[0-5][0-9]|[+-]14:00)$"
  | .dateTime false => some "^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(\\.[0-9]+)?$"
  | _ => none

def Op.iri : Op → IRI
  | .minInclusive => sh "minInclusive"
  | .maxInclusive => sh "maxInclusive"
  | .minExclusive => sh "minExclusive"
  | .maxExclusive => sh "maxExclusive"

def PairOp.iri : PairOp → IRI
  | .equals => sh "equals"
  | .disjoint => sh "disjoint"
  | .lessThan => sh "lessThan"
  | .lessThanOrEquals => sh "lessThanOrEquals"

def quantityDatatype : IRI := ⟨"urn:leanonia:quantity"⟩

def litTerm : Literal → Rdf.Term
  | .string s => .typed s (Rdf.xsd "string")
  | .langString s l => .lang s l
  | .boolean b => .typed (if b then "true" else "false") (Rdf.xsd "boolean")
  | .integer i => .typed (toString i) (Rdf.xsd "integer")
  | .decimal d => .typed (toString d) (Rdf.xsd "decimal")
  | .date d => .typed (toString d) (Rdf.xsd "date")
  | .dateTime t => .typed t.lexical (Rdf.xsd "dateTime")
  | .raw lexical dt => .typed lexical dt
  | .quantity q => .typed s!"{q.value} {q.unit}" quantityDatatype
  | .rawQuantity _ _ => .typed "" quantityDatatype

def classChar (ch : Char) : String :=
  if ['\\', '[', ']', '^', '-'].contains ch then "\\" ++ ch.toString else ch.toString

def charsetPattern (allowed : List (Char × Char)) (min : Nat) (max : Option Nat) : String :=
  let ranges := allowed.map fun (lo, hi) =>
    if lo == hi then classChar lo else classChar lo ++ "-" ++ classChar hi
  "^[" ++ String.join ranges ++ "]{" ++ toString min ++ "," ++ (max.map toString).getD "" ++ "}$"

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
  | .alternative a b => "[ sh:alternativePath ( " ++ ttlPath a ++ " " ++ ttlPath b ++ " ) ]"
  | .oneOrMore a => "[ sh:oneOrMorePath " ++ ttlPath a ++ " ]"
  | .zeroOrMore a => "[ sh:zeroOrMorePath " ++ ttlPath a ++ " ]"

def ttlBound : Bound → String
  | .number d => ttlLiteral pfx (.decimal d)
  | .date d => ttlLiteral pfx (.date d)
  | .dateTime t => ttlLiteral pfx (.dateTime t)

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

def repeatablePredicates : List String :=
  ["sh:property", "sh:class", "sh:hasValue", "sh:not", "sh:and", "sh:or", "sh:node"]

def clashes (pa pb : List String) : Bool :=
  pa.any fun p => !repeatablePredicates.contains p && pb.contains p

def wrapsInNode (s : Shape) : Bool :=
  (andMembers s).any fun m => match m with | .hasValue _ => true | _ => false

partial def nodePairs (indent : Nat) : Shape → List (String × String)
  | .any => []
  | .cls c => [("sh:class", ttlIri pfx c)]
  | .datatype dt => ("sh:datatype", ttlIri pfx dt.iri) ::
      (dt.pattern.map fun r => ("sh:pattern", ttlLiteral pfx (.string r))).toList
  | .isNode => [("sh:nodeKind", "sh:BlankNodeOrIRI")]
  | .isIri => [("sh:nodeKind", "sh:IRI")]
  | .hasValue v => [("sh:hasValue", ttlValue pfx v)]
  | .memberOf vs => [("sh:in", "( " ++ " ".intercalate (vs.map (ttlValue pfx)) ++ " )")]
  | .compare op b => [(ttlIri pfx op.iri, ttlBound pfx b)]
  | .minLength n => [("sh:minLength", toString n)]
  | .maxLength n => [("sh:maxLength", toString n)]
  | .pattern allowed min max =>
    [("sh:pattern", ttlLiteral pfx (.string (charsetPattern allowed min max))),
     ("sh:not", block (indent + 2) [("sh:pattern", ttlLiteral pfx (.string "\n$"))])]
  | .not s => [("sh:not", block (indent + 2) (nodePairs (indent + 2) s))]
  | .and a b =>
    let pa := nodePairs indent a
    let pb := nodePairs indent b
    if clashes (pa.map (·.1)) (pb.map (·.1)) then [("sh:and", shapeList indent [a, b])]
    else pa ++ pb
  | .or a b => [("sh:or", shapeList indent (orMembers (.or a b)))]
  | .count path s mn mx => [("sh:property", block (indent + 2) (propertyPairs (indent + 2) (.count path s mn mx)))]
  | .all path s => [("sh:property", block (indent + 2) (propertyPairs (indent + 2) (.all path s)))]
  | .pair op path other => [("sh:property", block (indent + 2)
      [("sh:path", ttlPath pfx path), (ttlIri pfx op.iri, ttlIri pfx other)])]
  | .node s => [("sh:node", block (indent + 2) (nodePairs (indent + 2) s))]
where

  shapeList (indent : Nat) (members : List Shape) : String :=
    "(\n" ++ "\n".intercalate (members.map fun m =>
      pad (indent + 4) ++ block (indent + 4) (nodePairs (indent + 4) m)) ++ "\n" ++ pad (indent + 2) ++ ")"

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
        if wrapsInNode s then [("sh:node", block (indent + 2) (nodePairs (indent + 2) s))]
        else nodePairs indent s
    | s => nodePairs indent s

def namedShape (n : NamedShape) : String :=
  let targets := n.targets.map fun
    | .cls c => ("sh:targetClass", ttlIri pfx c)
    | .subjectsOf p => ("sh:targetSubjectsOf", ttlIri pfx p)
    | .objectsOf p => ("sh:targetObjectsOf", ttlIri pfx p)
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

def Shape.keys : Shape → List String
  | .any => []
  | .cls _ => ["sh:class"]
  | .datatype dt => "sh:datatype" :: (dt.pattern.map fun _ => "sh:pattern").toList
  | .isNode | .isIri => ["sh:nodeKind"]
  | .hasValue _ => ["sh:hasValue"]
  | .memberOf _ => ["sh:in"]
  | .compare op _ => [ttlIri fixedPrefixes op.iri]
  | .minLength _ => ["sh:minLength"]
  | .maxLength _ => ["sh:maxLength"]
  | .pattern .. => ["sh:pattern", "sh:not"]
  | .not _ => ["sh:not"]
  | .and a b =>
    let ka := a.keys
    let kb := b.keys
    if clashes ka kb then ["sh:and"] else ka ++ kb
  | .or .. => ["sh:or"]
  | .count .. | .all .. | .pair .. => ["sh:property"]
  | .node _ => ["sh:node"]

def Shape.levels (member : Bool) : Shape → Nat
  | .pattern .. => 1
  | .not s => s.levels false + 1
  | .and a b => max (a.levels false) (b.levels false) + if clashes a.keys b.keys then 1 else 0
  | .or a b => max (a.levels true) (b.levels true) + if member then 0 else 1
  | .count _ .any _ _ | .count _ _ 0 none | .pair .. => 1
  | .count _ s _ _ => s.levels false + 2
  | .all _ s => s.levels false + if wrapsInNode s then 2 else 1
  | .node s => s.levels false + 1
  | _ => 0

def NamedShape.levels (n : NamedShape) : Nat :=
  match n.body with
  | .count .. | .all .. => n.body.levels false - 1
  | b => b.levels false

def pyshaclDepth : Nat := 15

def depthProblem? (n : NamedShape) : Option String :=
  if n.levels < pyshaclDepth then none
  else some (s!"the SHACL shape nests shapes {n.levels} levels deep; " ++
    s!"pySHACL stops at {pyshaclDepth} levels by default")

def problems (S : Schema) : List String :=
  (S.properties.filter (reservedProperties.contains <| S.propertyIri ·)).map
    (s!"property IRI {S.propertyIri ·} is reserved by RDF, RDFS or QUDT") ++
  (S.classes.filter (reservedClasses.contains <| S.classIri ·)).map
    (s!"class IRI {S.classIri ·} is reserved by H-RDF") ++
  (S.allRules.filter (fun r => !(pathExportable r.path && conditionExportable r.when &&
      (nestedShapes r).all (pathExportable ·.1)))).map
    (fun r => s!"rule {r.name}: an inverse step follows a step that may end at a marker; " ++
      "a SHACL path would continue from the marker") ++
  (S.allRules.filter (fun r => !(nestedShapes r).all (startsForward ·.1))).map
    (fun r => s!"rule {r.name}: the path of a nested shape may start with an inverse step; " ++
      "SHACL engines also evaluate a nested shape at a marker " ++
      "and would continue from the marker") ++
  (S.allRules.filter (fun r => r.listed.any isLangString)).map (fun r =>
    s!"rule {r.name}: oneOf lists a language-tagged string; " ++
      "SHACL engines compare language tags without case") ++
  (S.allRules.filter fun r =>
      reservedRuleNames.contains r.name || "void(".toList.isPrefixOf r.name.toList).map
    (s!"rule name {·.name} is reserved for report rows") ++
  S.allRules.flatMap fun r =>
    (r.pathTests.flatMap (valueProblems ·.2) ++
      (nestedShapes r).flatMap (·.2.valueTests.flatMap valueProblems) ++
      (objectOrderProblem? r).toList ++ (nestedOrderProblem? r).toList ++
      (depthProblem? (exportRule S r)).toList).map (s!"rule {r.name}: {·}")

def shapesTurtle (O : Ontology) (c : Context O.Aspect) : String :=
  let S := O.schemaOf c
  let pfx := fixedPrefixes ++ [("shapes", S.shapeNamespace)] ++
    O.prefixes.filter fun (p, _) => !(p == "shapes" || fixedPrefixes.any (·.1 == p))
  let header := pfx.map fun (p, ns) => s!"@prefix {p}: <{Rdf.escapeIri ns}> ."
  "\n".intercalate header ++ "\n\n" ++ "\n".intercalate ((exportSchema S).map (namedShape pfx))

def blankPrefix : String := "urn:leanonia:blank:"

def blankEntity (i : IRI) : String :=
  if i.val.startsWith "_:" then blankPrefix ++ (i.val.drop 2).toString else i.val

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
  | .dateTime t => !t.valid
  | .rawQuantity v _ => printsAsOther v
  | _ => false

def outsideYears : Literal → Bool
  | .raw lexical dt => dt == Rdf.xsd "dateTime" && (DateTime.parse lexical).isNone &&
    (DateTime.parse (Lexical.withoutZone lexical)).isSome
  | _ => false

def writesBlank : Cell → Bool
  | .unknown _ | .void _ | .filled (.lit (.quantity _)) | .filled (.lit (.rawQuantity _ _)) => true
  | _ => false

def capitalTag : Cell → Bool
  | .filled (.lit (.langString _ tag)) => tag.any Char.isUpper
  | _ => false

def PairOp.refuses : PairOp → Cell → Bool
  | .equals | .disjoint => capitalTag
  | .lessThan | .lessThanOrEquals => writesBlank

def PairOp.refusal : PairOp → String
  | .equals | .disjoint =>
    "a language tag with capital letters; SHACL engines compare language tags without case"
  | .lessThan | .lessThanOrEquals => "an unknown, void or quantity value, which RDF writes as " ++
    "a blank node; SHACL engines stop on a blank node in an order comparison"

def mixedCells (cells : List Cell) : Bool :=
  cells.any (·.filled?.isSome) && cells.any (·.filled?.isNone)

def targetsOf (idx : Check.Index S) (r : Rule S.Class S.Property) : List NodeId :=
  (idx.candidates r.target).filter (idx.isTarget r.target)

def nextValues (idx : Check.Index S) (path : Path S.Property) (xs : List (Value NodeId)) :
    List (Value NodeId) :=
  Util.dedup (xs.flatMap fun x => (idx.follow path x).filterMap Slot.filled?)

mutual

def valueFoci (idx : Check.Index S) (xs : List (Value NodeId)) :
    ValueTest S.Class S.Property → List (Path S.Property × Test S.Class S.Property × Value NodeId)
  | .not t => valueFoci idx xs t
  | .and a b | .or a b => valueFoci idx xs a ++ valueFoci idx xs b
  | .property path t => xs.map (path, t, ·) ++ testFoci idx path xs t
  | _ => []

def testFoci (idx : Check.Index S) (path : Path S.Property) (xs : List (Value NodeId)) :
    Test S.Class S.Property → List (Path S.Property × Test S.Class S.Property × Value NodeId)
  | .each t | .minCountOf _ t | .maxCountOf _ t => valueFoci idx (nextValues idx path xs) t
  | .not t => testFoci idx path xs t
  | _ => []

end

def nestedFoci (idx : Check.Index S) (r : Rule S.Class S.Property) :
    List (Path S.Property × Test S.Class S.Property × Value NodeId) :=
  let xs := (targetsOf idx r).map Value.node
  xs.map (r.path, r.test, ·) ++ testFoci idx r.path xs r.test ++
    r.when.pathTests.flatMap fun u => valueFoci idx (nextValues idx u.1 xs) u.2

def valueName (iri : NodeId → IRI) : Value NodeId → String
  | .node n => toString (iri n)
  | .lit l => (litTerm l).nquads

def comparisonProblems (g : Graph S) (iri : NodeId → IRI) : List String :=
  let idx := Check.Index.build g
  S.allRules.flatMap fun r => (nestedFoci idx r).flatMap fun q =>
    (comparison? q.2.1).toList.flatMap fun (op, p) =>
      let sides := [q.1, .prop p].map fun π => idx.follow π q.2.2
      ((if sides.any mixedCells then
          ["a value next to a mark or a void on one side; SHACL compares every value node"]
        else []) ++
        (if sides.any (·.any op.refuses) then [op.refusal] else [])).map
        (s!"rule {r.name}: {valueName iri q.2.2} has " ++ ·)

def blankValue (iri : NodeId → IRI) : Cell → Option IRI
  | .filled (.node n) => if (iri n).val.startsWith "_:" then some (iri n) else none
  | _ => none

def measuredProblems (g : Graph S) (iri : NodeId → IRI) : List String :=
  let idx := Check.Index.build g
  S.allRules.flatMap fun r =>
    let measured := ((nestedFoci idx r).filter (·.2.1.valueTests.any ValueTest.measures)).map
        (fun q => (q.1, q.2.2)) ++
      (targetsOf idx r).flatMap fun e =>
        (r.when.pathTests.filter (·.2.measures)).map fun u => (u.1, Value.node e)
    measured.flatMap fun u =>
      ((idx.follow u.1 u.2).filterMap (blankValue iri)).map fun i =>
        s!"rule {r.name}: {valueName iri u.2} has the value {i}, which the view writes as an " ++
          "urn:leanonia:blank: IRI; SHACL engines would measure that IRI instead"

def tagCaseProblems (g : Graph S) (iri : NodeId → IRI) : List String :=
  let idx := Check.Index.build g
  (cellRows g).flatMap fun (e, p, c) => match c with
    | .filled (.lit (.langString s l)) =>
      ((idx.cellsAt e p).filterMap fun
        | .filled (.lit (.langString t m)) =>
          if t == s && l < m && l.toLower == m.toLower then some m else none
        | _ => none).map fun m =>
        s!"{iri e}: {S.propertyIri p} has {(litTerm (.langString s l)).nquads} and " ++
          s!"{(litTerm (.langString s m)).nquads}, which differ only in the case of the " ++
          "language tag; RDF counts them as one value"
    | _ => []

def dataProblems (g : Graph S) (iri : NodeId → IRI) : List String :=
  let ns := nodes g
  let owner := iriOwners iri ns
  (Util.dedup ((ns.filter fun n => owner[iri n]? != some n).map iri)).map
      (s!"two entities have the IRI {·}") ++
    (if ns.any (iri · == hrdfAbsent) then [s!"an entity has the IRI {hrdfAbsent}"] else []) ++
    (Util.dedup ((ns.map iri).filter fun i => blankPrefix.toList.isPrefixOf i.val.toList)).map
      (s!"an entity has the IRI {·}, which the view reserves for blank nodes") ++
    ((cellRows g).filterMap fun (e, _, c) => match c with
      | .filled (.lit l) =>
        if printsAsOther l then
          some (s!"{iri e}: Lean data writes {(litTerm l).nquads}, " ++
            "which a reader would read as another value")
        else if outsideYears l then
          some (s!"{iri e}: {(litTerm l).nquads} is outside the years 0001 to 9999 in UTC; " ++
            "Lean data does not read it as a date-time, but SHACL engines do")
        else none
      | _ => none) ++
    comparisonProblems g iri ++
    measuredProblems g iri ++
    tagCaseProblems g iri

end DataChecks

def fileSafe (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.'

def exportProblems (O : Ontology) : List String :=
  O.contexts.flatMap fun c =>
    (problems (O.schemaOf c)).map (s!"{O.contextName c}: {·}") ++
      (if fileSafe (O.contextName c) then [] else
        [s!"context name {O.contextName c} is not a file name"])

end Leanonia.Shacl
