namespace Leanonia

structure IRI where
  val : String
  deriving DecidableEq, Hashable, Ord, Repr, Inhabited

instance : ToString IRI := ⟨IRI.val⟩

def IRI.localName (i : IRI) : String :=
  let afterHash := (i.val.splitOn "#").getLastD i.val
  (afterHash.splitOn "/").getLastD afterHash

structure NodeId where
  idx : Nat
  deriving DecidableEq, Hashable, Ord, Repr, Inhabited

namespace Util

def zeroPad (width n : Nat) : String :=
  let digits := toString n
  "".pushn '0' (width - digits.length) ++ digits

def thousands (n : Nat) : String :=
  if n < 1000 then toString n else thousands (n / 1000) ++ "," ++ zeroPad 3 (n % 1000)

def plural (n : Nat) (one many : String) : String :=
  if n = 1 then s!"1 {one}" else s!"{thousands n} {many}"

def article (word : String) : String :=
  if "AEIOUaeiou".contains word.front then "an " ++ word else "a " ++ word

def hex4 (n : Nat) : String :=
  String.ofList ([3, 2, 1, 0].map fun i => Nat.digitChar (n / 16 ^ i % 16))

end Util

structure Decimal where
  mantissa : Int
  scale : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace Decimal
instance (n : Nat) : OfNat Decimal n := ⟨⟨n, 0⟩⟩
instance : OfScientific Decimal where
  ofScientific m neg e := if neg then ⟨m, e⟩ else ⟨m * 10 ^ e, 0⟩
instance : Neg Decimal := ⟨fun d => ⟨-d.mantissa, d.scale⟩⟩
def lt (a b : Decimal) : Prop := a.mantissa * 10 ^ b.scale < b.mantissa * 10 ^ a.scale
def le (a b : Decimal) : Prop := a.mantissa * 10 ^ b.scale ≤ b.mantissa * 10 ^ a.scale
instance : LT Decimal := ⟨lt⟩
instance : LE Decimal := ⟨le⟩
instance (a b : Decimal) : Decidable (a < b) := Int.decLt _ _
instance (a b : Decimal) : Decidable (a ≤ b) := Int.decLe _ _
def eqv (a b : Decimal) : Bool := a.mantissa * 10 ^ b.scale == b.mantissa * 10 ^ a.scale

instance : ToString Decimal where
  toString d :=
    let sign := if d.mantissa < 0 then "-" else ""
    let n := d.mantissa.natAbs
    if d.scale == 0 then s!"{sign}{n}"
    else s!"{sign}{n / 10 ^ d.scale}.{Util.zeroPad d.scale (n % 10 ^ d.scale)}"
end Decimal

structure Date where
  year : Int
  month : Nat
  day : Nat
  deriving DecidableEq, Hashable, Ord, Repr, Inhabited

namespace Date
instance : LT Date := ltOfOrd
instance : LE Date := leOfOrd

def valid (d : Date) : Bool :=
  let leap := (d.year % 4 == 0 && d.year % 100 != 0) || d.year % 400 == 0
  let monthLength := match d.month with
    | 2 => if leap then 29 else 28
    | 4 | 6 | 9 | 11 => 30
    | _ => 31
  1 ≤ d.month && d.month ≤ 12 && 1 ≤ d.day && d.day ≤ monthLength

instance : ToString Date where
  toString d :=
    let sign := if d.year < 0 then "-" else ""
    s!"{sign}{Util.zeroPad 4 d.year.natAbs}-{Util.zeroPad 2 d.month}-{Util.zeroPad 2 d.day}"
end Date

structure DateTime where
  instant : Decimal
  zoned : Bool
  deriving DecidableEq, Hashable, Repr

namespace DateTime

def secondsInYears : Int := 315537897600

def trimTo : Nat → Int → Decimal
  | 0, m => ⟨m, 0⟩
  | s + 1, m => if m % 10 == 0 then trimTo s (m / 10) else ⟨m, s + 1⟩

def trim (d : Decimal) : Decimal := trimTo d.scale d.mantissa

def daysBefore (year month day : Nat) : Nat :=
  let y := if month ≤ 2 then year - 1 else year
  let mp := if month ≤ 2 then month + 9 else month - 3
  let yoe := y % 400
  y / 400 * 146097 + (yoe * 365 + yoe / 4 - yoe / 100 + ((153 * mp + 2) / 5 + day - 1)) - 306

def civil (days : Nat) : Nat × Nat × Nat :=
  let z := days + 306
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let month := if mp < 10 then mp + 3 else mp - 9
  (yoe + z / 146097 * 400 + (if month ≤ 2 then 1 else 0), month, doy - (153 * mp + 2) / 5 + 1)

def ofCivil (date : Date) (hour minute : Nat) (second : Decimal) (offset : Option Int) :
    DateTime :=
  let whole : Int := (daysBefore date.year.toNat date.month date.day : Nat) * 86400 +
    hour * 3600 + minute * 60 - (offset.getD 0) * 60
  let s := trim second
  { instant := trim ⟨whole * 10 ^ s.scale + s.mantissa, s.scale⟩, zoned := offset.isSome }

def fieldsValid (year month day hour minute : Nat) (second : Decimal) : Bool :=
  1 ≤ year && year ≤ 9999 && Date.valid ⟨year, month, day⟩ && hour < 24 && minute < 60 &&
    0 ≤ second && second < 60

def utc (year month day hour minute : Nat) (second : Decimal := 0)
    (_valid : fieldsValid year month day hour minute second = true := by decide) : DateTime :=
  ofCivil ⟨year, month, day⟩ hour minute second (some 0)

def unzoned (year month day hour minute : Nat) (second : Decimal := 0)
    (_valid : fieldsValid year month day hour minute second = true := by decide) : DateTime :=
  ofCivil ⟨year, month, day⟩ hour minute second none

def valid (t : DateTime) : Bool :=
  trim t.instant == t.instant && 0 ≤ t.instant.mantissa &&
    t.instant.mantissa < secondsInYears * 10 ^ t.instant.scale

-- ANCHOR: datetime-cmp
def cmp? (a b : DateTime) : Option Ordering :=
  if a.zoned == b.zoned then
    some (compare (a.instant.mantissa * 10 ^ b.instant.scale)
      (b.instant.mantissa * 10 ^ a.instant.scale))
  else none
-- ANCHOR_END: datetime-cmp

def lexical (t : DateTime) : String :=
  let unit := 10 ^ t.instant.scale
  let whole := t.instant.mantissa.toNat / unit
  let (y, m, d) := civil (whole / 86400)
  let rest := whole % 86400
  let fraction := t.instant.mantissa.toNat % unit
  let two := Util.zeroPad 2
  s!"{Util.zeroPad 4 y}-{two m}-{two d}T{two (rest / 3600)}:{two (rest % 3600 / 60)}:{two (rest % 60)}" ++
    (if t.instant.scale == 0 then "" else "." ++ Util.zeroPad t.instant.scale fraction) ++
    (if t.zoned then "Z" else "")

end DateTime

structure Quantity where
  value : Decimal
  unit : IRI
  deriving DecidableEq, Hashable, Repr

structure Text where
  value : String
  lang : Option String := none
  deriving DecidableEq, Hashable, Repr, Inhabited

instance : Coe String Text := ⟨fun s => { value := s }⟩

-- ANCHOR: datatype
inductive Datatype where
  | string | langString | boolean | integer | decimal | date | dateTime | dateTimeStamp
  deriving DecidableEq, Repr

@[reducible] def Datatype.El : Datatype → Type
  | .string => String
  | .langString => String × String
  | .boolean => Bool
  | .integer => Int
  | .decimal => Decimal
  | .date => Date
  | .dateTime | .dateTimeStamp => DateTime

structure Typed (datatypes : List Datatype) where
  datatype : Datatype
  value : datatype.El
  listed : datatype ∈ datatypes := by decide
-- ANCHOR_END: datatype

inductive Literal where
  | string (s : String)
  | langString (s lang : String)
  | boolean (b : Bool)
  | integer (i : Int)
  | decimal (d : Decimal)
  | date (d : Date)
  | dateTime (t : DateTime)
  | quantity (q : Quantity)
  | rawQuantity (value : Literal) (unit : Option IRI)
  | raw (lexical : String) (datatype : IRI)
  deriving DecidableEq, Hashable, Repr

inductive Value (Ref : Type) where
  | node (r : Ref)
  | lit (l : Literal)
  deriving DecidableEq, Hashable, Repr

def Value.map {A B : Type} (f : A → B) : Value A → Value B
  | .node r => .node (f r)
  | .lit l => .lit l

def Value.refs {Ref : Type} : Value Ref → List Ref
  | .node r => [r]
  | .lit _ => []

def Datatype.encode : (d : Datatype) → d.El → Literal
  | .string, s => .string s
  | .langString, (s, l) => .langString s l
  | .boolean, b => .boolean b
  | .integer, i => .integer i
  | .decimal, x => .decimal x
  | .date, x => .date x
  | .dateTime, t | .dateTimeStamp, t => .dateTime t

def Datatype.decode : (d : Datatype) → Literal → Option d.El
  | .string, .string s => some s
  | .langString, .langString s l => some (s, l)
  | .boolean, .boolean b => some b
  | .integer, .integer i => some i
  | .decimal, .decimal x => some x
  | .date, .date x => some x
  | .dateTime, .dateTime t => some t
  | .dateTimeStamp, .dateTime t => if t.zoned then some t else none
  | _, _ => none

def Typed.decode (allowed : List Datatype) (l : Literal) : Option (Typed allowed) :=
  allowed.attach.findSome? fun ⟨d, h⟩ => (d.decode l).map fun x => ⟨d, x, h⟩

-- ANCHOR: range
inductive Range (C : Type) where
  | string
  | text
  | langString
  | boolean
  | integer
  | decimal
  | date
  | dateTime
  | dateTimeStamp
  | datatypes (allowed : List Datatype)
  | quantity (units : List IRI)
  | entity (c : C)
  | anyEntity
  deriving Repr

@[reducible] def Range.El {C : Type} (r : Range C) (Ref : Type) : Type :=
  match r with
  | .string => String
  | .text => Text
  | .langString => String × String
  | .boolean => Bool
  | .integer => Int
  | .decimal => Decimal
  | .date => Date
  | .dateTime | .dateTimeStamp => DateTime
  | .datatypes allowed => Typed allowed
  | .quantity _ => Quantity
  | .entity _ => Ref
  | .anyEntity => Ref
-- ANCHOR_END: range

def Range.encode {C Ref : Type} : (r : Range C) → r.El Ref → Value Ref
  | .string, s => .lit (.string s)
  | .text, t => match t.lang with
    | none => .lit (.string t.value)
    | some l => .lit (.langString t.value l)
  | .langString, (s, l) => .lit (.langString s l)
  | .boolean, b => .lit (.boolean b)
  | .integer, i => .lit (.integer i)
  | .decimal, d => .lit (.decimal d)
  | .date, d => .lit (.date d)
  | .dateTime, t | .dateTimeStamp, t => .lit (.dateTime t)
  | .datatypes _, x => .lit (x.datatype.encode x.value)
  | .quantity _, q => .lit (.quantity q)
  | .entity _, x => .node x
  | .anyEntity, x => .node x

def Range.decode {C Ref : Type} : (r : Range C) → Value Ref → Option (r.El Ref)
  | .string, .lit (.string s) => some s
  | .text, .lit (.string s) => some { value := s }
  | .text, .lit (.langString s l) => some { value := s, lang := some l }
  | .langString, .lit (.langString s l) => some (s, l)
  | .boolean, .lit (.boolean b) => some b
  | .integer, .lit (.integer i) => some i
  | .decimal, .lit (.decimal d) => some d
  | .date, .lit (.date d) => some d
  | .dateTime, .lit (.dateTime t) => some t
  | .dateTimeStamp, .lit (.dateTime t) => if t.zoned then some t else none
  | .datatypes allowed, .lit l => Typed.decode allowed l
  | .quantity _, .lit (.quantity q) => some q
  | .entity _, .node x => some x
  | .anyEntity, .node x => some x
  | _, _ => none

def Range.fits {C : Type} (hasType : NodeId → C → Bool) (r : Range C) (x : Value NodeId) : Bool :=
  (r.decode x).isSome && match r, x with
    | .entity c, .node n => hasType n c
    | _, .lit (.date d) => d.valid
    | _, .lit (.dateTime t) => t.valid
    | _, _ => true

def Range.mapRef {C A B : Type} (f : A → B) : (r : Range C) → r.El A → r.El B
  | .string, s => s
  | .text, t => t
  | .langString, s => s
  | .boolean, b => b
  | .integer, i => i
  | .decimal, d => d
  | .date, d => d
  | .dateTime, t | .dateTimeStamp, t => t
  | .datatypes _, x => x
  | .quantity _, q => q
  | .entity _, x => f x
  | .anyEntity, x => f x

def Range.refs {C Ref : Type} : (r : Range C) → r.El Ref → List Ref
  | .entity _, x => [x]
  | .anyEntity, x => [x]
  | _, _ => []

@[reducible] def Range.map {C D : Type} (f : C → D) : Range C → Range D
  | .string => .string
  | .text => .text
  | .langString => .langString
  | .boolean => .boolean
  | .integer => .integer
  | .decimal => .decimal
  | .date => .date
  | .dateTime => .dateTime
  | .dateTimeStamp => .dateTimeStamp
  | .datatypes allowed => .datatypes allowed
  | .quantity units => .quantity units
  | .entity c => .entity (f c)
  | .anyEntity => .anyEntity

-- ANCHOR: slot
inductive Slot (Ref α : Type) where
  | filled (a : α)
  | unknown (u : Option Ref)
  | absent
  | void (v : Ref)
  deriving DecidableEq, Hashable, Repr
-- ANCHOR_END: slot

def Slot.map {A B α β : Type} (f : A → B) (g : α → β) : Slot A α → Slot B β
  | .filled a => .filled (g a)
  | .unknown u => .unknown (u.map f)
  | .absent => .absent
  | .void v => .void (f v)

def Slot.refs {Ref α : Type} (inner : α → List Ref) : Slot Ref α → List Ref
  | .filled a => inner a
  | .unknown (some u) => [u]
  | .void v => [v]
  | _ => []

end Leanonia
