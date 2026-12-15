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

structure Quantity where
  value : Decimal
  unit : IRI
  deriving DecidableEq, Hashable, Repr

structure Text where
  value : String
  lang : Option String := none
  deriving DecidableEq, Hashable, Repr, Inhabited

instance : Coe String Text := ⟨fun s => { value := s }⟩

inductive Literal where
  | string (s : String)
  | langString (s lang : String)
  | boolean (b : Bool)
  | integer (i : Int)
  | decimal (d : Decimal)
  | date (d : Date)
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

-- ANCHOR: range
inductive Range (C : Type) where
  | string
  | text
  | boolean
  | integer
  | decimal
  | date
  | quantity (units : List IRI)
  | entity (c : C)
  | anyEntity
  deriving Repr

@[reducible] def Range.El {C : Type} (r : Range C) (Ref : Type) : Type :=
  match r with
  | .string => String
  | .text => Text
  | .boolean => Bool
  | .integer => Int
  | .decimal => Decimal
  | .date => Date
  | .quantity _ => Quantity
  | .entity _ => Ref
  | .anyEntity => Ref
-- ANCHOR_END: range

def Range.encode {C Ref : Type} : (r : Range C) → r.El Ref → Value Ref
  | .string, s => .lit (.string s)
  | .text, t => match t.lang with
    | none => .lit (.string t.value)
    | some l => .lit (.langString t.value l)
  | .boolean, b => .lit (.boolean b)
  | .integer, i => .lit (.integer i)
  | .decimal, d => .lit (.decimal d)
  | .date, d => .lit (.date d)
  | .quantity _, q => .lit (.quantity q)
  | .entity _, x => .node x
  | .anyEntity, x => .node x

def Range.decode {C Ref : Type} : (r : Range C) → Value Ref → Option (r.El Ref)
  | .string, .lit (.string s) => some s
  | .text, .lit (.string s) => some { value := s }
  | .text, .lit (.langString s l) => some { value := s, lang := some l }
  | .boolean, .lit (.boolean b) => some b
  | .integer, .lit (.integer i) => some i
  | .decimal, .lit (.decimal d) => some d
  | .date, .lit (.date d) => some d
  | .quantity _, .lit (.quantity q) => some q
  | .entity _, .node x => some x
  | .anyEntity, .node x => some x
  | _, _ => none

def Range.fits {C : Type} (hasType : NodeId → C → Bool) (r : Range C) (x : Value NodeId) : Bool :=
  (r.decode x).isSome && match r, x with
    | .entity c, .node n => hasType n c
    | .date, .lit (.date d) => d.valid
    | _, _ => true

def Range.mapRef {C A B : Type} (f : A → B) : (r : Range C) → r.El A → r.El B
  | .string, s => s
  | .text, t => t
  | .boolean, b => b
  | .integer, i => i
  | .decimal, d => d
  | .date, d => d
  | .quantity _, q => q
  | .entity _, x => f x
  | .anyEntity, x => f x

def Range.refs {C Ref : Type} : (r : Range C) → r.El Ref → List Ref
  | .entity _, x => [x]
  | .anyEntity, x => [x]
  | _, _ => []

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
