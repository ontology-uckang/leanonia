# Write a schema

A schema is the vocabulary of one context: its classes, its properties, the range of each property, the rules that data must satisfy, and the definitions that classify entities. An ontology groups one default context and any number of aspects, and each context has its own schema. This page starts with the steps to write a schema, explains how to read one, and then describes every field and every rule form. Its last sections show how to compose a schema from a core schema and modules.

`Schema` is defined in `Leanonia/Schema.lean`, the rule types in `Leanonia/Rule.lean`, the value types in `Leanonia/Value.lean`, `Extension` and `Schema.extend` in `Leanonia/Extend.lean`, and `Ontology` in `Leanonia/Ontology.lean`. Import `Leanonia` to use all of them.

## Write a schema in five steps

These steps write a schema for equipment anomalies in one file, `Factory.lean`, of a Lake project that depends on leanonia. The [First use](../../README.md#first-use) section of the README creates such a project.

### 1. Declare the enumerations

Declare one enumeration for the classes and one for the properties. Derive `DecidableEq` for both, because the schema compares classes and properties.

```lean
import Leanonia

namespace Factory
open Leanonia

def fac (s : String) : IRI := ⟨"http://example.org/factory#" ++ s⟩
def degC : IRI := ⟨"http://qudt.org/vocab/unit/DEG_C"⟩

inductive Class where
  | equipment | anomaly
  deriving DecidableEq, Repr

inductive Property where
  | label | onEquipment | temperature
  deriving DecidableEq, Repr
```

`fac` and `degC` are helpers that build IRIs. `Repr` is optional. It lets `#eval` print classes and properties.

### 2. Fill the fields of `Schema`

Write the schema with `abbrev`, as the examples do. Write each function field as one `match` case per constructor.

```lean
abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/factory/shapes#"
  Class := Class
  Property := Property
  classes := [.equipment, .anomaly]
  properties := [.label, .onEquipment, .temperature]
  classIri
    | .equipment => fac "Equipment"
    | .anomaly => fac "Anomaly"
  propertyIri
    | .label => fac "label"
    | .onEquipment => fac "onEquipment"
    | .temperature => fac "temperature"
  range
    | .label => .string
    | .onEquipment => .entity .equipment
    | .temperature => .quantity [degC]
  slots
    | .equipment => [.label]
    | .anomaly => [.onEquipment, .temperature]
```

`classes` and `properties` list every constructor, and the build proves that each list is complete. `slots` names the properties that every entity of a class must state, with a value, a marker, or a void. [`Schema` fields](#schema-fields) lists every field and its default.

### 3. Add rules

Add a `rules` field to `schema`. This rule limits the temperature of an anomaly to 150 °C:

```lean
abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/factory/shapes#"
  Class := Class
  Property := Property
  classes := [.equipment, .anomaly]
  properties := [.label, .onEquipment, .temperature]
  classIri
    | .equipment => fac "Equipment"
    | .anomaly => fac "Anomaly"
  propertyIri
    | .label => fac "label"
    | .onEquipment => fac "onEquipment"
    | .temperature => fac "temperature"
  range
    | .label => .string
    | .onEquipment => .entity .equipment
    | .temperature => .quantity [degC]
  slots
    | .equipment => [.label]
    | .anomaly => [.onEquipment, .temperature]
  rules := [
    { name := "temperature-max", target := .classes [.anomaly], path := .prop .temperature,
      test := .each (.atMost (.quantity ⟨150.0, degC⟩)) } ]
```

Write only the rules that the other fields do not imply. leanonia derives the rules for slots, ranges, units, and markers from `slots` and `range` (see [Derived rules](#derived-rules)).

### 4. Group the contexts in an `Ontology`

A schema without aspects becomes an ontology with `Ontology.single`. The last argument lists the prefixes that reports use to shorten IRIs.

```lean
abbrev ontology : Ontology := .single "factory" schema
  [("fac", "http://example.org/factory#"), ("ex", "http://example.org/factory/data#")]

#guard ontology.problems == []

end Factory
```

The `#guard` line makes the build fail on the problems that the executable would otherwise report when it starts (see [Problems found when the executable starts](#problems-found-when-the-executable-starts)). To add aspects, fill the `Ontology` fields that [Ontologies](#ontologies) lists. `examples/plant/Plant.lean` has a default context and three aspects.

### 5. Run `lake build`

Run `lake build`. The build stops on a schema that is incomplete or misspelled. Lean prints the file, the line, and the column, and then one of these messages. The messages are from Lean 4.36.0. The rows about aspects, bindings, and `Plant` names come from changes to `examples/plant/Plant.lean`, and the others from the file above.

| Mistake | Message |
|---|---|
| `classes := [.equipment]`, which leaves out `.anomaly` | ``could not synthesize default value for field 'classes_complete' of 'Leanonia.Schema' using tactics``, and then ``Tactic `decide` proved that the proposition Class.anomaly ∈ [Class.equipment] is false`` |
| The `.anomaly` case removed from `classIri` | `Missing cases:` and then `Class.anomaly` |
| `.temprature` in place of `.temperature` | ``Unknown constant `Factory.Property.temprature` `` |
| `.entity .label`, a property where a class belongs | ``Unknown constant `Factory.Class.label` `` |
| `.prop .severity` in a rule of the plant default context, where `severity` is a property of the safety aspect | ``Unknown constant `Plant.Base.Property.severity` `` |
| `deriving Repr` without `DecidableEq` | `failed to synthesize instance of type class DecidableEq Class` |
| No `range` field | ``Fields missing: `range` `` |
| An aspect constructor missing from `aspects` | ``could not synthesize default value for field 'aspects_complete' of 'Leanonia.Ontology' using tactics`` |
| `leftClass := .defectCause` in a plant binding with `left := .maintenance` | ``Unknown constant `Plant.Maintenance.Class.defectCause` `` |
| `ontology.problems` is not empty | ``Expression ontology.problems == [] did not evaluate to `true` `` |

Lean prints the messages on several lines. The table joins each message into one line.

## Read a schema

A schema names each class in three places, and each property in three places too. In the Factory schema of the steps above, the class `anomaly` appears in these places:

- The enumeration `Class` declares the constructor `anomaly`.
- The list `classes := [.equipment, .anomaly]` holds `.anomaly` as a value.
- The function `classIri` maps `.anomaly` to the IRI `http://example.org/factory#Anomaly`.

The property `temperature` appears in `Property`, `properties`, and `propertyIri` in the same way. Each place has its own job, and a different check catches a mistake in each place.

### The enumeration declares the Lean names

Lean code refers to a class or a property by its constructor, such as `.anomaly` in `parents`, `slots`, `range`, rules, definitions, bindings, and records. The build checks each of these names against the enumeration. A name that is not a constructor fails with `Unknown constant`, and so does a constructor of another context. The table in [step 5](#5-run-lake-build) shows the messages.

The constructor names do not appear in RDF data or in reports. In the caffeine example, the Lean name `analyteAssay` stands for the IRI `http://purl.obolibrary.org/obo/OBI_0000443`, and reports use the local name `OBI_0000443`.

### The list holds the classes as data

An enumeration is a type, and a running program cannot list the constructors of a type. `Schema` therefore holds them as values in `classes` and `properties`. leanonia reads these lists whenever it needs every class or every property:

- The importer maps each IRI of the data to a class through `classes` and `classIri`, and to a property through `properties` and `propertyIri` (`Leanonia/Import.lean`).
- `Ontology.vocabulary`, which the `vocab` command prints, has one entry for each item of the lists.
- `Schema.derivedRules` creates the derived rules of each item of `properties`.
- `Schema.problems` compares the IRIs and the names of all items.
- The checker, the classifier, and the SHACL export go through `classes` (`Leanonia/Check.lean`, `Leanonia/Classify.lean`, and `Leanonia/Shacl.lean`).

The build proves that each list holds every constructor. The fields `classes_complete` and `properties_complete` have default proofs by `cases` and `decide`, so a constructor missing from a list fails the build. The proofs allow an item that appears twice. With `classes := [.equipment, .anomaly, .anomaly]`, the build succeeds, and `Ontology.problems` holds `default: duplicate class IRI http://example.org/factory#Anomaly` and `default: duplicate class name Anomaly`.

### The IRI functions connect the names to RDF

`classIri` and `propertyIri` give each constructor its IRI. Imported data and SHACL shapes use the IRI. Reports use `className` and `propertyName`, which are the local names of the IRIs unless the schema sets them. Binding names and derived rule names use the same names, as in `binding(Failure ~ DefectCause)` in the plant example and `range(IAO_0000004)` in the caffeine example.

Lean requires one `match` case for each constructor, so a constructor without an IRI fails the build with `Missing cases:`. The build does not check the IRI itself, because an IRI is a string. `Ontology.problems` reports these mistakes in the IRIs of a context:

| Mistake | Messages in `Ontology.problems` |
|---|---|
| Two classes have the same IRI | `default: duplicate class IRI <IRI>` and `default: duplicate class name <name>` |
| Two class IRIs have the same local name, such as `http://example.org/factory#Equipment` and `http://example.org/other#Equipment` | `default: duplicate class name Equipment` |
| A local name has a character that names may not have | `default: name is empty or not IRI-safe: <name>` |

`default` is the name of the context. For properties, the messages are `duplicate property IRI` and `duplicate property name`.

No check finds an IRI that is misspelled but unique. Suppose that `propertyIri` maps `.label` to `fac "lable"`. The build succeeds, and `Ontology.problems` is empty. `check` then reads `fac:label` in a data file as unknown vocabulary. It also reports `slot(lable)` for each equipment, because the data never states the property that the schema now names `lable`.

An ontology names each aspect in the same three kinds of place: the enumeration `Aspect`, the list `aspects` with the proof `aspects_complete`, and the functions `schema` and `graphIri`. `Ontology.problems` reports `duplicate graph IRI` and `duplicate context name`.

### Cross-check the three places

1. Run `vocab`. It prints one line for each item of `classes` and then of `properties`, context by context, with the IRI that `classIri` or `propertyIri` gives the item:

   ```text
   $ lake exe plant vocab
   default	class	http://example.org/plant#Equipment
   default	class	http://example.org/plant#Anomaly
   default	class	http://example.org/plant#AnomalousEquipment
   default	class	http://example.org/plant#WatchedEquipment
   default	class	http://example.org/plant#EscalatedAnomaly
   default	property	http://example.org/plant#label
   default	property	http://example.org/plant#onEquipment
   default	property	http://example.org/plant#temperature
   default	property	http://example.org/plant#vibration
   default	property	http://example.org/plant#partOf
   maintenance	class	http://example.org/plant/maintenance#Failure
   maintenance	property	http://example.org/plant/maintenance#failureMode
   quality	class	http://example.org/plant/quality#DefectCause
   quality	property	http://example.org/plant/quality#defectType
   quality	property	http://example.org/plant/quality#affectedUnits
   safety	class	http://example.org/plant/safety#Hazard
   safety	property	http://example.org/plant/safety#severity
   ```

2. Compare each line with the list and the `match` in the source. In the default context of `examples/plant/Plant.lean`, `classes` starts with `.equipment`, and `classIri` maps `.equipment` to `plant "Equipment"`. The first line therefore ends with `http://example.org/plant#Equipment`. A misspelled IRI shows in this comparison.

3. Add `#guard` lines to the file of the ontology, so that the build fails when the number of names or the problems change. `Ontology.vocabulary` has one entry for each line of `vocab`:

   ```lean
   open Leanonia in
   #guard Plant.ontology.vocabulary.length == 17

   open Leanonia in
   #guard Plant.ontology.problems == []
   ```

4. Check a data file and read the `unknown vocabulary` section of the report. Each IRI in it occurs in the data, and no `classIri` or `propertyIri` of the ontology gives it. A misspelled IRI in the schema or in the data appears there, and so does a term that the schema does not declare. `lake exe plant check examples/plant/line3.trig` prints `unknown vocabulary: 0`, and `lake exe caffeine check examples/caffeine/caffeine.ttl` lists nine predicates that the caffeine schema does not declare. Add `--strict-vocabulary` to count each of them as a violation.

The example documents [examples/plant/README.md](../../examples/plant/README.md), [examples/library/README.md](../../examples/library/README.md), and [examples/caffeine/README.md](../../examples/caffeine/README.md) list every class, property, rule, and binding of the examples with its Lean name, its IRI, and its meaning.

## `Schema` fields

`Schema` is a structure in `Leanonia/Schema.lean`. A field without a default is required.

| Field | Type | Default | Holds | Build error |
|---|---|---|---|---|
| `name` | `String` | none | The context name. Reports print it, and `shacl` uses it in file names. | none |
| `shapeNamespace` | `String` | none | The namespace of the shape IRIs that `shacl` writes. See [shacl.md](shacl.md). | none |
| `Class` | `Type` | none | The class enumeration. | none |
| `Property` | `Type` | none | The property enumeration. | none |
| `classEq`, `propertyEq` | `DecidableEq Class`, `DecidableEq Property` | instance search | Equality of classes and of properties. `deriving DecidableEq` provides both. | `failed to synthesize instance of type class DecidableEq Class` |
| `classes` | `List Class` | none | Every class. The order sets the order of `vocab` lines and of `classify` rows. | A missing constructor fails `classes_complete`. |
| `properties` | `List Property` | none | Every property. The order sets the order of derived rules and of `vocab` lines. | A missing constructor fails `properties_complete`. |
| `classes_complete` | `∀ c : Class, c ∈ classes` | a proof by `cases` and `decide` | The proof that `classes` is complete. Leave it out. | The message names the missing constructor. |
| `properties_complete` | `∀ p : Property, p ∈ properties` | a proof by `cases` and `decide` | The proof that `properties` is complete. Leave it out. | The message names the missing constructor. |
| `classIri` | `Class → IRI` | none | The IRI of each class in RDF data and in SHACL shapes. | `Missing cases:` for a constructor without a case |
| `propertyIri` | `Property → IRI` | none | The IRI of each property. | `Missing cases:` for a constructor without a case |
| `className` | `Class → String` | the local name of `classIri c` | The short class name in reports, binding names, and definition labels. | none |
| `propertyName` | `Property → String` | the local name of `propertyIri p` | The short property name in reports and in derived rule names such as `slot(label)`. | none |
| `parents` | `Class → List Class` | `fun _ => []` | The direct superclasses of each class. | `Unknown constant` for a name that is not a class |
| `range` | `Property → Range Class` | none | The range of each property. See [Value ranges](#value-ranges). | `Fields missing`, or `Missing cases:` |
| `slots` | `Class → List Property` | `fun _ => []` | The properties that each entity of the class must state. | `Unknown constant` for a name that is not a property |
| `rules` | `List (Rule Class Property)` | `[]` | Rules of your own. See [Rules](#rules). | `Unknown constant` for a misspelled name |
| `defs` | `List (Definition Class Property)` | `[]` | Definitions for classification. See [Definitions](#definitions). | `Unknown constant` for a misspelled name |

The local name of an IRI (`IRI.localName`, in `Leanonia/Value.lean`) is the part after its last `#` or `/`.

A class is a subclass of itself and of every ancestor that `parents` reaches. `Schema.supers c` lists `c` and its ancestors, and `Schema.isSubclass c d` tests whether `d` is among them. An entity recorded with a class counts as an entity of every ancestor class for rule targets, for `isA` and `is` tests, for entity ranges, and for bindings.

`Schema.allRules` is the list of derived rules followed by `rules`. `Schema.problems` lists the problems that the build does not catch.

## Value ranges

`Range` is defined in `Leanonia/Value.lean`. `Range.El r Ref` is the Lean type of a value in range `r`. In `Records`, `Ref` is `IRI`, so a value of range `entity c` is an `IRI`.

| Constructor | `Range.El` | Stored literal | `range(p)` passes when the value is |
|---|---|---|---|
| `string` | `String` | `Literal.string` | a string without a language tag |
| `text` | `Text` | `Literal.string` or `Literal.langString` | a string, with or without a language tag |
| `boolean` | `Bool` | `Literal.boolean` | a boolean |
| `integer` | `Int` | `Literal.integer` | an integer. A decimal fails. |
| `decimal` | `Decimal` | `Literal.decimal` | a decimal. An integer fails. |
| `date` | `Date` | `Literal.date` | a date for which `Date.valid` holds |
| `langString` | `String × String` | `Literal.langString` | a string with a language tag. A string without a tag fails. |
| `dateTime` | `DateTime` | `Literal.dateTime` | a date-time for which `DateTime.valid` holds, with or without a time zone |
| `dateTimeStamp` | `DateTime` | `Literal.dateTime` | a valid date-time with a time zone |
| `datatypes allowed` | `Typed allowed` | the literal of the value's datatype | a literal that one of the datatypes in `allowed` reads, tried in list order |
| `quantity units` | `Quantity` | `Literal.quantity` | a quantity. `unit(p)` checks its unit. |
| `entity c` | `Ref` | a node | a node whose recorded class in the current state is `c` or a subclass of `c` |
| `anyEntity` | `Ref` | a node | a node |

`Datatype` lists the datatypes that a `datatypes` range can name: `string`, `langString`, `boolean`, `integer`, `decimal`, `date`, `dateTime`, and `dateTimeStamp`. A quantity or an entity cannot be in the list. `Datatype.El d` is the Lean type of a value of datatype `d`, the same as `Range.El` of the range with that name.

Lean data can only hold values of the declared range. A value outside the range comes from imported data or from a `Stmt.raw` statement (see [data.md](data.md#records)), and it fails `range(p)`.

These value types are structures in `Leanonia/Value.lean`:

| Type | Fields | Forms in Lean |
|---|---|---|
| `Decimal` | `mantissa : Int`, `scale : Nat` | `85.0` is `⟨850, 1⟩`, `12` is `⟨12, 0⟩`, and `-0.5` is `⟨-5, 1⟩`. A decimal keeps the digits that you write. |
| `Date` | `year : Int`, `month : Nat`, `day : Nat` | `⟨2026, 3, 1⟩`. The build accepts any numbers. `Date.valid` checks the month and the day. |
| `Quantity` | `value : Decimal`, `unit : IRI` | `⟨85.0, degC⟩` |
| `Text` | `value : String`, `lang : Option String := none` | `"Press 1"`, which converts to `Text` without a language, or `{ value := "Presse", lang := some "de" }` |
| `DateTime` | `instant : Decimal`, `zoned : Bool` | `DateTime.utc 2026 3 1 8 0` for 2026-03-01T08:00:00Z, and `DateTime.unzoned 2026 3 1 8 0 30.25` for 2026-03-01T08:00:30.25 without a time zone. `instant` counts the seconds from 0001-01-01T00:00:00, in UTC when `zoned` is true. |
| `Typed allowed` | `datatype : Datatype`, `value : datatype.El`, `listed : datatype ∈ allowed` | `{ datatype := .integer, value := (5 : Int) }`. The build proves `listed` by `decide`. |

Comparison tests such as `atLeast` compare decimals by value, so `85.0` and `85.00` are the same size. Equality and `oneOf` compare the written form, so `85.0` and `85.00` are different values:

```lean
open Leanonia in
#guard (85.0 : Decimal) == ⟨850, 1⟩ && (-0.5 : Decimal) == ⟨-5, 1⟩

open Leanonia in
#guard (85.0 : Decimal) != (85.00 : Decimal) && Decimal.eqv 85.0 85.00

open Leanonia in
#guard (⟨2026, 2, 30⟩ : Date).valid == false
```

A date-time is valid from 0001-01-01T00:00:00 to the end of 9999-12-31 in UTC. A date-time with a time zone and one without a time zone have no order, because the time zone of the second one is not known, and comparisons between them fail. Two date-times with a time zone that name the same instant are equal:

```lean
open Leanonia in
#guard (DateTime.utc 2026 3 1 8 0).lexical == "2026-03-01T08:00:00Z" &&
  (DateTime.unzoned 2026 3 1 8 0 30.25).lexical == "2026-03-01T08:00:30.25"

open Leanonia in
#guard (DateTime.utc 2026 3 1 8 0).cmp? (DateTime.unzoned 2026 3 1 9 0) == none
```

## Rules

`Rule`, `Target`, `Path`, `Test`, `ValueTest`, and `Condition` are defined in `Leanonia/Rule.lean`. Their meaning is defined in `Leanonia/Semantics.lean`, and [checker.md](checker.md#the-meaning) states it.

A rule applies to each target entity for which `when` holds. It follows `path` from the entity and applies `test` to the cells that the path reaches. A cell is one state of a slot: a filled value, an `unknown` marker, an `absent` marker, or a void. [data.md](data.md#records) describes the four states.

| `Rule` field | Type | Default | Holds |
|---|---|---|---|
| `name` | `String` | none | The rule name in reports and in shape IRIs. It must be unique in `allRules` and IRI-safe. |
| `target` | `Target C P` | none | The entities that the rule checks |
| `path` | `Path P` | none | The path from a target entity to the cells that the test reads |
| `test` | `Test C P` | none | The test on those cells |
| `when` | `Condition C P` | `.always` | The condition under which the rule applies to an entity |
| `message` | `String` | `""` | A text that reports print before the evidence, as `<message> (<evidence>)` |

| `Target` constructor | Targets |
|---|---|
| `classes cs` | Entities whose recorded class in the current state is in `cs` or a subclass of one |
| `subjectsOf p` | Entities with at least one cell of `p` in the current state, a value or a marker |
| `objectsOf p` | Entities that some entity has as a filled value of `p` in the current state. A literal, a quantity, or a marker is not a target. |

| `Path` constructor | Reaches | Printed as |
|---|---|---|
| `prop p` | From an entity, every cell of `p`, including markers and voids | `p` |
| `inv p` | From a value, every entity that has that value as a filled value of `p` | `^p` |
| `seq first rest` | The cells that `rest` reaches from each filled value that `first` reaches | `first/rest` |
| `alternative left right` | The cells that `left` reaches and the cells that `right` reaches | `(left\|right)` |
| `plus step` | The cells that one or more repetitions of `step` reach, through filled values | `(step)+` |
| `zeroOrMore step` | The start value as a filled cell, and the cells that `plus step` reaches | `(step)*` |

A path continues only through filled values. A marker or a void ends the path, so it is reached only by the last step. The exception is `seq first rest` when `rest` can pass zero steps (`Path.nullable`), such as `.zeroOrMore`. Then the path also reaches the markers and voids that `first` reaches. `zeroOrMore` and an `alternative` with a nullable side are nullable. A `seq` is nullable when both parts are, and a `plus` when its step is.

| `Test` constructor | Holds when |
|---|---|
| `minCount n` | At least `n` distinct cells promise a value |
| `maxCount n` | At most `n` distinct cells have a value |
| `each t` | Every filled value passes `t` |
| `minCountOf n t` | At least `n` distinct cells can pass `t` |
| `maxCountOf n t` | At most `n` filled values pass `t` |
| `stated` | At least one cell exists, in any state |
| `consistent` | No filled value appears together with an `unknown` or `absent` marker |
| `equals p` | The filled values that the path reaches are the filled values of `p` of the target entity |
| `disjoint p` | No filled value that the path reaches is a filled value of `p` of the target entity |
| `lessThan p` | Every filled value that the path reaches is below every filled value of `p` of the target entity |
| `lessThanOrEquals p` | Every filled value that the path reaches is below or equal to every filled value of `p` of the target entity |
| `not t` | `t` is not settled (see [Holds and Settled](#holds-and-settled)) |

[How each slot state counts](#how-each-slot-state-counts) gives the exact count for each state.

The four pair comparisons read only filled values on both sides, and they ignore markers. `equals` and `disjoint` compare values in their written form, as `oneOf` does, so `1` and `1.0` are different values. `lessThan` and `lessThanOrEquals` order two integers or decimals, two valid dates, and two valid date-times that both have a time zone or both have none. A quantity, a string, a boolean, or a node has no order, so a pair with one of them fails the test.

| `ValueTest` constructor | Passes when the value |
|---|---|
| `isA c` | is a node whose recorded class is `c` or a subclass of `c`. A literal fails. |
| `fits r` | is in range `r`, as `range(p)` decides |
| `unitIn units` | is a quantity whose unit is in `units`. A value without a unit fails. |
| `atLeast k` | compares greater than or equal to `k` |
| `atMost k` | compares less than or equal to `k` |
| `greaterThan k` | compares greater than `k` |
| `lessThan k` | compares less than `k` |
| `oneOf values` | is equal to one of `values`, in its written form |
| `minLength n` | has a text of at least `n` characters |
| `maxLength n` | has a text of at most `n` characters |
| `pattern allowed min max` | has a text whose every character is in one of the intervals of `allowed`, with at least `min` characters and, when `max` is `some m`, at most `m` |
| `not t` | fails `t` |
| `and a b` | passes `a` and `b` |
| `or a b` | passes `a` or `b` |
| `property path t` | passes the test `t` as a target entity would: `t` reads the cells that `path` reaches from the value. See [Nested shapes](#nested-shapes). |

The text of a literal is its lexical form, as the view writes it, such as `2026-03-01T08:00:00Z` for a date-time. The text of a node is its full IRI. A quantity has no text and fails the three text tests. Length counts Unicode code points. An interval is a pair of characters, such as `('A', 'Z')`, and `('-', '-')` allows one character.

The four comparison tests compare a number with a number, a valid date with a valid date, and a valid date-time with a valid date-time. Integers, decimals, and quantities are numbers. A bound with a unit, such as `.quantity ⟨150.0, degC⟩`, compares only with values in the same unit. A bound without a unit, such as `.decimal 0`, compares with the number of any numeric value, including a quantity. A value that cannot be compared fails the test. leanonia never converts units.

| `Condition` constructor | Holds for an entity when |
|---|---|
| `always` | always |
| `is c` | the entity's recorded class is `c` or a subclass of `c` |
| `some path t` | some filled value that `path` reaches from the entity passes `t`, in the `Settled` reading |
| `not c` | `c` does not hold |
| `and a b` | `a` and `b` hold |
| `or a b` | `a` or `b` holds |

A condition reads filled values only. An `unknown` marker, an `absent` marker, or a void never satisfies `some`. A condition has two readings, as a test has (see [Holds and Settled](#holds-and-settled)), and `not` exchanges them. A rule applies only when its condition holds in the `Settled` reading. The two readings differ only for a nested shape in `t` (see [Nested shapes in a condition](#nested-shapes-in-a-condition)).

Bounds and `oneOf` lists are `Literal` values, and `oneOf` lists are `Value IRI` values (`.lit l` or `.node iri`). `Literal` is defined in `Leanonia/Value.lean`:

| `Literal` constructor | Example |
|---|---|
| `string s` | `.string "low"` |
| `langString s lang` | `.langString "Presse" "de"` |
| `boolean b` | `.boolean true` |
| `integer i` | `.integer 0` |
| `decimal d` | `.decimal 0` |
| `date d` | `.date ⟨2026, 1, 1⟩` |
| `dateTime t` | `.dateTime (DateTime.utc 2026 3 1 8 0)` |
| `quantity q` | `.quantity ⟨150.0, degC⟩` |
| `rawQuantity value unit` | Created by importers for a value node whose number or unit is missing, repeated, or malformed |
| `raw lexical datatype` | Created by importers for a literal of another datatype or a malformed lexical form. A CSV cell that does not match its column's datatype becomes `string` instead, with a [warning](commands.md#warnings) |

These rules come from the library and caffeine examples. `loan-limit` follows `borrower` backwards from a member to its loans. `concentration-provenance` follows `hasOutput` backwards to the process that produced a concentration, and then `hasInput` forwards. `decaf-limit` applies only to mass fractions that are about decaf coffee.

```lean
open Leanonia Library in
def libraryRules : List (Rule Class Property) := [
  { name := "loan-limit", target := .classes [.member], path := .inv .borrower,
    test := .maxCount 2, message := "a member may hold at most 2 loans" },
  { name := "item-one-loan", target := .classes [.item], path := .inv .item,
    test := .maxCountOf 1 (.isA .loan) } ]

open Leanonia Caffeine in
def caffeineRules : List (Rule Class Property) := [
  { name := "concentration-provenance", target := .classes [.concentration],
    path := .seq (.inv .hasOutput) (.prop .hasInput), test := .minCount 1 },
  { name := "decaf-limit", target := .classes [.massFraction], path := .prop .measurementValue,
    test := .each (.lessThan (.quantity ⟨1, mgPerG⟩)),
    when := .some (.prop .isAbout) (.isA .decafCoffee) } ]
```

## How each slot state counts

A count test counts distinct cells. Two equal cells, such as the same value stated twice, count once. A filled value outside the property's range counts as a filled value.

| Test | Filled value | `unknown` | `absent` | Void | No cell at all |
|---|---|---|---|---|---|
| `minCount n` | counts | counts | does not count | counts | fails when `n ≥ 1` |
| `maxCount n` | counts | counts | does not count | does not count | holds |
| `each t` | must pass `t` | skipped | skipped | skipped | holds |
| `stated` | holds | holds | holds | holds | fails |
| `consistent` | fails together with `unknown` or `absent` | fails together with a filled value | fails together with a filled value | ignored | holds |
| `minCountOf n t` | counts if it passes `t` | counts | does not count | counts | fails when `n ≥ 1` |
| `maxCountOf n t` | counts if it passes `t` | does not count | does not count | does not count | holds |
| `equals p` | must be a filled value of `p`, and each filled value of `p` must be reached | ignored | ignored | ignored | holds when `p` has no filled value |
| `disjoint p` | must not be a filled value of `p` | ignored | ignored | ignored | holds |
| `lessThan p`, `lessThanOrEquals p` | must be below, or not above, every filled value of `p` | ignored | ignored | ignored | holds |
| `not t` | See [Holds and Settled](#holds-and-settled) | | | | |

An `unknown` marker counts as a value that exists. A void counts toward `minCount` and `minCountOf` as a value that an event will fill, so an entity that waits for an event satisfies `minCount 1`, and `check` lists the void as pending. `absent` records that there is no value, so it counts toward no limit.

The table gives the reading that `check` reports, `Test.Holds`. The filled values of `p` on the other side of a pair comparison count in the same way: markers and voids there are ignored.

## Holds and Settled

`check` reads each test in two ways. `Test.Holds` is the reading that `check` reports: a rule fails for a target entity when `Test.Holds` fails there. It reads a void as a value that an event can still fill so that the test passes. `Test.Settled` reads each void in the way that makes the test fail, so it holds only when no fill of the voids can break the test. Both are `Test.Reads F sure` in `Leanonia/Semantics.lean`, with `sure` false for `Holds` and true for `Settled`. `Test.reads_mono` proves that `Settled` implies `Holds`.

`not t` exchanges the two readings. `Test.not_holds_iff` and `Test.not_settled_iff` state this:

```lean
open Leanonia in
example {C P : Type} (F : Frame C P) (t : Test C P) (e : Value NodeId) (V : Cell → Prop) :
    (Test.not t).Holds F e V ↔ ¬ t.Settled F e V :=
  Test.not_holds_iff F t e V

open Leanonia in
example {C P : Type} (F : Frame C P) (t : Test C P) (e : Value NodeId) (V : Cell → Prop) :
    (Test.not t).Settled F e V ↔ ¬ t.Holds F e V :=
  Test.not_settled_iff F t e V
```

So `not t` fails only when `t` holds for every fill of the voids. The two readings differ only on voids:

| Test | In `Settled`, a void |
|---|---|
| `minCount n`, `minCountOf n t` | does not count |
| `maxCount n`, `maxCountOf n t` | counts |
| `each t` | fails the test |
| `consistent` | counts as a filled value |
| `equals p`, `disjoint p`, `lessThan p`, `lessThanOrEquals p` | on either side fails the test |
| `stated` | counts, as in `Holds` |

`Check.Test.verdict` in `Leanonia/Check.lean` combines the two readings into one of three verdicts: `violated` when `Holds` fails, `satisfied` when `Settled` holds, and `pending` otherwise. `not t` is `violated` where `t` is `satisfied`, `satisfied` where `t` is `violated`, and `pending` where `t` is `pending`. `not (not t)` has the verdicts of `t`.

This table gives the verdict for one target entity whose path reaches one cell, or no cell. The filled value is the decimal 5. In the pair comparisons, the property `five` of the entity holds 5, and `nine` holds 9:

| Test | Filled value 5 | `unknown` | `absent` | Void | No cell at all |
|---|---|---|---|---|---|
| `stated` | satisfied | satisfied | satisfied | satisfied | violated |
| `minCount 1` | satisfied | satisfied | violated | pending | violated |
| `maxCount 0` | violated | violated | satisfied | pending | satisfied |
| `each (greaterThan 0)` | satisfied | satisfied | satisfied | pending | satisfied |
| `minCountOf 1 (greaterThan 0)` | satisfied | satisfied | violated | pending | violated |
| `maxCountOf 0 (greaterThan 0)` | violated | satisfied | satisfied | pending | satisfied |
| `equals five` | satisfied | violated | violated | violated | violated |
| `disjoint five` | violated | satisfied | satisfied | pending | satisfied |
| `lessThan nine` | satisfied | satisfied | satisfied | pending | satisfied |
| `lessThanOrEquals five` | satisfied | satisfied | satisfied | pending | satisfied |
| `not (minCount 1)` | violated | violated | satisfied | pending | satisfied |
| `not (each (greaterThan 0))` | violated | violated | violated | pending | violated |
| `not (each (lessThan 0))` | satisfied | violated | violated | pending | violated |
| `not (equals five)` | violated | satisfied | satisfied | satisfied | satisfied |
| `not (not (minCount 1))` | satisfied | satisfied | violated | pending | violated |

`check` reports a `violated` verdict as a violation. A `pending` verdict is not a violation. `check` lists every void of the current state as pending, whatever the rules.

## Nested shapes

The value test `property path t` applies the test `t` at a value, as a rule applies its test at a target entity. `t` reads the cells that `path` reaches from the value. In SHACL, it is `sh:node` around the shape of `t`, with `path` as the path of that shape ([shacl.md](shacl.md#shapes-for-each-rule-form)). This rule of the Factory schema requires a label on the equipment of every anomaly:

```lean
{ name := "equipment-labelled", target := .classes [.anomaly], path := .prop .onEquipment,
  test := .each (.property (.prop .label) (.minCount 1)) }
```

`ValueTest.node` (`Leanonia/Rule.lean`) joins a list of paths and tests with `and`, as one SHACL node shape with several property shapes. The empty list is `not (oneOf [])`, which every value passes. This value test requires exactly one label:

```lean
.node [(.prop .label, .minCount 1), (.prop .label, .maxCount 1)]
```

A nested shape starts at a filled value. Markers and voids are not values, so the outer test counts them as it counts them for any value test (see [How each slot state counts](#how-each-slot-state-counts)). From a value, a path reaches these cells:

| Value | A forward step `prop p` | An inverse step `inv p` |
|---|---|---|
| A node | The cells of `p` of that node, as from a target entity | The entities that have the node as a filled value of `p` |
| A literal or a quantity | No cell | The entities that have the value as a filled value of `p` |

So a string or a quantity fails `property (.prop .label) (.minCount 1)`. A nested test can hold another nested shape. `check` reads nested shapes to any depth. `shacl` refuses a rule whose SHACL shape nests shapes 15 levels deep or more, because pySHACL 0.40.2 stops validation at that depth by default ([shacl.md](shacl.md#refused-rules-and-data)).

The nested test is read in the reading of the value test, and `not` exchanges the readings at any depth. `each t` and `minCountOf n t` read `t` in their own reading, and `maxCountOf n t` reads `t` in the other one, because it counts the values that pass. So a void inside a nested shape can change the verdict of the outer rule from violated to pending. The rule is still violated when its test fails however the voids are filled, for example when another value fails the nested test of an `each`. `ValueTest.reads_mono` and `Test.reads_mono` prove together that `Settled` implies `Holds` for every value test and every test.

This table gives the verdict for one target entity. The value test is `property (.prop .label) (.minCount 1)`, and the path of the rule is `.prop .part`. `LeanoniaTest/Check.lean` checks each row with `Check.Test.verdict`:

| Cells of `part` | `each` | `not (each)` | `minCountOf 1` | `maxCountOf 0` |
|---|---|---|---|---|
| A part with a label, and a part without one | violated | satisfied | satisfied | violated |
| `unknown` | satisfied | violated | satisfied | satisfied |
| `absent` | satisfied | violated | violated | satisfied |
| A void | pending | pending | pending | pending |
| A string literal | violated | satisfied | violated | satisfied |
| A quantity | violated | satisfied | violated | satisfied |
| No cell at all | satisfied | violated | violated | satisfied |
| A part whose label is `unknown` | satisfied | violated | satisfied | violated |
| A part whose label is a void | pending | pending | pending | pending |
| A part with a label | satisfied | violated | satisfied | violated |

`check` reports a value that fails a nested shape as one violation of the outer rule, for the target entity. The detail names the values that fail and the nested test, such as `value ex:press_2 fails (label has at least 1 value)`, and not the cells inside the values. A void inside a nested shape is listed as pending under the entity that holds it. [checker.md](checker.md#the-table-report) shows such a report.

### Nested shapes in a condition

A rule applies to a target entity only when its condition holds in the `Settled` reading (`Graph.When g iri true` in `Leanonia/Semantics.lean`). `some path t` reads `t` in the reading of the condition, and `not c` reads `c` in the other reading. So while a rule applies, no fill of a void that a nested shape of the condition reads can turn the condition off. A void that the path of `some` reaches is different, as the last paragraph of this section shows.

These rules apply one test to an anomaly whose equipment has a label, and to an anomaly whose equipment has none:

```lean
{ name := "labelled-has-temperature", target := .classes [.anomaly],
  path := .prop .temperature, test := .minCount 1,
  when := .some (.prop .onEquipment) (.property (.prop .label) (.minCount 1)) },
{ name := "unlabelled-has-temperature", target := .classes [.anomaly],
  path := .prop .temperature, test := .minCount 1,
  when := .not (.some (.prop .onEquipment) (.property (.prop .label) (.minCount 1))) }
```

For an anomaly on equipment whose label is a void, neither condition holds. The first needs the label in the `Settled` reading, where a void does not count toward `minCount 1`. The second needs the first to fail in the `Holds` reading, where the void counts. So neither rule applies until an event fills the void.

`some path t` reads filled values only. An entity whose `path` reaches only voids or markers fails `some path t` in both readings, so `not (some path t)` holds for it, with or without a nested shape. So `unlabelled-has-temperature` applies to an anomaly whose `onEquipment` is a void. When the anomaly has no temperature, `check` reports `slot missing without a marker`, although a fill of the void with labelled equipment would turn the condition off.

## Derived rules

leanonia derives these rules from the schema, in `Schema.derivedRules` (`Leanonia/Schema.lean`). In each name, `p` is `propertyName p`.

| Rule | Created when | Target | Path | Test | Checks |
|---|---|---|---|---|---|
| `slot(p)` | some class lists `p` in `slots` | `.classes` of every class that lists `p` | `.prop p` | `.stated` | Each entity of those classes, or of their subclasses, has a cell of `p` |
| `consistent(p)` | always | `.subjectsOf p` | `.prop p` | `.consistent` | No value of `p` appears with an `unknown` or `absent` marker |
| `range(p)` | always | `.subjectsOf p` | `.prop p` | `.each (.fits (range p))` | Every value of `p` is in its range |
| `unit(p)` | `range p` is `.quantity units` | `.subjectsOf p` | `.prop p` | `.each (.unitIn units)` | Every value of `p` has a unit in `units` |

`derivedRules` lists the rules of each property in the order of `properties`, as `slot`, `consistent`, `range`, and `unit`. `Schema.allRules` is `derivedRules ++ rules`. `check` judges every rule of `allRules`, and the report orders rule rows by position in that list.

```lean
open Leanonia in
#guard Factory.schema.allRules.map Rule.name == [
  "slot(label)", "consistent(label)", "range(label)",
  "slot(onEquipment)", "consistent(onEquipment)", "range(onEquipment)",
  "slot(temperature)", "consistent(temperature)", "range(temperature)", "unit(temperature)",
  "temperature-max"]
```

## Definitions

`Definition` and `ClassExpr` are defined in `Leanonia/Rule.lean`. A definition gives a sufficient condition for membership in a class. `classify` reports the memberships that definitions derive, and [classification.md](classification.md) gives the meaning. Definitions never cause violations.

| `Definition` field | Type | Holds |
|---|---|---|
| `cls` | `C` | The defined class |
| `expr` | `ClassExpr C P` | The condition |

| `ClassExpr` constructor | Holds for a value when |
|---|---|
| `cls c` | the value is a node that is in class `c`, by record or by classification, directly or through a subclass |
| `and a b` | `a` and `b` hold |
| `some path e` | some filled value that `path` reaches from the value satisfies `e` |

Several definitions of one class are alternatives. An entity is in the class when any of them holds. The definitions of a schema read only that schema's context. These are the definitions of the plant example:

```lean
open Leanonia Plant.Base in
def plantDefs : List (Definition Class Property) := [
  { cls := .anomalousEquipment,
    expr := .and (.cls .equipment) (.some (.inv .onEquipment) (.cls .anomaly)) },
  { cls := .watchedEquipment,
    expr := .and (.cls .equipment) (.some (.inv .onEquipment) (.cls .escalatedAnomaly)) },
  { cls := .escalatedAnomaly,
    expr := .and (.cls .anomaly) (.some (.prop .onEquipment) (.cls .watchedEquipment)) } ]
```

The second and third definitions refer to each other. Classification takes the least fixpoint, so an entity that only this cycle supports is not classified.

## Compose a schema from modules

A large vocabulary can be split into a core schema and modules. A module is an `Extension B`, where `B` is the core schema. It declares its own classes and properties, and its parents, ranges, slots, rules, and definitions can use the classes and properties of `B`. `Schema.extend B X` composes `B` and the module `X` into one `Schema`, which every command, theorem, and export accepts as any other schema.

| `Extension B` field | Type | Default | Holds |
|---|---|---|---|
| `Class`, `Property` | `Type` | none | The class and property enumerations of the module |
| `classEq`, `propertyEq` | `DecidableEq Class`, `DecidableEq Property` | instance search | As in `Schema` |
| `classes`, `properties` | `List Class`, `List Property` | none | Every class and every property of the module |
| `classes_complete`, `properties_complete` | `∀ c : Class, c ∈ classes`, `∀ p : Property, p ∈ properties` | a proof by `cases` and `decide` | As in `Schema`. Leave them out. |
| `classIri`, `propertyIri` | `Class → IRI`, `Property → IRI` | none | As in `Schema` |
| `className`, `propertyName` | `Class → String`, `Property → String` | the local name of the IRI | As in `Schema` |
| `parents` | `Class → List (B.Class ⊕ Class)` | `fun _ => []` | The direct superclasses of each module class, `.inl c` for a class of `B` and `.inr c` for a class of the module |
| `range` | `Property → Range (B.Class ⊕ Class)` | none | The range of each module property |
| `slots` | `B.Class ⊕ Class → List Property` | `fun _ => []` | The module properties that each class must state. A module can add slots to a class of `B`. |
| `rules` | `List (Rule (B.Class ⊕ Class) (B.Property ⊕ Property))` | `[]` | Rules of the module |
| `defs` | `List (Definition (B.Class ⊕ Class) (B.Property ⊕ Property))` | `[]` | Definitions of the module |

An `Extension` has no `name` and no `shapeNamespace`. The composed schema `B.extend X` has these fields:

- `Class` is `B.Class ⊕ X.Class`, and `Property` is `B.Property ⊕ X.Property`. Write `.inl c` for a class of `B` and `.inr c` for a class of the module, in rules, records, and `has`.
- `name` and `shapeNamespace` are those of `B`, so the context name and the shape IRIs of the core rules stay the same. For another name, write `{ B.extend X with name := "..." }`. The context name and the name of the SHACL file change with it.
- `parents`, `range`, and `slots` join those of `B` and of `X`. A rule of `B` with the target `.classes [c]` also checks the entities of every module class that has `c` as an ancestor.
- `rules` is the rules of `B` and then the rules of `X`, and `defs` is joined in the same way. `allRules` derives the rules of every property of the composed schema once, so `slot`, `consistent`, `range`, and `unit` come for the properties of `B` and then of `X`.

This module adds pumps to the Factory schema of the steps above. A pump is equipment, so the core rule `slot(label)` checks it too:

```lean
namespace Pumps
open Leanonia

def lpm : IRI := ⟨"http://qudt.org/vocab/unit/L-PER-MIN"⟩

inductive Class where
  | pump
  deriving DecidableEq, Repr

inductive Property where
  | flowRate
  deriving DecidableEq, Repr

abbrev module : Extension Factory.schema where
  Class := Class
  Property := Property
  classes := [.pump]
  properties := [.flowRate]
  classIri
    | .pump => Factory.fac "Pump"
  propertyIri
    | .flowRate => Factory.fac "flowRate"
  parents
    | .pump => [.inl .equipment]
  range
    | .flowRate => .quantity [lpm]
  slots
    | .inr .pump => [.flowRate]
    | .inl _ => []
  rules := [
    { name := "flow-max", target := .classes [.inr .pump], path := .prop (.inr .flowRate),
      test := .each (.atMost (.quantity ⟨500.0, lpm⟩)) } ]

abbrev schema : Schema := Factory.schema.extend module

abbrev ontology : Ontology := .single "factory" schema
  [("fac", "http://example.org/factory#"), ("ex", "http://example.org/factory/data#")]

#guard ontology.problems == []
#guard schema.isSubclass (.inr .pump) (.inl .equipment)
#guard schema.allRules.map Rule.name == [
  "slot(label)", "consistent(label)", "range(label)",
  "slot(onEquipment)", "consistent(onEquipment)", "range(onEquipment)",
  "slot(temperature)", "consistent(temperature)", "range(temperature)", "unit(temperature)",
  "slot(flowRate)", "consistent(flowRate)", "range(flowRate)", "unit(flowRate)",
  "temperature-max", "flow-max"]

def ex (s : String) : IRI := ⟨"http://example.org/factory/data#" ++ s⟩

def records : Records ontology where
  base := [
    node (ex "pump_1") [.inr .pump] [has (.inr .flowRate) ⟨620.0, lpm⟩],
    node (ex "anomaly_4") [.inl .anomaly]
      [has (.inl .onEquipment) (ex "pump_1"), has (.inl .temperature) ⟨160.0, Factory.degC⟩] ]

def dataset : Dataset ontology := records.build

#eval IO.println (Report.of dataset (check dataset)).table

end Pumps
```

The `#eval` prints this table. The first row comes from a core rule, the second from a derived rule of a core property on a module class, and the third from a module rule:

```text
checked: 2 entities in 1 context (default)
violations: 3
  context  entity        rule             detail
  default  ex:anomaly_4  temperature-max  value 160.0 DEG_C fails <= 150.0 DEG_C
  default  ex:pump_1     slot(label)      slot missing without a marker
  default  ex:pump_1     flow-max         value 620.0 L-PER-MIN fails <= 500.0 L-PER-MIN
pending: 0
```

Write modules and composed schemas with `abbrev`, as the example does. `Schema.extend` and `Extension.also` are reducible, so that `has` can compute the type of a value from the range, as in `has (.inr .flowRate) ⟨620.0, lpm⟩`.

The build does not catch a name that the core and a module share. `Schema.problems` of the composed schema reports it (see [Problems found when the executable starts](#problems-found-when-the-executable-starts)). A module of the Factory schema with a class `equipment` and a property `label`, at other IRIs, gives these problems:

```text
["duplicate class name Equipment", "duplicate property name label", "duplicate rule name consistent(label)",
 "duplicate rule name range(label)"]
```

Two modules of the same core can be joined with `Extension.also X Y`, an `Extension B` whose classes are `X.Class ⊕ Y.Class`. In `B.extend (X.also Y)`, a class of `X` is `.inr (.inl c)` and a class of `Y` is `.inr (.inr c)`. The rules of `X` come before those of `Y`. A module that uses the classes or properties of another module is an `Extension (B.extend X)`, composed as `(B.extend X).extend Y`.

`Range.map`, `Path.map`, `Target.map`, `Condition.map`, `ValueTest.map`, `Test.map`, `Rule.map`, `ClassExpr.map`, and `Definition.map` (`Leanonia/Value.lean` and `Leanonia/Rule.lean`) rename the classes and properties of a value. `Schema.extend` uses them to move the rules and definitions of `B` into the composed schema. `mem_sum` proves `classes_complete` and `properties_complete` of the composed schema from those of `B` and `X`.

## Ontologies

`Ontology` is a structure in `Leanonia/Ontology.lean`.

| Field | Type | Default | Holds |
|---|---|---|---|
| `name` | `String` | none | The ontology name in messages, such as `unknown action lend; library has checkout, handOver, return` |
| `base` | `Schema` | none | The schema of the default context |
| `Aspect` | `Type` | none | The aspect enumeration |
| `aspectEq` | `DecidableEq Aspect` | instance search | Equality of aspects. `deriving DecidableEq` provides it. |
| `aspects` | `List Aspect` | none | Every aspect. The order sets the order of contexts in reports. |
| `aspects_complete` | `∀ a : Aspect, a ∈ aspects` | a proof by `cases` and `decide` | The proof that `aspects` is complete. Leave it out. |
| `schema` | `Aspect → Schema` | none | The schema of each aspect |
| `graphIri` | `Aspect → IRI` | none | The named graph that holds the aspect's statements in RDF, JSON-LD, and CSVW input |
| `bindings` | `List (Binding base Aspect schema)` | `[]` | Bindings between aspects |
| `prefixes` | `List (String × String)` | `[]` | Prefix and namespace pairs. Reports shorten IRIs with the longest matching namespace, and `run` expands `prefix:local` arguments. |

`Ontology.single name base prefixes` builds an ontology with no aspects. Its `Aspect` is `Empty`.

`Context` has two constructors, `base` for the default context and `aspect a` for an aspect. `Ontology.contexts` lists `.base` first and then each aspect in the order of `aspects`. `Ontology.schemaOf c` is the schema of context `c`, and `Ontology.contextName c` is that schema's `name`. Context names must be unique, so name the default schema `"default"` and each aspect schema after its aspect.

A binding states that two aspects classify the same entities alike. `Binding` is a structure in `Leanonia/Ontology.lean`, and `Bind O` (`Leanonia/Semantics.lean`) is the type of a binding of ontology `O`.

| `Binding` field | Type | Default | Holds |
|---|---|---|---|
| `left` | `A` | none | The first aspect |
| `leftClass` | `(schema left).Class` | none | A class of the first aspect |
| `right` | `A` | none | The second aspect |
| `rightClass` | `(schema right).Class` | none | A class of the second aspect |
| `when` | `Condition B.Class B.Property` | `.always` | A condition on the entity in the default context |

A binding holds for an entity when the entity is in `leftClass` in aspect `left` exactly when it is in `rightClass` in aspect `right`. Membership includes subclasses. The binding applies only to entities that have a class in the current state of the default context and for which `when` holds there. `Binding.name` is `binding(<left class name> ~ <right class name>)`, the rule name of a binding violation in reports. These are the bindings of the plant example:

```lean
open Leanonia Plant in
def plantBindings : List (Bind ontology) := [
  { left := .maintenance, leftClass := .failure, right := .quality, rightClass := .defectCause },
  { left := .quality, leftClass := .defectCause, right := .safety, rightClass := .hazard,
    when := .some (.prop .temperature) (.atLeast (.quantity ⟨80.0, degC⟩)) } ]

open Leanonia in
#guard Plant.ontology.bindings.map Binding.name ==
  ["binding(Failure ~ DefectCause)", "binding(DefectCause ~ Hazard)"]
```

## Problems found when the executable starts

Some problems in a schema type-check. `Schema.problems` (`Leanonia/Schema.lean`) and `Ontology.problems` (`Leanonia/Ontology.lean`) list them as messages. `cli` prints each problem of the ontology on standard error and exits with code 2 before it reads its arguments. [commands.md](commands.md) lists the problems that `cli` also finds in actions and queries.

| `Schema.problems` message | Cause |
|---|---|
| `duplicate class IRI <IRI>` | Two classes have the same `classIri` |
| `duplicate property IRI <IRI>` | Two properties have the same `propertyIri` |
| `name is empty or not IRI-safe: <name>` | A class or property name is empty or has a character other than a letter, a digit, a non-ASCII character that is not white space, `-`, `.`, `_`, `(`, or `)` |
| `duplicate class name <name>` | Two classes have the same `className` |
| `duplicate property name <name>` | Two properties have the same `propertyName` |
| `duplicate rule name <name>` | Two rules of `allRules` have the same name, such as a rule of your own named `range(mass)` |
| `rule name is not IRI-safe: <name>` | A rule name is empty or has a character that names may not have |
| `no units declared for <property IRI>` | A range is `.quantity []` |
| `rule <name>: oneOf lists a quantity, which RDF writes as a value node` | A `oneOf` list in a test or a condition holds a quantity |

`Ontology.problems` prefixes each problem of a context's schema with the context name, as in `default: duplicate class IRI http://example.org/factory#Thing`, and adds these problems:

| `Ontology.problems` message | Cause |
|---|---|
| `duplicate context name <name>` | Two contexts have schemas with the same `name` |
| `duplicate shape namespace <namespace>` | Two contexts have the same `shapeNamespace` |
| `duplicate graph IRI <IRI>` | Two aspects have the same `graphIri` |
| `duplicate binding <binding name>` | Two bindings have the same `Binding.name` |

To find these problems at build time, add a `#guard` to the file of the ontology, as the examples do:

```lean
open Leanonia in
#guard Plant.ontology.problems == []
```
