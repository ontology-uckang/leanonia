# Classify by definitions

A definition states a sufficient condition for membership in a class ([schema.md](schema.md#definitions)). The classifier finds every entity that the definitions place in a class, in addition to the classes that the data records. It reports these memberships and changes nothing else: rules, `check`, and actions read only recorded classes.

The meaning is defined in `Leanonia/Semantics.lean`, the classifier in `Leanonia/Classify.lean`, and the theorems in `Leanonia/ClassifySound.lean`. The examples on this page use the plant example (`examples/plant/Plant.lean`), whose default context has three definitions.

## Definitions and the least fixpoint

These definitions in `Leanonia/Semantics.lean` state which memberships the definitions derive in one graph. `M : NodeId → S.Class → Prop` is any assignment of classes to nodes.

| Definition | Holds when |
|---|---|
| `Graph.Entity g n` | `n` has a recorded class or a cell in `g` |
| `Graph.Matches g M e v` | Value `v` satisfies class expression `e`, when `M` gives the classes. `cls c` needs a node `n` with `M n c`. `and a b` needs both. `some path e` needs a filled value `x` that `path` reaches from `v`, such that `x` satisfies `e`. |
| `Graph.Derives g M n k` | `n` has a recorded class that is `k` or a subclass of `k`, or `n` is an entity and some definition of `k` or of a subclass of `k` matches `n` under `M` |
| `Graph.Closed g M` | Every membership that `M` derives is already in `M` |
| `Graph.Classified g n k` | `M n k` holds for every closed `M` |

`Classified` is the least closed assignment. An entity is in a class only when a finite chain of definitions, starting from recorded classes, places it there. Definitions that refer to each other do not support each other without such a chain.

The plant definitions show this. `WatchedEquipment` is equipment with an `EscalatedAnomaly` on it, and `EscalatedAnomaly` is an anomaly on `WatchedEquipment`. An anomaly recorded as `EscalatedAnomaly` makes its press `WatchedEquipment`, and that press makes its other anomalies `EscalatedAnomaly`. A press and an anomaly that only this cycle connects are in neither class.

A definition reads only the graph of its own context. `some` follows filled values, so an `unknown` marker, an `absent` marker, or a void never satisfies it.

## The classifier

`Graph.classify g` computes the classification of one graph. It returns a `Classification S`, defined in `Leanonia/Classify.lean`:

| Function | Returns |
|---|---|
| `Classification.has r n k` | Whether `n` is in class `k`, recorded or derived, including subclasses |
| `Classification.instances r k` | Every entity of the graph that is in class `k` |
| `Classification.justifying r n k` | The positions in `defs` of the definitions of `k`, or of a subclass of `k`, that match `n` |

The classifier starts from the recorded classes and applies the definitions until no membership is added. After a round adds memberships, it tests again only the entities that can read them: the entities themselves and the entities from which a definition's path reaches them.

`classify d` classifies the current state of every context of dataset `d`. It returns a `Classify.Result O` with two fields:

| Field | Type | Holds |
|---|---|---|
| `memberships` | `List (Membership O)` | One membership for each context, defined class, and entity in the class |
| `entities` | `Nat` | The number of distinct entities in the current state of some context |

A defined class is a class with at least one definition. `Schema.defined S` lists them in the order of `classes`. `classify` reports every entity in a defined class, including entities that the data records in it.

| `Membership` field | Type | Holds |
|---|---|---|
| `context` | `Context O.Aspect` | The context |
| `entity` | `NodeId` | The entity |
| `cls` | `(O.schemaOf context).Class` | The defined class |
| `recorded` | `Bool` | Whether the current state records the entity in the class or a subclass of it |
| `definitions` | `List Nat` | The positions in `defs` of the definitions that place the entity in the class |

`Schema.definitionLabel S i` names the definition at position `i`. The label is `definition(<class name>)`, or `definition(<class name>, <j>)` for the `j`th of several definitions of one class.

In the plant data, `press_1` is recorded as `Equipment`, and three anomalies are on it. The definition of `AnomalousEquipment` places `press_1` in that class. The current state does not record it, so a rule that targets `AnomalousEquipment` does not apply to `press_1`:

```lean
open Leanonia Plant in
#guard match dataset.find? (ex "press_1") with
  | some e =>
    dataset.view.base.hasType e .anomalousEquipment == false &&
      dataset.view.base.classify.has e .anomalousEquipment &&
      dataset.view.base.classify.has e .equipment
  | none => false

open Leanonia Plant in
#guard (classify dataset).memberships.length == 1 &&
  (List.range 3).map Base.schema.definitionLabel ==
    ["definition(AnomalousEquipment)", "definition(WatchedEquipment)",
     "definition(EscalatedAnomaly)"]
```

## The `classify` command

```text
<exe> classify [<file> [--context <graph IRI>]]... [--json]
```

Without files, the command classifies the Lean data of the example. With files, it classifies the imported data. The report is built by `ClassifyReport.of` in `Leanonia/Report.lean`. Import diagnostics do not appear, so use `check` to see them.

The table has these lines:

| Line | Content |
|---|---|
| `read:` | With files only. The same line as in the `check` report ([checker.md](checker.md#the-table-report)). |
| `classified:` | The number of entities, and every context of the ontology |
| `memberships:` | The number of memberships, and the rows with columns `context`, `class`, `entity`, and `basis` |

Rows are sorted by context, by the position of the class in `classes`, and by the entity's full IRI. The `basis` column is `recorded` when the current state records the membership. Otherwise it lists the labels of the definitions that place the entity in the class, joined by `, `.

```text
$ lake exe plant classify
classified: 6 entities in 4 contexts (default, maintenance, quality, safety)
memberships: 1
  context  class               entity      basis
  default  AnomalousEquipment  ex:press_1  definition(AnomalousEquipment)
```

In this file, `cycle.ttl`, `anomaly_71` is the only entity recorded in a defined class:

```turtle
@prefix plant: <http://example.org/plant#> .
@prefix ex:    <http://example.org/plant/data#> .
@prefix qudt:  <http://qudt.org/schema/qudt/> .
@prefix unit:  <http://qudt.org/vocab/unit/> .

ex:press_71 a plant:Equipment ; plant:label "Press 71" .
ex:press_72 a plant:Equipment ; plant:label "Press 72" .
ex:press_74 a plant:Equipment ; plant:label "Press 74" .

ex:anomaly_71 a plant:EscalatedAnomaly ; plant:onEquipment ex:press_71 ;
    plant:temperature [ qudt:numericValue 93.0 ; qudt:unit unit:DEG_C ] ;
    plant:vibration [ qudt:numericValue 2.4 ; qudt:unit unit:MilliM-PER-SEC ] .

ex:anomaly_72 a plant:Anomaly ; plant:onEquipment ex:press_71 , ex:press_72 ;
    plant:temperature [ qudt:numericValue 61.0 ; qudt:unit unit:DEG_C ] ;
    plant:vibration [ qudt:numericValue 0.9 ; qudt:unit unit:MilliM-PER-SEC ] .

ex:anomaly_73 a plant:Anomaly ; plant:onEquipment ex:press_72 ;
    plant:temperature [ qudt:numericValue 58.0 ; qudt:unit unit:DEG_C ] ;
    plant:vibration [ qudt:numericValue 0.7 ; qudt:unit unit:MilliM-PER-SEC ] .

ex:anomaly_74 a plant:Anomaly ; plant:onEquipment ex:press_74 ;
    plant:temperature [ qudt:numericValue 66.0 ; qudt:unit unit:DEG_C ] ;
    plant:vibration [ qudt:numericValue 1.4 ; qudt:unit unit:MilliM-PER-SEC ] .
```

`anomaly_71` is on `press_71`, so `press_71` is watched. `anomaly_72` is on `press_71` and `press_72`, so it is escalated, `press_72` is watched, and `anomaly_73` on `press_72` is escalated. `press_74` and `anomaly_74` would only support each other, so they are in neither class:

```text
$ lake exe plant classify cycle.ttl
read: 39 quads, 1 context (default)
classified: 7 entities in 4 contexts (default, maintenance, quality, safety)
memberships: 8
  context  class               entity         basis
  default  AnomalousEquipment  ex:press_71    definition(AnomalousEquipment)
  default  AnomalousEquipment  ex:press_72    definition(AnomalousEquipment)
  default  AnomalousEquipment  ex:press_74    definition(AnomalousEquipment)
  default  WatchedEquipment    ex:press_71    definition(WatchedEquipment)
  default  WatchedEquipment    ex:press_72    definition(WatchedEquipment)
  default  EscalatedAnomaly    ex:anomaly_71  recorded
  default  EscalatedAnomaly    ex:anomaly_72  definition(EscalatedAnomaly)
  default  EscalatedAnomaly    ex:anomaly_73  definition(EscalatedAnomaly)
```

With `--json`, the command prints the keys `read` (with files only), `contexts`, `entities`, and `memberships`. Each membership has `context`, `entity` and `class` as full IRIs, `recorded`, and `definitions`, the labels of every matching definition. A recorded membership also lists its matching definitions here.

```text
$ lake exe plant classify --json
{
  "contexts": ["default", "maintenance", "quality", "safety"],
  "entities": 6,
  "memberships": [
    {"context": "default", "entity": "http://example.org/plant/data#press_1", "class": "http://example.org/plant#AnomalousEquipment", "recorded": false, "definitions": ["definition(AnomalousEquipment)"]}
  ]
}
```

| Exit code | Means |
|---|---|
| 0 | The report is printed. Memberships are not violations. |
| 2 | An error, as for `check`. `--strict-vocabulary` is an error here: `--strict-vocabulary belongs to check`. |

## Guarantees

These theorems in `Leanonia/ClassifySound.lean` connect the classifier to the meaning. [theorems.md](theorems.md) also gives all of them except `Graph.classified_closed`.

| Theorem | States |
|---|---|
| `Graph.mem_instances g n k` | `n ∈ g.classify.instances k ↔ g.Classified n k` |
| `Graph.classified_fixpoint g n k` | `g.Derives g.Classified n k ↔ g.Classified n k`. The classification is a fixpoint. |
| `Graph.classified_least g hM h` | If `g.Closed M` and `g.Classified n k`, then `M n k`. The classification is the least closed assignment. |
| `Graph.classified_closed g` | `g.Closed g.Classified` |
| `mem_classify d c n k` | `classify d` has a membership of `n` in `k` for context `c`, with `recorded` equal to `(d.view.get c).hasType n k`, exactly when `k` is a defined class and `(d.view.get c).Classified n k` |

`mem_classify` means that every row of the report is a membership that the definitions derive, and that the report has a row for each such membership of a defined class.

```lean
open Leanonia in
example {S : Schema} (g : Graph S) (n : NodeId) (k : S.Class) :
    n ∈ g.classify.instances k ↔ g.Classified n k :=
  g.mem_instances n k
```

## Rules do not target derived classes

The classifier does not add its memberships to the current state. Rule targets, `isA` tests, `is` conditions, entity ranges, bindings, and the local check of actions read the classes that the data records. A rule that targets a defined class applies only to entities recorded in it. `check`, `Dataset.Satisfies`, and the guarantees of [checker.md](checker.md#the-meaning) and [actions.md](actions.md#guarantees) do not depend on definitions.
