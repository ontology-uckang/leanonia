# Plant example

The plant example describes anomalies of manufacturing equipment. The default context records the equipment and the anomalies observed on it, with a temperature in degrees Celsius and a vibration in millimetres per second. Three aspects interpret the same anomalies. Maintenance records failures, quality records defect causes, and safety records hazards. Two bindings connect the aspects, and three definitions classify equipment and anomalies. `Plant.lean` holds the schema and the Lean data, and `PlantMain.lean` builds the executable `plant`.

## Run the example

Build the repository once, and then run the commands from the repository root:

```text
lake build
lake exe plant vocab
lake exe plant check
lake exe plant classify
lake exe plant query
```

`check` without a file checks the Lean data in `Plant.lean`. With a file, it checks the data in the file:

```text
$ lake exe plant check examples/plant/line3.trig
read: 40 quads, 4 contexts (default, maintenance, quality, safety)
checked: 6 entities in 4 contexts (default, maintenance, quality, safety)
violations: 1
  context  entity         rule                           detail
  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
pending: 0
unknown vocabulary: 0
```

The exit code is 1 because the data violates a binding. [Situations in the data](#situations-in-the-data) explains the violation. `classify` derives one class membership from the definitions:

```text
$ lake exe plant classify
classified: 6 entities in 4 contexts (default, maintenance, quality, safety)
memberships: 1
  context  class               entity      basis
  default  AnomalousEquipment  ex:press_1  definition(AnomalousEquipment)
```

## Read the tables

- The Class and Property columns hold the Lean constructor. The IRI column holds the IRI that `classIri` or `propertyIri` gives it. Reports, binding names, and derived rule names use the local name of the IRI, such as `Equipment` for `equipment`.
- The Superclasses column comes from `parents`. The Slots column comes from `slots` and lists the slots that the class declares. An entity of a subclass must also state the slots of its superclasses.
- The Range column holds the `Range` constructor that `range` gives the property. [Value ranges](../../docs/api/schema.md#value-ranges) describes each constructor. A unit appears as the local name of its IRI, and [Units](#units) lists the full IRIs.
- A rule checks the entities of its Target classes and of their subclasses. The Rules tables list the rules of `rules`. Every context also has the derived rules `slot(p)`, `consistent(p)`, `range(p)`, and `unit(p)`, which [Derived rules](../../docs/api/schema.md#derived-rules) describes.
- [Read a schema](../../docs/api/schema.md#read-a-schema) explains why each name appears in an enumeration, in a list, and in an IRI function.

Reports shorten IRIs with the two prefixes of the ontology. `plant:` is `http://example.org/plant#`, and `ex:` is `http://example.org/plant/data#`.

## Contexts

| Context | Lean namespace | Graph IRI | Meaning |
|---|---|---|---|
| `default` | `Plant.Base` | none, the default graph | The equipment and the anomalies observed on it |
| `maintenance` | `Plant.Maintenance` | `http://example.org/plant/graph/maintenance` | Anomalies that maintenance records as failures |
| `quality` | `Plant.Quality` | `http://example.org/plant/graph/quality` | Anomalies that quality records as causes of defects |
| `safety` | `Plant.Safety` | `http://example.org/plant/graph/safety` | Anomalies that safety records as hazards |

Each namespace holds the enumerations `Class` and `Property` and the `schema` of its context. The enumeration `Plant.Aspect` lists the three aspects, and `Plant.ontology` groups the four contexts. An entity can appear in several contexts with the same IRI. In the data, `ex:anomaly_85` is an anomaly in the default context and a failure, a defect cause, and a hazard in the aspects.

## Default context

### Classes

| Class | IRI | Superclasses | Slots | Meaning |
|---|---|---|---|---|
| `equipment` | `http://example.org/plant#Equipment` | none | `label` | A piece of equipment. In the data, the press `ex:press_1`, the line `ex:line_3`, and the site `ex:site_1` are equipment, and `partOf` links each one to the larger one. |
| `anomaly` | `http://example.org/plant#Anomaly` | none | `onEquipment`, `temperature`, `vibration` | An anomaly observed on a piece of equipment, with the temperature and the vibration recorded for it. The three aspects interpret anomalies. |
| `anomalousEquipment` | `http://example.org/plant#AnomalousEquipment` | `equipment` | none | Equipment that has an anomaly. The definition puts an `equipment` in this class when some `anomaly` has it as its `onEquipment` value. `classify` puts `ex:press_1` in this class. |
| `watchedEquipment` | `http://example.org/plant#WatchedEquipment` | `equipment` | none | Equipment that has an escalated anomaly. The definition puts an `equipment` in this class when some `escalatedAnomaly` has it as its `onEquipment` value. The data has no entity in this class. |
| `escalatedAnomaly` | `http://example.org/plant#EscalatedAnomaly` | `anomaly` | none | An anomaly on watched equipment. The definition puts an `anomaly` in this class when its `onEquipment` value is a `watchedEquipment`. This definition and the definition of `watchedEquipment` refer to each other. Classification takes the least fixpoint, so the two definitions alone put no entity in either class. The data has no entity in this class. |

### Properties

| Property | IRI | Range | Meaning |
|---|---|---|---|
| `label` | `http://example.org/plant#label` | `string` | The name of a piece of equipment, such as `"Press 1"`. It is a slot of `equipment`. |
| `onEquipment` | `http://example.org/plant#onEquipment` | `entity equipment` | The equipment on which an anomaly was observed. It is a slot of `anomaly`. The definitions follow it in both directions. |
| `temperature` | `http://example.org/plant#temperature` | `quantity [DEG_C]` | The temperature recorded for an anomaly, in degrees Celsius. It is a slot of `anomaly`. The binding from quality to safety applies when it is at least 80.0 `DEG_C`. |
| `vibration` | `http://example.org/plant#vibration` | `quantity [MilliM-PER-SEC]` | The vibration recorded for an anomaly, in millimetres per second. It is a slot of `anomaly`, so an anomaly must state a value, `unknown`, `absent`, or a void. |
| `partOf` | `http://example.org/plant#partOf` | `entity equipment` | The larger piece of equipment that contains this one. No class declares it as a slot, so equipment can leave it out. The query `equipment-units` follows it one or more times. |

### Rules

| Rule | Target | Meaning |
|---|---|---|
| `vibration-nonnegative` | `anomaly` | Every filled `vibration` value of an anomaly is at least 0. An `unknown` or `absent` vibration passes. |

### Units

| Unit | IRI | Lean name | Meaning |
|---|---|---|---|
| `DEG_C` | `http://qudt.org/vocab/unit/DEG_C` | `degC` | Degrees Celsius |
| `MilliM-PER-SEC` | `http://qudt.org/vocab/unit/MilliM-PER-SEC` | `mmPerSec` | Millimetres per second |

## Maintenance aspect

### Classes

| Class | IRI | Superclasses | Slots | Meaning |
|---|---|---|---|---|
| `failure` | `http://example.org/plant/maintenance#Failure` | none | `failureMode` | An anomaly that maintenance records as a failure. In the data, `ex:anomaly_85` is a failure. |

### Properties

| Property | IRI | Range | Meaning |
|---|---|---|---|
| `failureMode` | `http://example.org/plant/maintenance#failureMode` | `string` | The mode of a failure, such as `"overheating"`. It is a slot of `failure`. |

### Rules

The maintenance schema has no rules of its own. It has the derived rules `slot(failureMode)`, `consistent(failureMode)`, and `range(failureMode)`.

## Quality aspect

### Classes

| Class | IRI | Superclasses | Slots | Meaning |
|---|---|---|---|---|
| `defectCause` | `http://example.org/plant/quality#DefectCause` | none | `defectType` | An anomaly that quality records as the cause of a defect. In the data, `ex:anomaly_85` is a defect cause. |

### Properties

| Property | IRI | Range | Meaning |
|---|---|---|---|
| `defectType` | `http://example.org/plant/quality#defectType` | `string` | The type of the defect, such as `"warping"`. It is a slot of `defectCause`. |
| `affectedUnits` | `http://example.org/plant/quality#affectedUnits` | `integer` | The number of affected units, such as 12. No class declares it as a slot, so a defect cause can leave it out. |

### Rules

| Rule | Target | Meaning |
|---|---|---|
| `affected-units-nonnegative` | `defectCause` | Every filled `affectedUnits` value of a defect cause is at least 0. |

## Safety aspect

### Classes

| Class | IRI | Superclasses | Slots | Meaning |
|---|---|---|---|---|
| `hazard` | `http://example.org/plant/safety#Hazard` | none | `severity` | An anomaly that safety records as a hazard. In the data, all three anomalies are hazards. |

### Properties

| Property | IRI | Range | Meaning |
|---|---|---|---|
| `severity` | `http://example.org/plant/safety#severity` | `string` | The severity of a hazard. It is a slot of `hazard`, and a rule limits it to three values. |

### Rules

| Rule | Target | Meaning |
|---|---|---|
| `severity-scale` | `hazard` | Every filled `severity` value of a hazard is `"low"`, `"medium"`, or `"high"`. |

## Bindings

A binding holds for an entity when the entity is in the first class in the first aspect exactly when it is in the second class in the second aspect. A binding applies only to entities that have a class in the default context and that meet its condition there. Reports print a binding violation in the context `-`.

| Binding | Condition | Meaning |
|---|---|---|
| `binding(Failure ~ DefectCause)` | always | An entity is a `failure` in maintenance exactly when it is a `defectCause` in quality. |
| `binding(DefectCause ~ Hazard)` | some filled `temperature` value is at least 80.0 `DEG_C` | An entity with a temperature of at least 80.0 °C is a `defectCause` in quality exactly when it is a `hazard` in safety. An `unknown` temperature does not meet the condition. |

## Data files

The data files hold the same data in three formats. Each one reads as 40 quads, and `check` gives the same report for each. The Lean data `records` in `Plant.lean` has the same current state.

| File | Format | Contents |
|---|---|---|
| `line3.trig` | TriG | The default context in the default graph, and each aspect in its named graph |
| `line3.jsonld` | JSON-LD 1.1 | The same data, with one `@graph` object for each aspect. It uses the context file `plant-context.jsonld`. |
| `plant-context.jsonld` | JSON-LD context | The prefixes and terms that `line3.jsonld` uses. It holds no data. |
| `equipment.csv`, `anomalies.csv` | CSVW | The equipment and the anomalies of the default context |
| `failures.csv`, `defects.csv`, `hazards.csv` | CSVW | The maintenance, quality, and safety statements, one aspect for each file |
| `csv-metadata.json` | CSVW metadata | The table schema of each CSV file. It maps each column to a property IRI and gives each row its class. |

A CSV file has no graph name. Write `--context` and the graph IRI of the aspect after each aspect file:

```text
lake exe plant check examples/plant/equipment.csv examples/plant/anomalies.csv examples/plant/failures.csv --context http://example.org/plant/graph/maintenance examples/plant/defects.csv --context http://example.org/plant/graph/quality examples/plant/hazards.csv --context http://example.org/plant/graph/safety
```

### Situations in the data

| Entity | Situation |
|---|---|
| `ex:press_1`, `ex:line_3`, `ex:site_1` | Three pieces of equipment, `"Press 1"`, `"Line 3"`, and `"Site 1"`. The press is part of the line, and the line is part of the site. |
| `ex:anomaly_85` | An anomaly on the press at 85.0 °C with an `unknown` vibration. It is a failure with the mode `"overheating"`, a defect cause of type `"warping"` with 12 affected units, and a hazard of severity `"high"`. Both bindings hold. |
| `ex:anomaly_80` | An anomaly on the press at 80.0 °C with an `absent` vibration. It is a hazard of severity `"medium"` but not a defect cause, and its temperature meets the condition of `binding(DefectCause ~ Hazard)`. `check` reports this violation. |
| `ex:anomaly_79` | An anomaly on the press at 79.9 °C with a vibration of 4.2 mm/s. It is a hazard of severity `"low"` but not a defect cause. Its temperature is below 80.0 °C, so `binding(DefectCause ~ Hazard)` does not apply. |

The `absent` vibration of `ex:anomaly_80` states the slot, so `slot(vibration)` passes. The `unknown` vibration of `ex:anomaly_85` passes `vibration-nonnegative`, which reads only filled values.
