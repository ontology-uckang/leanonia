# Caffeine example

The caffeine example describes the HPLC analysis of caffeine in regular and decaf instant coffee. The data covers the analysis runs and their results, the preparation of the regular coffee sample, and a method performance evaluation on two columns. Most class and property IRIs come from OBO ontologies such as OBI, IAO, BFO, RO, ChEBI, and FoodOn. One class IRI comes from the Allotrope result ontology, `label` is `rdfs:label`, and the other names are in the namespace `https://example.org/caffeine-ontology#`. A measured value is a quantity, a number with a unit IRI, and most unit IRIs come from UO. `Caffeine.lean` holds the schema and the Lean data, and `CaffeineMain.lean` builds the executable `caffeine`.

## Run the example

Build the repository once, and then run the commands from the repository root:

```text
lake build
lake exe caffeine vocab
lake exe caffeine check
lake exe caffeine classify
lake exe caffeine query
```

`check` without a file checks the Lean data in `Caffeine.lean`. With a file, it checks the data in the file. `caffeine-invalid.ttl` breaks eight rules:

```text
$ lake exe caffeine check examples/caffeine/caffeine-invalid.ttl
read: 24 quads, 1 context (default)
checked: 6 entities in 1 context (default)
violations: 8
  context  entity                                             rule                       detail
  default  https://example.org/caffeine-kg-test/d_conc_x      range(IAO_0000004)         value "2.3" fails range quantity
  default  https://example.org/caffeine-kg-test/d_conc_x      unit(IAO_0000004)          value "2.3" fails unit in (UO_0000273, UO_0000031, UO_0000187, UO_0000186, UO_0000101, UO_0000027, UO_0000018, UO_0000106, milligram_per_gram, milliliter_per_minute)
  default  https://example.org/caffeine-kg-test/d_conc_x      concentration-nonnegative  value "2.3" fails >= 0
  default  https://example.org/caffeine-kg-test/d_conc_x      concentration-unit         value "2.3" fails unit in (UO_0000273)
  default  https://example.org/caffeine-kg-test/d_conc_x      concentration-provenance   no value along ^OBI_0000299/OBI_0000293
  default  https://example.org/caffeine-kg-test/d_massfrac_x  decaf-limit                value 2.1 milligram_per_gram fails < 1 milligram_per_gram
  default  https://example.org/caffeine-kg-test/d_massfrac_y  fraction-unit              value 2 UO_0000187 fails unit in (milligram_per_gram)
  default  https://example.org/caffeine-kg-test/d_massfrac_y  fraction-about-coffee      0 values matching (type FOODON_03543416) or (type FOODON_03543417), at least 1 required
pending: 0
unknown vocabulary: 0
```

The exit code is 1 because the report has violations. `classify` derives two memberships from the definition of `caffeineAssay`:

```text
$ lake exe caffeine classify
classified: 42 entities in 1 context (default)
memberships: 2
  context  class          entity                                         basis
  default  CaffeineAssay  https://example.org/caffeine-kg/assay_decaf    definition(CaffeineAssay)
  default  CaffeineAssay  https://example.org/caffeine-kg/assay_regular  definition(CaffeineAssay)
```

## Read the tables

- The Class and Property columns hold the Lean constructor. The IRI column holds the IRI that `classIri` or `propertyIri` gives it. Reports and derived rule names use the local name of the IRI, so a report prints `IAO_0000004` for the property `measurementValue`, as in `range(IAO_0000004)`.
- The Superclasses column comes from `parents`. The schema declares no slots, so the Slots column says none in every row.
- The Range column holds the `Range` constructor that `range` gives the property. [Value ranges](../../docs/api/schema.md#value-ranges) describes each constructor. A unit appears as the local name of its IRI, and [Units](#units) lists the full IRIs.
- A rule checks the entities of its Target classes and of their subclasses. The Rules table lists the rules of `rules`. The schema also has the derived rules `consistent(p)` and `range(p)` for each property, and `unit(p)` for the two quantity properties. [Derived rules](../../docs/api/schema.md#derived-rules) describes them.
- [Read a schema](../../docs/api/schema.md#read-a-schema) explains why each name appears in an enumeration, in a list, and in an IRI function.

The ontology declares no prefixes, so reports print every IRI in full. In the situations below, `ex:` stands for `https://example.org/caffeine-kg/` and `ex2:` for `https://example.org/caffeine-kg-test/`.

## Default context

The ontology has one context, `default`, and no aspects. `Ontology.single` builds it from `Caffeine.schema`, whose enumerations are `Caffeine.Class` and `Caffeine.Property`. The ontology has no bindings.

### Classes

| Class | IRI | Superclasses | Slots | Meaning |
|---|---|---|---|---|
| `analyteAssay` | `http://purl.obolibrary.org/obo/OBI_0000443` | none | none | An analyte assay. `analyticalChromatography`, `hplcRun`, and `repeatabilityRun` are its subclasses, and the definition of `caffeineAssay` starts from it. No entity of the data records it directly. |
| `analyticalChromatography` | `http://purl.obolibrary.org/obo/OBI_0001630` | `analyteAssay` | none | Analytical chromatography, a kind of analyte assay. `hplcRun` is its subclass. |
| `hplcRun` | `http://purl.obolibrary.org/obo/OBI_0002116` | `analyticalChromatography` | none | An HPLC run. In the data, three entities record this class. Two runs analyse the injection solutions of regular and decaf coffee, and the third is a short-column run on column 3. The repeatability runs are HPLC runs through their class. |
| `repeatabilityRun` | `https://example.org/caffeine-ontology#RepeatabilityRun` | `hplcRun` | none | A repeatability run, a kind of HPLC run. In the data, one run on each column evaluates precision and accuracy at 12 mg/L, and each one outputs a `precision` and an `accuracy`. |
| `caffeineAssay` | `https://example.org/caffeine-ontology#CaffeineAssay` | none | none | A caffeine assay. The definition puts an entity in this class when it is an `analyteAssay`, some `hasInput` value is a `caffeine`, and some `realizes` value is an `analyteRole` whose `inheresIn` value is a `caffeine`. `classify` puts the two HPLC runs on injection solutions in this class. |
| `datum` | `http://purl.obolibrary.org/obo/IAO_0000032` | none | none | A datum. The six classes from `concentration` to `accuracy` are its subclasses. Three rules require one `measurementValue` and an `isAbout` value for every datum. |
| `concentration` | `https://example.org/caffeine-ontology#CaffeineConcentration` | `datum` | none | A caffeine concentration in mg/L. In the data, each concentration is the output of an HPLC run and is about an injection solution. |
| `massFraction` | `https://example.org/caffeine-ontology#CaffeineMassFraction` | `datum` | none | A caffeine mass fraction in mg/g. In the data, each mass fraction is about a coffee portion. A mass fraction about decaf coffee must be below 1 mg/g. |
| `detectionLimit` | `https://example.org/caffeine-ontology#DetectionLimit` | `datum` | none | A detection limit in mg/L. In the data, each performance evaluation outputs one, and the limit is about that evaluation. |
| `quantificationLimit` | `https://example.org/caffeine-ontology#QuantificationLimit` | `datum` | none | A quantification limit in mg/L. In the data, each performance evaluation outputs one, and the limit is about that evaluation. |
| `precision` | `https://example.org/caffeine-ontology#ConcentrationPrecision` | `datum`, `relativeStandardDeviation` | none | The precision of a concentration, as a relative standard deviation in percent. In the data, each repeatability run outputs one. |
| `accuracy` | `https://example.org/caffeine-ontology#ConcentrationAccuracy` | `datum` | none | The accuracy of a concentration in percent. In the data, each repeatability run outputs one. |
| `relativeStandardDeviation` | `http://purl.allotrope.org/ontologies/result#AFR_0002443` | none | none | A relative standard deviation. `precision` is its subclass. No entity of the data records it directly. |
| `caffeine` | `http://purl.obolibrary.org/obo/CHEBI_27732` | none | none | Caffeine. In the data, two entities are the caffeine in the injection solutions of regular and decaf coffee, each one `partOf` its solution. |
| `analyteRole` | `http://purl.obolibrary.org/obo/OBI_0000275` | none | none | An analyte role. In the data, each HPLC run on an injection solution realizes one analyte role, and the role inheres in the caffeine of that solution. |
| `sample` | `http://purl.obolibrary.org/obo/OBI_0000747` | none | none | A sample. In the data, the coffee portions, the extract, the filtrate, and the injection solutions are samples. |
| `coffee` | `http://purl.obolibrary.org/obo/FOODON_03543416` | none | none | Coffee. In the data, a commercial instant coffee and the 0.5 g portion taken from it are coffee. The portion is also a `sample`. |
| `decafCoffee` | `http://purl.obolibrary.org/obo/FOODON_03543417` | none | none | Decaf coffee. In the data, a commercial decaf instant coffee and its 0.5 g portion are decaf coffee. The schema does not make it a subclass of `coffee`, and `fraction-about-coffee` accepts either class. |
| `methodParameter` | `https://example.org/caffeine-ontology#MethodParameter` | none | none | A numeric parameter of a protocol. In the data, the sample preparation protocol has two, a coffee mass and a water volume. |
| `performanceEvaluation` | `https://example.org/caffeine-ontology#MethodPerformanceEvaluation` | none | none | A method performance evaluation on one column. In the data, there is one evaluation for column 1 and one for column 2. Each one has a repeatability run as a part and outputs a detection limit and a quantification limit. |
| `column` | `http://purl.obolibrary.org/obo/OBI_0000603` | none | none | A column. In the data, column 1 is a ZORBAX Eclipse Plus C18, 4.6 × 150 mm, 5 µm, and column 2 is a Poroshell 120 EC-C18, 3.0 × 150 mm, 2.7 µm. |
| `protocol` | `http://purl.obolibrary.org/obo/OBI_0000272` | none | none | A protocol. In the data, one protocol describes the coffee sample preparation, and the extraction and the filtration follow it. |
| `extraction` | `http://purl.obolibrary.org/obo/OBI_0302884` | none | none | An extraction. In the data, one extraction takes the regular coffee portion, magnesium oxide, and ultrapure water as inputs and outputs an extract. |
| `filtration` | `http://purl.obolibrary.org/obo/OBI_0302885` | none | none | A filtration. In the data, one filtration turns the extract into a filtrate. |
| `dilution` | `https://example.org/caffeine-ontology#Dilution` | none | none | A dilution. In the data, one 1:10 dilution turns the filtrate into the injection solution of regular coffee. |
| `dataTransformation` | `http://purl.obolibrary.org/obo/OBI_0200000` | none | none | A data transformation. In the data, one calculation outputs the mass fraction of regular coffee from its concentration. |
| `magnesiumOxide` | `http://purl.obolibrary.org/obo/CHEBI_31794` | none | none | Magnesium oxide, MgO. In the data, it is an input of the extraction. |
| `water` | `http://purl.obolibrary.org/obo/CHEBI_15377` | none | none | Water. In the data, ultrapure water is an input of the extraction. |

### Properties

| Property | IRI | Range | Meaning |
|---|---|---|---|
| `label` | `http://www.w3.org/2000/01/rdf-schema#label` | `text` | A label, with or without a language tag. Every entity of the data has a Korean label with the tag `ko`. |
| `hasInput` | `http://purl.obolibrary.org/obo/OBI_0000293` | `anyEntity` | An input of a process. In the data, the HPLC runs on injection solutions, the extraction, the filtration, the dilution, and the calculation have inputs. |
| `hasOutput` | `http://purl.obolibrary.org/obo/OBI_0000299` | `anyEntity` | An output of a process. In the data, the outputs are concentrations, samples, a mass fraction, limits, precisions, and accuracies. `concentration-provenance` follows it backwards. |
| `realizes` | `http://purl.obolibrary.org/obo/BFO_0000055` | `entity analyteRole` | The analyte role that a process realizes. The definition of `caffeineAssay` reads it. |
| `inheresIn` | `http://purl.obolibrary.org/obo/RO_0000052` | `anyEntity` | The bearer of a role. In the data, each analyte role inheres in the caffeine of one injection solution. |
| `partOf` | `http://purl.obolibrary.org/obo/BFO_0000050` | `anyEntity` | The whole that an entity is part of. In the data, the caffeine of each injection solution is part of that solution. |
| `hasPart` | `http://purl.obolibrary.org/obo/BFO_0000051` | `anyEntity` | A part of a whole. In the data, each performance evaluation has its repeatability run as a part. |
| `derivesFrom` | `http://purl.obolibrary.org/obo/RO_0001000` | `anyEntity` | The entity that this one derives from. In the data, each 0.5 g coffee portion derives from its instant coffee. |
| `isAbout` | `http://purl.obolibrary.org/obo/IAO_0000136` | `anyEntity` | The entity that a datum is about. In the data, concentrations are about injection solutions, mass fractions about coffee portions, limits about performance evaluations, and precisions and accuracies about repeatability runs. |
| `measurementValue` | `http://purl.obolibrary.org/obo/IAO_0000004` | `quantity` with ten units | The measured value of a datum, a number with a unit. Reports print it by its local name. The datum rules require one value for every datum. |
| `numericValue` | `http://purl.obolibrary.org/obo/OBI_0001937` | `quantity [UO_0000021, UO_0000098]` | The value of a method parameter, a number with a unit. In the data, the coffee mass is 0.5 g and the water volume is 200 mL. |
| `usesColumn` | `https://example.org/caffeine-ontology#usesColumn` | `entity column` | The column that a performance evaluation uses. |
| `followsProtocol` | `https://example.org/caffeine-ontology#followsProtocol` | `entity protocol` | The protocol that a process follows. In the data, the extraction and the filtration follow the sample preparation protocol. |
| `hasParameter` | `https://example.org/caffeine-ontology#hasParameter` | `entity methodParameter` | A parameter of a protocol. In the data, the sample preparation protocol has two parameters. |
| `purpose` | `https://example.org/caffeine-ontology#purpose` | `string` | The purpose of a run, as plain text. In the data, the purposes are `"시료 분석"` (sample analysis), `"짧은 컬럼 분석"` (short-column analysis), and `"정밀도·정확도 평가"` (precision and accuracy evaluation). |
| `analyte` | `https://example.org/caffeine-ontology#analyte` | `string` | The analyte of a run, as plain text. Every run in the data has `"caffeine"`. |

### Rules

| Rule | Target | Meaning |
|---|---|---|
| `datum-value-required` | `datum` | Every datum states a `measurementValue`. A value, an `unknown` marker, or a void counts, and an `absent` marker does not. |
| `datum-single-value` | `datum` | A datum has at most one `measurementValue`. |
| `datum-about-required` | `datum` | Every datum states an `isAbout` value. |
| `concentration-nonnegative` | `concentration` | Every filled `measurementValue` of a concentration is at least 0. A value that is not a number fails. |
| `concentration-unit` | `concentration` | Every filled `measurementValue` of a concentration has the unit `UO_0000273`, milligrams per litre. |
| `concentration-provenance` | `concentration` | Some process that outputs a concentration has at least one `hasInput` value. The path follows `hasOutput` backwards and then `hasInput`. |
| `fraction-nonnegative` | `massFraction` | Every filled `measurementValue` of a mass fraction is at least 0. |
| `fraction-unit` | `massFraction` | Every filled `measurementValue` of a mass fraction has the unit `milligram_per_gram`. |
| `fraction-about-coffee` | `massFraction` | At least one `isAbout` value of a mass fraction is a `coffee` or a `decafCoffee`. |
| `decaf-limit` | `massFraction` | A mass fraction that is about a `decafCoffee` has every filled `measurementValue` below 1 `milligram_per_gram`. This rule does not check other mass fractions. |
| `parameter-value-required` | `methodParameter` | Every method parameter states a `numericValue`. |
| `parameter-single-value` | `methodParameter` | A method parameter has at most one `numericValue`. |

### Units

`measurementValue` accepts the first ten units, and `numericValue` accepts the last two. The schema gives a Lean name to five of them. The data uses `UO_0000273`, `UO_0000187`, `milligram_per_gram`, `UO_0000021`, and `UO_0000098`.

| Unit | IRI | Lean name | Use |
|---|---|---|---|
| `UO_0000273` | `http://purl.obolibrary.org/obo/UO_0000273` | `mgPerL` | Milligrams per litre. The concentrations and the limits in the data use it, and `concentration-unit` requires it. |
| `UO_0000031` | `http://purl.obolibrary.org/obo/UO_0000031` | none | Accepted by `measurementValue`. The data does not use it. |
| `UO_0000187` | `http://purl.obolibrary.org/obo/UO_0000187` | `percent` | Percent. The precisions and the accuracies in the data use it. |
| `UO_0000186` | `http://purl.obolibrary.org/obo/UO_0000186` | none | Accepted by `measurementValue`. The data does not use it. |
| `UO_0000101` | `http://purl.obolibrary.org/obo/UO_0000101` | none | Accepted by `measurementValue`. The data does not use it. |
| `UO_0000027` | `http://purl.obolibrary.org/obo/UO_0000027` | none | Accepted by `measurementValue`. The data does not use it. |
| `UO_0000018` | `http://purl.obolibrary.org/obo/UO_0000018` | none | Accepted by `measurementValue`. The data does not use it. |
| `UO_0000106` | `http://purl.obolibrary.org/obo/UO_0000106` | none | Accepted by `measurementValue`. The data does not use it. |
| `milligram_per_gram` | `https://example.org/caffeine-ontology#milligram_per_gram` | `mgPerG` | Milligrams per gram. The mass fractions in the data use it, and `fraction-unit` requires it. |
| `milliliter_per_minute` | `https://example.org/caffeine-ontology#milliliter_per_minute` | none | Accepted by `measurementValue`. The data does not use it. |
| `UO_0000021` | `http://purl.obolibrary.org/obo/UO_0000021` | `gram` | Grams. The coffee mass parameter uses it. |
| `UO_0000098` | `http://purl.obolibrary.org/obo/UO_0000098` | `milliliter` | Millilitres. The water volume parameter uses it. |

## Data files

| File | Format | Contents |
|---|---|---|
| `caffeine.ttl` | Turtle | The 42 entities of the analysis, with Korean labels. It reads as 236 quads. |
| `caffeine.jsonld` | JSON-LD 1.1 | The same quads as `caffeine.ttl`, with the prefixes in a local `@context` |
| `caffeine-invalid.ttl` | Turtle | Six entities. Three of them break eight rules in total. It reads as 24 quads. |

`caffeine.ttl` has the same current state as the Lean data `records` in `Caffeine.lean`, and statements with nine more predicates that the schema does not declare, such as `http://www.w3.org/2000/01/rdf-schema#comment` and `https://example.org/caffeine-ontology#sourceLocation`. `check` lists these predicates under `unknown vocabulary` and does not check them:

```text
$ lake exe caffeine check examples/caffeine/caffeine.ttl
read: 236 quads, 1 context (default)
checked: 42 entities in 1 context (default)
violations: 0
pending: 0
unknown vocabulary: 9
  context  iri                                                       used as    uses  first entity
  default  http://www.w3.org/2000/01/rdf-schema#comment              predicate  7     https://example.org/caffeine-kg/d_massfrac_decaf
  default  https://example.org/caffeine-ontology#dilutionFactor      predicate  1     https://example.org/caffeine-kg/dilution_regular
  default  https://example.org/caffeine-ontology#innerDiameter_mm    predicate  2     https://example.org/caffeine-kg/column_1
  default  https://example.org/caffeine-ontology#length_mm           predicate  2     https://example.org/caffeine-kg/column_1
  default  https://example.org/caffeine-ontology#numberOfInjections  predicate  1     https://example.org/caffeine-kg/acc_col1
  default  https://example.org/caffeine-ontology#partNumber          predicate  2     https://example.org/caffeine-kg/column_1
  default  https://example.org/caffeine-ontology#particleSize_um     predicate  2     https://example.org/caffeine-kg/column_1
  default  https://example.org/caffeine-ontology#sourceLocation      predicate  27    https://example.org/caffeine-kg/assay_decaf
  default  https://example.org/caffeine-ontology#stationaryPhase     predicate  2     https://example.org/caffeine-kg/column_1
```

### Situations in `caffeine.ttl`

| Entities | Situation |
|---|---|
| `ex:assay_regular`, `ex:assay_decaf` | The HPLC runs on the injection solutions of regular and decaf coffee. Each run has the solution and the caffeine in it as inputs, realizes an analyte role of that caffeine, and outputs a concentration. The regular concentration is 5.34 mg/L, and the decaf concentration is 2.3 mg/L. `classify` puts both runs in `caffeineAssay`. |
| `ex:fast_run_col3_a` | A short-column HPLC run at 0.43 mL/min on column 3. It has a label, a purpose, and an analyte, but no input or output, so it is not a `caffeineAssay`. |
| `ex:calc_regular`, `ex:d_massfrac_regular`, `ex:d_massfrac_decaf` | The mass fractions of regular coffee, 21.36 mg/g, and of decaf coffee, 0.92 mg/g. A calculation outputs the regular mass fraction from the regular concentration. The data has no calculation for the decaf mass fraction. Each mass fraction is about a 0.5 g coffee portion that derives from a commercial instant coffee. |
| `ex:extraction_regular`, `ex:filtration_regular`, `ex:dilution_regular` | The preparation of the regular injection solution. The extraction outputs an extract, the filtration outputs a filtrate, and a 1:10 dilution of the filtrate outputs the injection solution. The label of the decaf injection solution says that it is the undiluted filtrate, and the data has no preparation steps for it. |
| `ex:sample_prep_protocol`, `ex:p_coffee_mass`, `ex:p_water_volume` | The coffee sample preparation protocol. Its parameters are an instant coffee mass of 0.5 g and a water volume of 200 mL. |
| `ex:validation_col1`, `ex:validation_col2` | The method performance evaluations on column 1 and column 2. The detection limit and the quantification limit are 0.034 mg/L and 0.113 mg/L on column 1, and 0.015 mg/L and 0.051 mg/L on column 2. |
| `ex:acc_col1`, `ex:acc_col2` | The repeatability runs at 12 mg/L on column 1 and column 2. The precision and the accuracy are 0.14 % and 101.03 % on column 1, and 0.17 % and 100.26 % on column 2. |

### Situations in `caffeine-invalid.ttl`

| Entities | Situation |
|---|---|
| `ex2:assay_x` | An HPLC run with the output `ex2:d_conc_x` and no input. |
| `ex2:d_conc_x` | A concentration whose value is the string `"2.3"` with no unit. It fails `range(IAO_0000004)`, `unit(IAO_0000004)`, `concentration-nonnegative`, and `concentration-unit`. It also fails `concentration-provenance`, because the run that outputs it has no input. |
| `ex2:d_massfrac_x` | A mass fraction of 2.1 mg/g about the decaf coffee portion `ex2:decaf_portion_x`. It fails `decaf-limit`. |
| `ex2:d_massfrac_y` | A mass fraction of 2 % about the injection solution `ex2:solution_x`, which is not coffee. It fails `fraction-unit` and `fraction-about-coffee`. |
| `ex2:decaf_portion_x`, `ex2:solution_x` | The decaf coffee sample and the injection solution that the data above is about. |
