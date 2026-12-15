# Export SHACL

The `shacl` command writes a SHACL Core shapes file for each context of an ontology. With `--view`, it also writes the current state of the data as N-Triples. A Lean theorem shows that, on that rendered view, the shape of a rule finds a violation at a node exactly when `check` reports that rule for that entity.

The examples in this document assume `import Leanonia`, `import Library`, and `open Leanonia`. `Library` is the library of `examples/library/`.

| Name | Section | Defined in |
|---|---|---|
| `shacl` command, `Shacl.ShaclArgs` | [The `shacl` command](#the-shacl-command) | `Leanonia/Cli.lean` |
| `Shacl.shapesTurtle`, `Shacl.exportSchema`, `Shacl.exportRule`, `Shacl.NamedShape`, `Shacl.Shape` | [Shapes for each rule form](#shapes-for-each-rule-form) | `Leanonia/Shacl.lean` |
| `Shacl.render`, `Shacl.renderNTriples` | [Slot states in SHACL](#slot-states-in-shacl) | `Leanonia/Shacl.lean` |
| `Schema.shapeNamespace` | [Names and IRIs](#names-and-iris) | `Leanonia/Schema.lean` |
| `Shacl.problems`, `Shacl.dataProblems`, `Shacl.exportProblems` | [Refused rules and data](#refused-rules-and-data) | `Leanonia/Shacl.lean` |
| `Schema.problems` | [Refused rules and data](#refused-rules-and-data) | `Leanonia/Schema.lean` |
| `Shacl.Conforms`, `Shacl.Violates`, `Shacl.shacl_agreement`, `Shacl.shacl_agreement_schema` | [The model and the theorem](#the-model-and-the-theorem) | `Leanonia/ShaclAgree.lean` |

## The `shacl` command

```text
<exe> shacl <dir> [--view [<file> [--context <graph IRI>]]...]
```

| Argument | Effect |
|---|---|
| `<dir>` | The output directory. `shacl` creates it if it does not exist. |
| `--view` | Also write the rendered current state of each context. |
| `<file>` after `--view` | Read the data from these files, as `check` does. Without files, `--view` renders the Lean data in `App.data`. |
| `--context <graph IRI>` after a CSV file | Put the triples of that file into the named graph of an aspect, as in `check`. |

`shacl` writes these files, one of each kind per context, in the order of `Ontology.contexts`. The default context comes first, then the aspects in the order of `aspects`. The context name is the `name` of the context's schema.

| File | Content |
|---|---|
| `<dir>/<context>.shapes.ttl` | One named shape for each rule in `Schema.allRules` of that context, in that order |
| `<dir>/<context>.view.nt` | The current state of that context, with `--view` only |

For each file it writes, `shacl` prints one line. The path separator is the one of the operating system. This output is from Windows:

```text
$ lake exe library shacl out --view examples/library/library.ttl
wrote out\default.shapes.ttl
wrote out\default.view.nt
```

The output is deterministic. The order of shapes, prefixes, and triples depends only on the schema and the data. The view writer uses a hash map only to number blank nodes in order of first use (`_:b0`, `_:b1`, ...) and a hash set only to skip a line that it already wrote.

| Exit code | When |
|---|---|
| 0 | Every file was written. |
| 2 | A usage error. The message comes before the usage line. |
| 2 | An unknown `--context` graph, or a file that cannot be read or parsed. |
| 2 | A problem in the ontology, an action, or a query. Every command checks these first, as [commands.md](commands.md) describes. |
| 2 | `Shacl.problems` of a context is not empty, or a context name is not a file name. |
| 2 | With `--view`, `Shacl.dataProblems` of a context is not empty. |
| 2 | A write error. Files written before the error remain. |

For every exit code 2 except a write error, `shacl` writes no file. These are its usage errors:

| Arguments | Message |
|---|---|
| `shacl` | `shacl needs an output directory` |
| `shacl --view` | `shacl needs an output directory before --view` |
| `shacl out --json` | `unexpected --json; data files come after --view` |
| `shacl out --view --json` | `--json belongs to check` |
| `shacl out --view --strict-vocabulary` | `--strict-vocabulary belongs to check` |

To build the same text in Lean, use `Shacl.shapesTurtle O c` for a shapes file and `Shacl.renderNTriples (Shacl.render (d.view.get c) d.iri)` for a view file.

## Shapes for each rule form

`Shacl.exportSchema S` maps every rule of `Schema.allRules` to one `Shacl.NamedShape` with `Shacl.exportRule`. The derived rules `slot(p)`, `consistent(p)`, `range(p)`, and `unit(p)` come first, property by property, then the rules in `rules`. A named shape has four fields:

| Field | Value |
|---|---|
| `iri` | `shapeNamespace` followed by the rule name |
| `targets` | The target declarations of the rule |
| `body` | A `Shacl.Shape` built from the rule's path, test, and condition |
| `message` | The rule's `message`. A message that is not empty becomes `sh:message`. |

If the body is one count or one value constraint on a path, the shape is an `sh:PropertyShape`. Otherwise it is an `sh:NodeShape` with one top-level constraint. In both forms, a SHACL engine reports the named shape as `sh:sourceShape` of each result.

The target of a rule becomes these declarations:

| `Target` | SHACL |
|---|---|
| `.classes cs` | One `sh:targetClass` for each class in `cs` and for each subclass of it, from `parents` |
| `.subjectsOf p` | `sh:targetSubjectsOf p` |

The path of a rule becomes `sh:path`:

| `Path` | `sh:path` |
|---|---|
| `.prop p` | The IRI of `p` |
| `.inv p` | `[ sh:inversePath p ]` |
| `.seq a b` | `( a b )` |
| `.plus a` | `[ sh:oneOrMorePath a ]` |

In the next tables, Unknown is `[ sh:class hrdf:Unknown ]`, Absent is `[ sh:hasValue hrdf:Absent ]`, and Void is `[ sh:class hrdf:Void ]`. Filled is `sh:not` of the `sh:or` of all three. T is the shape of a value test.

| `Test` | Constraint on the values of the path |
|---|---|
| `.stated` | `sh:minCount 1` |
| `.minCount n` | `sh:qualifiedValueShape [ sh:not Absent ]` and `sh:qualifiedMinCount n` |
| `.maxCount n` | `sh:qualifiedValueShape [ sh:not (Absent or Void) ]` and `sh:qualifiedMaxCount n` |
| `.each t` | Every value conforms to `sh:or ( Unknown Absent Void T )` |
| `.minCountOf n t` | `sh:qualifiedValueShape` "not Absent, and Unknown or Void or T", and `sh:qualifiedMinCount n` |
| `.maxCountOf n t` | `sh:qualifiedValueShape` "Filled and T", and `sh:qualifiedMaxCount n` |
| `.consistent` | `sh:or` of two property shapes. One allows no Filled value, and the other allows no Unknown or Absent value. |

| `ValueTest` | Shape T |
|---|---|
| `.isA c` | `sh:class` of `c` or of any subclass of `c`, joined by `sh:or` when there are several |
| `.fits r` | The shape of the range `r`, in the next table |
| `.unitIn us` | Exactly one `qudt:unit`, and every `qudt:unit` in `sh:in ( us )` |
| `.atLeast k` | A comparison with `sh:minInclusive`, in the form that the bound `k` selects |
| `.atMost k` | A comparison with `sh:maxInclusive` |
| `.greaterThan k` | A comparison with `sh:minExclusive` |
| `.lessThan k` | A comparison with `sh:maxExclusive` |
| `.oneOf vs` | `sh:in ( vs )` |
| `.not t` | `sh:not` |
| `.and a b` | The constraints of both, in one node |
| `.or a b` | `sh:or` |

| `Range` | Shape |
|---|---|
| `.string` | `sh:datatype xsd:string` |
| `.text` | `sh:or` of `sh:datatype xsd:string` and `sh:datatype rdf:langString` |
| `.boolean`, `.integer`, `.decimal`, `.date` | `sh:datatype` and `sh:pattern` |
| `.quantity us` | A value node with exactly one `qudt:numericValue`, which is an integer, decimal, or double literal, and exactly one `qudt:unit`, which is an IRI or a blank node |
| `.entity c` | `sh:class` of `c` or of any subclass of `c` |
| `.anyEntity` | `sh:nodeKind sh:BlankNodeOrIRI`, and not a value node with `qudt:numericValue` or `qudt:unit` |

The unit check of a quantity property is the separate rule `unit(p)`. `sh:pattern` restricts each datatype to the lexical forms that the leanonia importer reads as values:

| Datatype | `sh:pattern` |
|---|---|
| `xsd:integer` | `^[+-]?[0-9]+$` |
| `xsd:decimal` | `^[+-]?([0-9]+(\.[0-9]*)?\|\.[0-9]+)$` |
| `xsd:double` | `^[+-]?([0-9]+(\.[0-9]*)?\|\.[0-9]+)([eE][+-]?0*([0-9]{1,3}\|1000))?$` |
| `xsd:boolean` | `^(true\|false\|1\|0)$` |
| `xsd:date` | `^-?([1-9][0-9]{4,}\|[0-9]{4})-[0-9]{2}-[0-9]{2}$` |

A comparison has one of these forms, selected by the bound `k`:

| Bound `k` | Shape |
|---|---|
| An integer or a decimal | An integer or decimal literal that passes the comparison, or a value node with at least one `qudt:numericValue` where every `qudt:numericValue` passes it |
| A quantity with unit u | A value node with exactly one `qudt:unit`, which is u, and at least one `qudt:numericValue`, where every `qudt:numericValue` passes the comparison |
| A valid date | `sh:datatype xsd:date` and the comparison |
| Any other literal | `sh:in ( )`, which no value passes |

A quantity in another unit fails the unit part and is not compared, as in `check`.

A rule with a condition `when` other than `.always` has the body `sh:or ( [ sh:not C ] B )`, where B is the shape of the test and C is the shape of the condition:

| `Condition` | Shape C |
|---|---|
| `.always` | No constraint |
| `.is c` | `sh:class` of `c` or of any subclass of `c` |
| `.some path t` | At least one Filled value along `path` that conforms to T (`sh:qualifiedMinCount 1`) |
| `.not c` | `sh:not` |
| `.and a b` | The constraints of both |
| `.or a b` | `sh:or` |

This is the shape of the library rule `loan-limit`, from `out/default.shapes.ttl` above. The rule is `.maxCount 2` on the path `.inv .borrower` with a message:

```text
shapes:loan-limit a sh:PropertyShape ;
  sh:targetClass lib:Member ;
  sh:message "a member may hold at most 2 loans" ;
  sh:path [ sh:inversePath lib:borrower ] ;
  sh:qualifiedValueShape [
    sh:not [
      sh:or (
        [ sh:hasValue hrdf:Absent ]
        [ sh:class hrdf:Void ]
      )
    ]
  ] ;
  sh:qualifiedMaxCount 2 .
```

## Slot states in SHACL

`Shacl.render g iri` turns the current state of one context into triples. `Shacl.renderNTriples` writes them as N-Triples. The view has three kinds of triples, in this order:

1. One `rdf:type` triple for each type that the data records. The view has no `rdfs:subClassOf` triples and no memberships that definitions derive.
2. One triple for each slot of each entity, in the order of the checker's index.
3. Triples that describe marker nodes and quantity nodes.

| Slot | Object of the slot triple | Description triples |
|---|---|---|
| A node | The IRI of the node | None |
| A literal | The literal, in canonical form | None |
| A quantity | A blank node | `qudt:numericValue` as `xsd:decimal`, and `qudt:unit` |
| Unknown | A blank node | `rdf:type hrdf:Unknown` |
| Absent | The IRI `hrdf:Absent` | None |
| Void, not yet filled by a committed event | A blank node | `rdf:type hrdf:Void` |

A blank node is named by its content. Slots with equal content, such as two unknown markers without an identifier, share one blank node, because `check` also compares slots by their content. A void that a committed event filled appears as its value. An entity that a committed event ended does not appear.

A quantity that the importer could not read as one value, such as one with two amounts, is a `Literal.rawQuantity`. The view writes its first amount and, when it has a unit, the same amount again in a second lexical form, such as `20` and `20.0`. The range shape then fails, as `check` fails the `range` rule. An entity that the data names with a blank node `_:x` appears as `<urn:leanonia:blank:x>`.

These lines are from the file `out/default.view.nt` that `lake exe plant shacl out --view` writes for the Lean data of `examples/plant/`. `anomaly_85` has an unknown vibration, and `anomaly_80` has an absent vibration:

```text
<http://example.org/plant/data#anomaly_85> <http://example.org/plant#vibration> _:b0 .
<http://example.org/plant/data#anomaly_80> <http://example.org/plant#vibration> <http://example.org/hrdf-core#Absent> .
_:b0 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/hrdf-core#Unknown> .
```

In the shapes, `sh:class hrdf:Unknown` matches an unknown marker, `sh:hasValue hrdf:Absent` matches an absent marker, and `sh:class hrdf:Void` matches a void. [schema.md](schema.md) lists how each test counts the four slot states. The shapes count them the same way.

## Names and IRIs

- The IRI of a shape is `shapeNamespace` followed by the rule name, such as `http://example.org/library/shapes#loan-limit`. `Schema.problems` already rejects duplicate rule names and rule names that are not IRI-safe.
- The shapes file declares the prefixes `sh`, `rdf`, `rdfs`, `xsd`, `hrdf`, and `qudt`, then `shapes` for `shapeNamespace`, then the prefixes of `Ontology.prefixes` that have other names.
- A prefixed name is used when the local name has only letters, digits, `_`, and `-`, and does not start with `-`. Otherwise the full IRI is written, such as `<http://example.org/library/shapes#slot(name)>`.
- Two contexts cannot share a `shapeNamespace`. `Ontology.problems` reports `duplicate shape namespace`.
- The context name is part of a file name, so it may contain only letters, digits, `_`, `-`, and `.`.
- `vocabulary`, `import`, and names that start with `void(` are reserved for rows of the check report. A rule cannot use them.
- The view uses `rdf:type`, `rdfs:subClassOf`, `qudt:numericValue`, and `qudt:unit` for its own triples, so no property may have these IRIs. For the same reason, no class may have the IRI `hrdf:Unknown` or `hrdf:Void`, and no entity may have the IRI `hrdf:Absent`.

## Refused rules and data

`shacl` refuses to export when SHACL Core cannot state the meaning of a rule, or when the view would not hold the values that `check` sees. `check` and the other commands accept these rules and data.

`Shacl.problems S` returns one message for each problem of a schema. `Shacl.exportProblems O` puts the context name and `: ` before each message and adds the file name check:

| Message | Cause |
|---|---|
| `property IRI <iri> is reserved by RDF, RDFS or QUDT` | A property has the IRI `rdf:type`, `rdfs:subClassOf`, `qudt:numericValue`, or `qudt:unit`. |
| `class IRI <iri> is reserved by H-RDF` | A class has the IRI `hrdf:Unknown` or `hrdf:Void`. |
| `rule <name>: an inverse step follows a step that may end at a marker; a SHACL path would continue from the marker` | The path of the rule, or a path in its condition, has an inverse step after a step that can end at a marker. |
| `rule <name>: oneOf lists a language-tagged string; SHACL engines compare language tags without case` | A `oneOf` in the test or the condition lists a `Literal.langString`. |
| `rule name <name> is reserved for report rows` | The rule is named `vocabulary`, `import`, or `void(...)`. |
| `context name <name> is not a file name` | The name has a character other than a letter, a digit, `_`, `-`, or `.`. |

A forward step can end at a marker node, and in the view an inverse step from a marker node reaches every entity that has the same marker. `check` stops a path at a marker. So `shacl` refuses these paths:

- `.seq a b`, where `a` can end with a forward step and `b` starts with an inverse step, such as `madeBy/^madeBy`.
- `.plus a`, where `a` can end with a forward step and starts with an inverse step.

This schema adds such a rule to the library schema:

```lean
def sharedBorrower : Schema :=
  { Library.schema with
    rules := [{ name := "shared-borrower", target := .classes [.loan],
                path := .seq (.prop .borrower) (.inv .borrower), test := .maxCount 3 }] }

#guard Shacl.problems sharedBorrower ==
  ["rule shared-borrower: an inverse step follows a step that may end at a marker; " ++
    "a SHACL path would continue from the marker"]
```

`Schema.problems` rejects one more rule form, for every command, because RDF writes a quantity as a value node that `sh:in` cannot list:

| Message | Cause |
|---|---|
| `rule <name>: oneOf lists a quantity, which RDF writes as a value node` | A `oneOf` in the test or the condition lists a quantity. |

With `--view`, `Shacl.dataProblems g iri` checks the data of each context. `shacl` puts the context name and `: ` before each message:

| Message | Cause |
|---|---|
| `two entities have the IRI <iri>` | Two node numbers of the dataset print as one IRI. |
| `an entity has the IRI http://example.org/hrdf-core#Absent` | The view writes the absent marker with this IRI. |
| `<entity>: Lean data writes <literal>, which a reader would read as another value` | Lean data holds a literal that a reader parses as a different value, such as `Literal.raw "7" xsd:integer` or a `Literal.date` that is not a valid date. |

Data that an importer read never has the last problem, because the importer already parsed every literal.

## The model and the theorem

`Leanonia/ShaclAgree.lean` defines the meaning of SHACL Core shapes on a `Shacl.DataGraph B`, a list of `Shacl.Triple B`. `B` is the type of blank nodes. The model covers only the constraints that the export writes.

| Name | Meaning |
|---|---|
| `Shacl.PathValue G path x y` | `y` is a value of the SHACL property path `path` from `x` in `G`. |
| `Shacl.SubClass G c d` | `d` is `c` or is reachable from `c` by `rdfs:subClassOf` triples in `G`. |
| `Shacl.InstanceOf G x c` | `x` has an `rdf:type` k in `G`, and `Shacl.SubClass G k c` holds. |
| `Shacl.Conforms G s x` | `x` conforms to the shape `s`. Counts are counts of distinct terms. |
| `Shacl.Focus G t x` | `x` is a focus node of the target declaration `t`. |
| `Shacl.Violates G s x` | `x` is a focus node of the named shape `s` and does not conform to its body. |
| `Shacl.Violation G shapes iri x` | A shape in `shapes` with the IRI `iri` violates at `x`. |

```lean
example {B : Type} (G : Shacl.DataGraph B) (s : Shacl.NamedShape) (x : Shacl.Term B) :
    Shacl.Violates G s x ↔ (∃ t ∈ s.targets, Shacl.Focus G t x) ∧ ¬ Shacl.Conforms G s.body x :=
  Iff.rfl
```

`Shacl.shacl_agreement` states that, on the view of context `c`, the exported shape of a rule `r` violates at a term `t` exactly when `t` is the IRI of an entity `e` and `check` reports `r` for `e`:

```lean
example {O : Ontology} (d : Dataset O) (c : Context O.Aspect)
    (hP : Schema.problems (O.schemaOf c) = []) (hX : Shacl.problems (O.schemaOf c) = [])
    (hD : Shacl.dataProblems (d.view.get c) d.iri = []) :
    ∀ r ∈ (O.schemaOf c).allRules, ∀ t,
      Shacl.Violates (Shacl.render (d.view.get c) d.iri) (Shacl.exportRule (O.schemaOf c) r) t ↔
        ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations :=
  Shacl.shacl_agreement d c hP hX hD
```

The theorem has three assumptions. The command checks each one before it writes a file, so the theorem holds for every pair of files that `shacl --view` writes:

| Assumption | Checked by |
|---|---|
| `hP : Schema.problems (O.schemaOf c) = []` | Every command, through `Ontology.problems` |
| `hX : Shacl.problems (O.schemaOf c) = []` | `shacl`, through `Shacl.exportProblems` |
| `hD : Shacl.dataProblems (d.view.get c) d.iri = []` | `shacl --view` |

For a schema and Lean data, you can check the same assumptions in Lean:

```lean
#guard Schema.problems Library.schema == []
#guard Shacl.problems Library.schema == []
#guard Shacl.dataProblems (Library.dataset.view.get .base) Library.dataset.iri == []
```

`Shacl.shacl_agreement_schema` states the same with shape IRIs. `Shacl.Violation` over all of `Shacl.exportSchema` holds at a shape IRI and a term exactly when some rule with that shape IRI has a `Finding.rule` row for that entity.

The theorem covers `Finding.rule` rows only. The export has no shape for the other rows of a check report:

- bindings between aspects
- pending voids
- event findings: `void(p)`, `fill-conflict`, `fill-type`, and `status-conflict`
- vocabulary of another aspect in an aspect graph, and unknown vocabulary
- memberships derived by definitions. Rules apply to the classes that the data records, as `sh:targetClass` does.

The theorem is about the model, not about a SHACL engine. The evaluation harness (`ac-08`) runs pySHACL on the views of the three examples and of the cases in `evals/cases/shacl/`, and compares its results with `check`.

## Running pySHACL

To get the same violations from pySHACL as from `check`:

- Validate the `<context>.view.nt` file that `shacl <dir> --view` writes, not your input file.
- Pass `inference="none"`.
- Set `rdflib.NORMALIZE_LITERALS = False` before you parse each file. pySHACL 0.40.2 sets it back to `True` when `validate` returns.

This script uses rdflib 7.6.0 and pySHACL 0.40.2, the versions in `tools/requirements.txt`. Run it in the folder that holds `out/` from the first example:

```python
import pyshacl
import rdflib


def load(path, rdf_format):
    rdflib.NORMALIZE_LITERALS = False
    return rdflib.Graph().parse(path, format=rdf_format)


shapes = load("out/default.shapes.ttl", "turtle")
data = load("out/default.view.nt", "nt")
conforms, report, text = pyshacl.validate(data, shacl_graph=shapes, inference="none")
print(conforms)
```

```text
True
```

`check` reports no violation for the same file. In the report graph, `sh:sourceShape` of each result is a named shape, and the rule name is its IRI after `shapeNamespace`. A focus node `<urn:leanonia:blank:x>` is the entity `_:x` of the input.

If you validate your input file in place of the rendered view, pySHACL differs from `check` in these cases:

| Case | Input file | Rendered view |
|---|---|---|
| A committed event ended an entity, such as a returned loan | pySHACL still checks the ended entity | Same as `check` |
| `sh:in` compares terms, so `"007"`, `"1"`, and `"05.34"` differ from 7, true, and 5.34 | Extra violations | Same as `check` |
| Two blank-node unknown markers in one slot | pySHACL counts two values | Same as `check` |
| `"INF"`, `"1e5"`, `" 2.5"` as amounts | rdflib normalization removes some violations | Same as `check` with normalization off |
| A void node that has facts of its own | A path passes through the void | Same as `check` |
| Time zones, exponents, and spaces in literals | rdflib normalization removes violations | Same as `check` with normalization off |
| Dates with a year outside 1 to 9999 | Extra violations | Extra violations |
| `xsd:double` values such as `100.0000000000000001` | Rounded by rdflib | Same as `check` |
| Language tags that differ in case | rdflib ignores the case | rdflib ignores the case |
| `rdfs:subClassOf` triples in the data | They widen `sh:targetClass` and `sh:class` | Same as `check` |

To avoid these differences, validate the `--view` output, turn literal normalization off, and keep `rdfs:subClassOf` out of the data graph. Avoid dates outside the years 1 to 9999 and `oneOf` lists of language-tagged strings.

Section 19.1 of `docs/design/m8-shacl-export.md`, in Korean, has the data and the measured results of each case.
