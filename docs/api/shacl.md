# Export SHACL

The `shacl` command writes a SHACL Core shapes file for each context of an ontology. With `--view`, it also writes the current state of the data as N-Triples. A Lean theorem shows that, on that rendered view, the shape of a rule finds a violation at a node exactly when `check` reports that rule for that entity.

The examples in this document assume `import Leanonia`, `import Library`, and `open Leanonia`. `Library` is the library of `examples/library/`.

| Name | Section | Defined in |
|---|---|---|
| `shacl` command, `Shacl.ShaclArgs` | [The `shacl` command](#the-shacl-command) | `Leanonia/Cli.lean` |
| `Shacl.shapesTurtle`, `Shacl.exportSchema`, `Shacl.exportRule`, `Shacl.NamedShape`, `Shacl.Shape` | [Shapes for each rule form](#shapes-for-each-rule-form) | `Leanonia/Shacl.lean` |
| `Shacl.render`, `Shacl.renderNTriples` | [Slot states in SHACL](#slot-states-in-shacl) | `Leanonia/Shacl.lean` |
| `Schema.shapeNamespace` | [Names and IRIs](#names-and-iris) | `Leanonia/Schema.lean` |
| `Shacl.problems`, `Shacl.dataProblems`, `Shacl.exportProblems`, `Shacl.nestedFoci` | [Refused rules and data](#refused-rules-and-data) | `Leanonia/Shacl.lean` |
| `Schema.problems` | [Refused rules and data](#refused-rules-and-data) | `Leanonia/Schema.lean` |
| `Shacl.Conforms`, `Shacl.Violates`, `Shacl.SchemaOk`, `Shacl.DataOk`, `Shacl.Nested` | [The model and the theorem](#the-model-and-the-theorem) | `Leanonia/ShaclModel.lean` |
| `Shacl.shacl_agreement`, `Shacl.shacl_agreement_schema` | [The model and the theorem](#the-model-and-the-theorem) | `Leanonia/ShaclAgree.lean` |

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
| `.objectsOf p` | `sh:targetObjectsOf p`. The body becomes `sh:or` of `[ sh:not [ sh:nodeKind sh:IRI ] ]`, Absent, and the shape of the rule. |

`sh:targetObjectsOf` also selects literals, value nodes, and marker nodes. The first two members of the `sh:or` pass every focus node that is not an entity, so a violation is found only at an entity, as `check` finds it. pySHACL also evaluates the last member at such a focus node, so `shacl` refuses some order comparisons on this target (see [Refused rules and data](#refused-rules-and-data)).

The path of a rule becomes `sh:path`:

| `Path` | `sh:path` |
|---|---|
| `.prop p` | The IRI of `p` |
| `.inv p` | `[ sh:inversePath p ]` |
| `.seq a b` | `( a b )` |
| `.alternative a b` | `[ sh:alternativePath ( a b ) ]` |
| `.plus a` | `[ sh:oneOrMorePath a ]` |
| `.zeroOrMore a` | `[ sh:zeroOrMorePath a ]` |

In the next tables, Unknown is `[ sh:class hrdf:Unknown ]`, Absent is `[ sh:hasValue hrdf:Absent ]`, and Void is `[ sh:class hrdf:Void ]`. Filled is `sh:not` of the `sh:or` of all three. T is the shape of a value test, in the reading of the test. In `.maxCountOf n t`, T is in the other reading, because the count is of the values that pass. The reading changes T only when the value test has a nested shape.

The body of a rule is the shape of its test in the `Holds` reading. `.not t` becomes `sh:not` of the shape of `t` in the `Settled` reading, so each test has a shape for both readings (see [Holds and Settled](schema.md#holds-and-settled)):

| `Test` | Shape for `Holds` | Shape for `Settled` |
|---|---|---|
| `.stated` | `sh:minCount 1` | The same |
| `.minCount n` | `sh:qualifiedValueShape [ sh:not Absent ]` and `sh:qualifiedMinCount n` | `sh:qualifiedValueShape [ sh:not (Absent or Void) ]` and `sh:qualifiedMinCount n` |
| `.maxCount n` | `sh:qualifiedValueShape [ sh:not (Absent or Void) ]` and `sh:qualifiedMaxCount n` | `sh:qualifiedValueShape [ sh:not Absent ]` and `sh:qualifiedMaxCount n` |
| `.each t` | Every value conforms to `sh:or ( Unknown Absent Void T )` | Every value conforms to `sh:or ( Unknown Absent (Filled and T) )` |
| `.minCountOf n t` | `sh:qualifiedValueShape` "not Absent, and Unknown or Void or T", and `sh:qualifiedMinCount n` | `sh:qualifiedValueShape` "Unknown, or Filled and T", and `sh:qualifiedMinCount n` |
| `.maxCountOf n t` | `sh:qualifiedValueShape` "Filled and T", and `sh:qualifiedMaxCount n` | `sh:qualifiedValueShape` "Void, or Filled and T", and `sh:qualifiedMaxCount n` |
| `.consistent` | `sh:or` of two property shapes. One allows no Filled value, and the other allows no Unknown or Absent value. | The first property shape allows no value other than Unknown or Absent |
| `.equals p` | `sh:or` of "no Filled value on the path and none on `p`" and `sh:equals p` | The same, and no Void on the path or on `p` |
| `.disjoint p` | `sh:or` of "no Filled value on the path", "no Filled value on `p`", and `sh:disjoint p` | The same, and no Void on the path or on `p` |
| `.lessThan p` | `sh:or` of "no Filled value on the path", "no Filled value on `p`", and "same kind, and `sh:lessThan p`" | The same, and no Void on the path or on `p` |
| `.lessThanOrEquals p` | As `.lessThan p`, with `sh:lessThanOrEquals p` | The same, and no Void on the path or on `p` |
| `.not t` | `sh:not` of the shape of `t` for `Settled` | `sh:not` of the shape of `t` for `Holds` |

"No Filled value" is a `sh:qualifiedValueShape` Filled with `sh:qualifiedMaxCount 0`, and "no Void" is the same with Void. "Same kind" is `sh:or` of four node shapes. In each one, every value of the path and of `p` has one kind: an integer or decimal literal, an `xsd:date` literal, an `xsd:dateTime` literal with a time zone, or one without a time zone. pySHACL 0.40.2 orders pairs of strings, of IRIs, and of a date with a date-time, so the export needs this guard to match `check`. `sh:equals` and `sh:disjoint` compare the value nodes, including marker nodes. The first members of the `sh:or` cover an entity whose side has markers only.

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
| `.minLength n` | `sh:minLength n` |
| `.maxLength n` | `sh:maxLength n` |
| `.pattern allowed min max` | `sh:pattern "^[<intervals>]{min,max}$"` and `sh:not [ sh:pattern "\n$" ]`. Without `max`, the count is `{min,}`. |
| `.not t` | `sh:not` of the shape of `t` in the other reading |
| `.and a b` | The constraints of both, in one node, or `sh:and ( [ a ] [ b ] )` when both sides write the same predicate |
| `.or a b` | `sh:or` |
| `.property path t` | `sh:node` of the shape of the test `t` from the table above, with `sh:path` of `path`, in the same reading. A count test, `.stated`, `.each`, `.minCountOf`, and `.maxCountOf` give a node shape with one `sh:property`. `.consistent` and the pair comparisons give a node shape with their `sh:or`, and `.not` gives a node shape with `sh:not` |

pySHACL does not load a shape that has two values of `sh:datatype` or of `sh:minLength`. So when both sides of `.and a b` write the same predicate, other than `sh:property`, `sh:class`, `sh:hasValue`, `sh:not`, `sh:and`, and `sh:or`, the export writes each side as its own shape inside `sh:and`. A rule `two-min` with the test `.each (.and (.minLength 2) (.minLength 3))` on the property `code` gets this shape:

```text
shapes:two-min a sh:PropertyShape ;
  sh:targetClass voc:Item ;
  sh:path voc:code ;
  sh:or (
    [ sh:class hrdf:Unknown ]
    [ sh:hasValue hrdf:Absent ]
    [ sh:class hrdf:Void ]
    [
      sh:and (
        [ sh:minLength 2 ]
        [ sh:minLength 3 ]
      )
    ]
  ) .
```


A nested shape sits inside the `sh:or` of `each`, or inside the `sh:qualifiedValueShape` of `minCountOf` and `maxCountOf`. So a SHACL engine reports each result for the named shape of the rule, and never for a nested shape. The rule `equipment-labelled` of [checker.md](checker.md#the-table-report) gets this shape:

```text
shapes:equipment-labelled a sh:PropertyShape ;
  sh:targetClass fac:Anomaly ;
  sh:path fac:onEquipment ;
  sh:or (
    [ sh:class hrdf:Unknown ]
    [ sh:hasValue hrdf:Absent ]
    [ sh:class hrdf:Void ]
    [
      sh:node [
        sh:property [
          sh:path fac:label ;
          sh:qualifiedValueShape [ sh:not [ sh:hasValue hrdf:Absent ] ] ;
          sh:qualifiedMinCount 1
        ]
      ]
    ]
  ) .
```

`sh:node` can have several values in one node, and SHACL requires each of them. So `.and` of two nested shapes, such as `ValueTest.node` with two pairs, writes two `sh:node` values in one node. A rule `one-label` with the test `.each (.node [(.prop .label, .minCount 1), (.prop .label, .maxCount 1)])` on the path `.prop .onEquipment` gets this shape:

```text
shapes:one-label a sh:PropertyShape ;
  sh:targetClass fac:Anomaly ;
  sh:path fac:onEquipment ;
  sh:or (
    [ sh:class hrdf:Unknown ]
    [ sh:hasValue hrdf:Absent ]
    [ sh:class hrdf:Void ]
    [
      sh:node [
        sh:property [
          sh:path fac:label ;
          sh:qualifiedValueShape [ sh:not [ sh:hasValue hrdf:Absent ] ] ;
          sh:qualifiedMinCount 1
        ]
      ] ;
      sh:node [
        sh:property [
          sh:path fac:label ;
          sh:qualifiedValueShape [
            sh:not [
              sh:or (
                [ sh:hasValue hrdf:Absent ]
                [ sh:class hrdf:Void ]
              )
            ]
          ] ;
          sh:qualifiedMaxCount 1
        ]
      ]
    ]
  ) .
```

| `Range` | Shape |
|---|---|
| `.string` | `sh:datatype xsd:string` |
| `.text` | `sh:or` of `sh:datatype xsd:string` and `sh:datatype rdf:langString` |
| `.langString` | `sh:datatype rdf:langString` |
| `.boolean`, `.integer`, `.decimal`, `.date` | `sh:datatype` and `sh:pattern` |
| `.dateTime` | `sh:or` of two shapes, each with `sh:datatype xsd:dateTime`: one with the pattern for a time zone, one with the pattern without |
| `.dateTimeStamp` | `sh:datatype xsd:dateTime` and the pattern for a time zone |
| `.datatypes ds` | `sh:or` of the shapes of the datatypes in `ds`, or that shape alone for one datatype |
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
| `xsd:dateTime` with a time zone | `^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(\.[0-9]+)?(Z\|[+-](0[0-9]\|1[0-3]):[0-5][0-9]\|[+-]14:00)$` |
| `xsd:dateTime` without a time zone | `^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(\.[0-9]+)?$` |

The view writes every date-time in UTC with `Z`, or without a time zone, and always with the datatype `xsd:dateTime` (see [data.md](data.md#date-times)). pySHACL does not check the lexical form of `xsd:dateTimeStamp` and compares such literals by their text, so the export never uses that datatype.

In the character class of `sh:pattern`, `\`, `[`, `]`, `^`, and `-` have a backslash before them. The second constraint, `sh:not [ sh:pattern "\n$" ]`, is there because `$` in a Python regular expression also matches before a final line break.

A comparison has one of these forms, selected by the bound `k`:

| Bound `k` | Shape |
|---|---|
| An integer or a decimal | An integer or decimal literal that passes the comparison, or a value node with at least one `qudt:numericValue` where every `qudt:numericValue` passes it |
| A quantity with unit u | A value node with exactly one `qudt:unit`, which is u, and at least one `qudt:numericValue`, where every `qudt:numericValue` passes the comparison |
| A valid date | `sh:datatype xsd:date` and the comparison |
| A valid date-time | `sh:datatype xsd:dateTime` with the pattern of its kind, with or without a time zone, and the comparison. The bound is written in the form of the view. |
| Any other literal | `sh:in ( )`, which no value passes |

A quantity in another unit fails the unit part and is not compared, as in `check`.

A rule with a condition `when` other than `.always` has the body `sh:or ( [ sh:not C ] B )`, where B is the shape of the test and C is the shape of the condition in the `Settled` reading:

| `Condition` | Shape C |
|---|---|
| `.always` | No constraint |
| `.is c` | `sh:class` of `c` or of any subclass of `c` |
| `.some path t` | At least one Filled value along `path` that conforms to T, in the reading of the condition (`sh:qualifiedMinCount 1`) |
| `.not c` | `sh:not` of the shape of `c` in the other reading |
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

`Shacl.shapesTurtle Batch.ontology .base` writes these shapes for four rules of the `Batch` schema in [checker.md](checker.md#the-table-report). `approver-not-operator` is `.disjoint .approver`, `code-format` is a `pattern`, `no-hold` is `.not (.minCount 1)`, and `signed` has an `alternative` path:

```text
shapes:approver-not-operator a sh:NodeShape ;
  sh:targetClass bt:Batch ;
  sh:or (
    [
      sh:property [
        sh:path bt:operator ;
        sh:qualifiedValueShape [
          sh:not [
            sh:or (
              [ sh:class hrdf:Unknown ]
              [ sh:hasValue hrdf:Absent ]
              [ sh:class hrdf:Void ]
            )
          ]
        ] ;
        sh:qualifiedMaxCount 0
      ]
    ]
    [
      sh:property [
        sh:path bt:approver ;
        sh:qualifiedValueShape [
          sh:not [
            sh:or (
              [ sh:class hrdf:Unknown ]
              [ sh:hasValue hrdf:Absent ]
              [ sh:class hrdf:Void ]
            )
          ]
        ] ;
        sh:qualifiedMaxCount 0
      ]
    ]
    [
      sh:property [
        sh:path bt:operator ;
        sh:disjoint bt:approver
      ]
    ]
  ) .

shapes:code-format a sh:PropertyShape ;
  sh:targetClass bt:Batch ;
  sh:path bt:code ;
  sh:or (
    [ sh:class hrdf:Unknown ]
    [ sh:hasValue hrdf:Absent ]
    [ sh:class hrdf:Void ]
    [
      sh:pattern "^[A-Z0-9\\-]{4,12}$" ;
      sh:not [ sh:pattern "\n$" ]
    ]
  ) .

shapes:no-hold a sh:NodeShape ;
  sh:targetClass bt:Batch ;
  sh:not [
    sh:property [
      sh:path bt:hold ;
      sh:qualifiedValueShape [
        sh:not [
          sh:or (
            [ sh:hasValue hrdf:Absent ]
            [ sh:class hrdf:Void ]
          )
        ]
      ] ;
      sh:qualifiedMinCount 1
    ]
  ] .

shapes:signed a sh:PropertyShape ;
  sh:targetClass bt:Batch ;
  sh:path [ sh:alternativePath ( bt:operator bt:approver ) ] ;
  sh:qualifiedValueShape [ sh:not [ sh:hasValue hrdf:Absent ] ] ;
  sh:qualifiedMinCount 1 .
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
| `rule <name>: an inverse step follows a step that may end at a marker; a SHACL path would continue from the marker` | The path of the rule, a path in its condition, or the path of a nested shape has an inverse step after a step that can end at a marker. |
| `rule <name>: the path of a nested shape may start with an inverse step; SHACL engines also evaluate a nested shape at a marker and would continue from the marker` | The path of a nested shape, in the test or in the condition, can start with an inverse step. |
| `rule <name>: oneOf lists a language-tagged string; SHACL engines compare language tags without case` | A `oneOf` in the test or the condition lists a `Literal.langString`. |
| `rule name <name> is reserved for report rows` | The rule is named `vocabulary`, `import`, or `void(...)`. |
| `rule <name>: a pattern lists no characters; SHACL engines reject an empty set` | A `pattern` in the test, the condition, or a nested shape has an empty list of intervals. |
| `rule <name>: a pattern has an interval that starts after it ends; SHACL engines reject it` | A `pattern` has an interval `(lo, hi)` with `hi < lo`. |
| `rule <name>: a pattern allows a control character; SHACL engines differ on a line break at the end of a value` | A `pattern` has an interval that starts below U+0020 or contains U+007F. |
| `rule <name>: a pattern allows at most <max> characters but at least <min>; SHACL engines reject it` | A `pattern` has `max` equal to `some m` with `m < min`. |
| `rule <name>: a pattern repeats more than 2147483647 times; SHACL engines reject it` | A `pattern` has a `max` above 2147483647, or no `max` and a `min` above 2147483647. When `max` is also below `min`, only the message above appears. |
| `rule <name>: minLength is 0; SHACL engines differ on a blank node` | A value test in the test, the condition, or a nested shape is `minLength 0`, also inside `not`, `and`, or `or`. |
| `rule <name>: an order comparison on the objects of a property follows a path that may stay at the object or start with an inverse step; SHACL engines stop on a blank node in an order comparison` | The target is `.objectsOf p`, and a path that can pass zero steps or can start with an inverse step leads to `lessThan`, `lessThanOrEquals`, or `not` of one. The path is the path of the rule, and the comparison is the test or the test of a nested shape in it. Or the path is the path of a `some` in the condition, and the comparison is in its nested shape. |
| `rule <name>: an order comparison in a nested shape follows a path that may stay at the value; SHACL engines also evaluate a nested shape at a marker and stop on a blank node in an order comparison` | A nested shape, in the test or the condition, has a path that can pass zero steps and the test `lessThan`, `lessThanOrEquals`, or `not` of one. |
| `rule <name>: the SHACL shape nests shapes <n> levels deep; pySHACL stops at 15 levels by default` | The named shape of the rule nests shapes 15 levels deep or more, as pySHACL counts them. |
| `context name <name> is not a file name` | The name has a character other than a letter, a digit, `_`, `-`, or `.`. |

A forward step can end at a marker node, and in the view an inverse step from a marker node reaches every entity that has the same marker. `check` stops a path at a marker. So `shacl` refuses a path in which an inverse step can follow a step that ends at a marker:

- `.seq a b`, where `a` can end with a forward step and `b` can start with an inverse step, such as `madeBy/^madeBy`. `a` can also end at a marker through a nullable last part, as in `.seq (.prop p) (.zeroOrMore q)`.
- `.plus a` or `.zeroOrMore a`, where `a` can end with a forward step and can start with an inverse step.

A path can start with an inverse step when its first step can be `.inv`. This includes either side of an `.alternative`, and the step after a nullable first part of a `.seq`.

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

The agreement theorem holds for the last two rule forms too. `shacl` refuses them because pySHACL 0.40.2 gives another result:

- SHACL counts every blank node as a violation of `sh:minLength`, and `check` finds that a quantity fails every length test. pySHACL passes a blank node when the length is 0.
- `sh:targetObjectsOf` also selects marker nodes and value nodes, which are blank nodes, and pySHACL runs the comparison at them although the guard passes them. A path that can pass zero steps reaches the focus node itself, and a path that starts with an inverse step leaves it for the rest of the graph. When the comparison meets a blank node, pySHACL stops. A path that starts with a forward step reaches no value from a marker node or a value node.

The theorem also holds for a nested shape whose path starts with an inverse step. `shacl` refuses it because pySHACL can stop on it or give another result. A nested shape is an `sh:or` member after Unknown, Absent, and Void, and pySHACL evaluates every member of an `sh:or`. So it also evaluates a nested shape at a marker node. An inverse step from a marker node reaches every entity that has the same marker, which `check` never reaches, and pySHACL stops when an order comparison there meets a blank node. From a literal, an inverse step reaches the entities that have the literal, and rdflib compares language tags without case. A path that starts with a forward step and cannot pass zero steps reaches nothing from a marker node or a literal. To follow a property backwards, start the rule at the other end, as `item-one-loan` follows `.inv .item` from an item. This rule follows `item` backwards inside a nested shape:

```lean
def busyItem : Schema :=
  { Library.schema with
    rules := [{ name := "busy-item", target := .classes [.loan], path := .prop .item,
                test := .each (.property (.inv .item) (.maxCount 3)) }] }

#guard Shacl.problems busyItem ==
  ["rule busy-item: the path of a nested shape may start with an inverse step; " ++
    "SHACL engines also evaluate a nested shape at a marker and would continue from the marker"]
```

The theorem also holds for the next two rule forms, and `shacl` refuses them because pySHACL stops on them. A path that can pass zero steps, such as `(part)*`, reaches the node where the nested shape starts. At a marker node, an order comparison along such a path meets the blank node of the marker, and pySHACL stops. So `shacl` refuses `lessThan` and `lessThanOrEquals` in a nested shape along such a path. It exports `equals` and `disjoint` along the same path, and an order comparison along `(part)+`. On an `objectsOf` target, the path of the rule can start at a marker node or a value node too. So `shacl` also refuses an order comparison in a nested shape when the path of the rule can pass zero steps or start with an inverse step.

pySHACL 0.40.2 stops validation when shapes nest 15 levels deep, the default of its option `max_validation_depth`. `shacl` counts the levels of the named shape of each rule as pySHACL does. Each shape that the shapes file writes inside another shape adds one level, such as a member of `sh:or` or `sh:and`, the shape of `sh:not`, `sh:node`, or `sh:qualifiedValueShape`, and a property shape inside a node shape. `shacl` refuses a rule at 15 levels or more. `check` has no such limit. This rule has five nested shapes in a chain:

```lean
{ name := "five-deep", target := .classes [.device], path := .prop .part,
  test := .each (.property (.prop .part) (.each (.property (.prop .part)
    (.each (.property (.prop .part) (.each (.property (.prop .part)
      (.each (.property (.prop .label) (.minCount 1)))))))))) }
```

`shacl` prints this line for it and exits with code 2:

```text
default: rule five-deep: the SHACL shape nests shapes 17 levels deep; pySHACL stops at 15 levels by default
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
| `an entity has the IRI <iri>, which the view reserves for blank nodes` | The IRI of an entity starts with `urn:leanonia:blank:`. The view writes an entity named `_:x` as `urn:leanonia:blank:x`, so the file could give two entities one IRI. |
| `<entity>: Lean data writes <literal>, which a reader would read as another value` | Lean data holds a literal that a reader parses as a different value, such as `Literal.raw "7" xsd:integer`, or a `Literal.date` or `Literal.dateTime` that is not valid. |
| `<entity>: <literal> is outside the years 0001 to 9999 in UTC; Lean data does not read it as a date-time, but SHACL engines do` | A value is a raw `xsd:dateTime` literal whose form is right but whose instant in UTC is outside the years 0001 to 9999 (see [data.md](data.md#date-times)). |
| `rule <name>: <value> has a value next to a mark or a void on one side; SHACL compares every value node` | The test of the rule, or of a nested shape, is a pair comparison or `not` of one, and the path or the property `p` reaches both a filled value and a marker or a void from the value. |
| `rule <name>: <value> has a language tag with capital letters; SHACL engines compare language tags without case` | The test is `equals` or `disjoint`, or `not` of one, and a value on either side is a language-tagged string whose tag has a capital letter. |
| `rule <name>: <value> has an unknown, void or quantity value, which RDF writes as a blank node; SHACL engines stop on a blank node in an order comparison` | The test is `lessThan` or `lessThanOrEquals`, or `not` of one, and either side reaches an `unknown` marker, a void, or a quantity. |
| `rule <name>: <value> has the value <iri>, which the view writes as an urn:leanonia:blank: IRI; SHACL engines would measure that IRI instead` | The test of the rule or of a nested shape, or a `some` in the condition, has `minLength`, `maxLength`, or `pattern`, and its path reaches an entity whose IRI starts with `_:`. |
| `<entity>: <property IRI> has <literal> and <literal>, which differ only in the case of the language tag; RDF counts them as one value` | An entity has two values of one property with the same text and language tags that differ only in case, such as `"hello"@en-US` and `"hello"@en-us`. `check` counts two values. This check covers every property of every entity, also a property that no rule tests. |

Data that an importer read never has the problem `Lean data writes <literal>`, because the importer already parsed every literal. The comparison and length problems are checked for each rule at each place where its test applies. `Shacl.nestedFoci` lists these places: the target entities with the test of the rule, and each filled value at which a nested shape starts, in the test or in the condition, with the test of that nested shape. `<value>` in the message is the IRI of the entity, or the literal in N-Quads form, at which the test applies. In this data, `batch_4` of the `Batch` schema ([checker.md](checker.md#the-table-report)) has an `unknown` finish time and an approver that is both `lee` and `absent`:

```text
rule finish-after-start: http://example.org/batch/data#batch_4 has an unknown, void or quantity value, which RDF writes as a blank node; SHACL engines stop on a blank node in an order comparison
rule approver-not-operator: http://example.org/batch/data#batch_4 has a value next to a mark or a void on one side; SHACL compares every value node
```

## The model and the theorem

`Leanonia/ShaclModel.lean` defines the meaning of SHACL Core shapes on a `Shacl.DataGraph B`, a list of `Shacl.Triple B`. `B` is the type of blank nodes. The model covers only the constraints that the export writes.

| Name | Meaning |
|---|---|
| `Shacl.PathValue G path x y` | `y` is a value of the SHACL property path `path` from `x` in `G`. |
| `Shacl.SubClass G c d` | `d` is `c` or is reachable from `c` by `rdfs:subClassOf` triples in `G`. |
| `Shacl.InstanceOf G x c` | `x` has an `rdf:type` k in `G`, and `Shacl.SubClass G k c` holds. |
| `Shacl.Conforms G s x` | `x` conforms to the shape `s`. Counts are counts of distinct terms. |
| `Shacl.Focus G t x` | `x` is a focus node of the target declaration `t`. |
| `Shacl.Violates G s x` | `x` is a focus node of the named shape `s` and does not conform to its body. |
| `Shacl.Violation G shapes iri x` | A shape in `shapes` with the IRI `iri` violates at `x`. |

A nested shape is `Shacl.Shape.node s`, and a term conforms to it exactly when it conforms to `s`, as `sh:node` states.

```lean
example {B : Type} (G : Shacl.DataGraph B) (s : Shacl.NamedShape) (x : Shacl.Term B) :
    Shacl.Violates G s x ↔ (∃ t ∈ s.targets, Shacl.Focus G t x) ∧ ¬ Shacl.Conforms G s.body x :=
  Iff.rfl
```

`Leanonia/ShaclAgree.lean` proves `Shacl.shacl_agreement` and `Shacl.shacl_agreement_schema`. `Shacl.shacl_agreement` states that, on the view of context `c`, the exported shape of a rule `r` violates at a term `t` exactly when `t` is the IRI of an entity `e` and `check` reports `r` for `e`:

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

`Leanonia/ShaclAgree.lean` derives the theorem from `Shacl.rule_agree`. Its assumptions are two structures of `Leanonia/ShaclModel.lean`, `Shacl.SchemaOk S` and `Shacl.DataOk g iri`:

```lean
example {S : Schema} {g : Graph S} {iri : NodeId → IRI} (hS : Shacl.SchemaOk S)
    (hD : Shacl.DataOk g iri) (r : Rule S.Class S.Property) (hr : r ∈ S.allRules)
    (t : Shacl.Term Shacl.Blank) :
    Shacl.Violates (Shacl.render g iri) (Shacl.exportRule S r) t ↔
      ∃ e, t = .node (.iri (iri e)) ∧ g.Targets r.target e ∧ ¬ g.Holds iri r e :=
  Shacl.rule_agree hS hD r hr t
```

| Field of `Shacl.DataOk g iri` | Meaning |
|---|---|
| `unique` | Two nodes of the graph with the same IRI are the same node. A node of the graph is an entity or a filled value (`Shacl.HasNode`). |
| `not_absent` | No node of the graph has the IRI `hrdf:Absent`. |
| `compared` | `Shacl.ComparedOk g`. At each place where a pair comparison applies, each side reaches either only filled values or no filled value (`Shacl.Unmixed`), and no cell that `PairOp.refuses` names. A place is a target entity with the test of the rule, or a value at which a nested shape applies (`Shacl.Nested`). |
| `years` | No filled literal is a raw `xsd:dateTime` outside the years 0001 to 9999 (`Shacl.outsideYears`). |
| `measured` | `Shacl.MeasuredOk g iri`. At each place of `Shacl.Nested` whose test has a length or `pattern` test, and for each `some` with such a test in the condition, no entity that the path reaches has an IRI that starts with `_:` (`Shacl.Named`). |

The fields of `Shacl.SchemaOk S` state that class IRIs and property IRIs are distinct, that no IRI is reserved, that every path of a rule is exportable, also in its condition and its nested shapes, and that no `oneOf` lists a quantity. The `values` field carries the last one.

The checks of the command imply both structures. `Shacl.SchemaOk.of_problems` and `Shacl.DataOk.of_dataProblems` (`Leanonia/ShaclAgree.lean`) prove this:

```lean
example {S : Schema} (hP : Schema.problems S = []) (hX : Shacl.problems S = []) :
    Shacl.SchemaOk S :=
  Shacl.SchemaOk.of_problems hP hX

example {S : Schema} {g : Graph S} {iri : NodeId → IRI} (h : Shacl.dataProblems g iri = []) :
    Shacl.DataOk g iri :=
  Shacl.DataOk.of_dataProblems h
```

`Shacl.comparisonProblems_eq_nil` and `Shacl.measuredProblems_eq_nil` prove that the comparison and length checks are empty exactly when `Shacl.ComparedOk` and `Shacl.MeasuredOk` hold. `Shacl.dataProblems_eq_nil` proves `Shacl.dataProblems g iri = []` from seven conditions. Four of them restate fields of `Shacl.DataOk`: `hinj` for `unique`, `habs` for `not_absent`, `hcmp` for `compared`, and `hmeas` for `measured`. `hlit` adds `printsAsOther l = false` to the field `years`, and `hblank` states that no IRI of a node starts with `urn:leanonia:blank:`. `htag` states that no slot holds one text with two language tags that differ only in case. The theorem does not need these three additions. They keep the graph that a reader reads from the N-Triples file equal to the view of the model. So `shacl --view` refuses only data for which one of the seven conditions fails.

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

The theorem is about the model, not about a SHACL engine. On the rendered views of the three examples, pySHACL reports the same violations as `check`.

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
| Date-times that differ only below a microsecond, such as `00:00:00.0000001Z` and `00:00:00.0000002Z` | rdflib reads them as the same instant | rdflib reads them as the same instant |
| `rdfs:subClassOf` triples in the data | They widen `sh:targetClass` and `sh:class` | Same as `check` |

leanonia compares every digit of the fraction of a second, and rdflib 7.6.0 keeps only microseconds. So an order comparison or a comparison with a constant between two date-times that differ only below a microsecond can give another result in pySHACL. `shacl --view` does not refuse such data.

To avoid these differences, validate the `--view` output, turn literal normalization off, and keep `rdfs:subClassOf` out of the data graph. Avoid dates outside the years 1 to 9999, fractions of a second with more than six digits, and `oneOf` lists of language-tagged strings.
