# Theorems

The library proves its main properties in Lean. `evals/Statements.lean` fixes the statements of the theorems that the acceptance criteria name. Each statement there is proved by one line that applies a library theorem. If a change to the library breaks a statement, that file no longer compiles.

The examples in this document assume `import Leanonia` and `open Leanonia`. The statements quoted from `evals/Statements.lean` sit inside `namespace Statements`, after `open Leanonia`.

| Name | Section | Defined in |
|---|---|---|
| `check_sound`, `check_complete`, `check_settled` | [The four fixed theorems](#the-four-fixed-theorems), [Other theorems](#other-theorems) | `Leanonia/CheckSound.lean` |
| `Graph.mem_instances`, `Graph.classified_fixpoint`, `Graph.classified_least`, `mem_classify` | [The four fixed theorems](#the-four-fixed-theorems), [Other theorems](#other-theorems) | `Leanonia/ClassifySound.lean` |
| `apply_preserves`, `localCheck_sound`, `apply_preserves_rules`, `localCheck_rules_sound` | [The four fixed theorems](#the-four-fixed-theorems) | `Leanonia/Preserve.lean` |
| `Shacl.shacl_agreement` | [The four fixed theorems](#the-four-fixed-theorems) | `Leanonia/ShaclAgree.lean` |
| `Dataset.append_extends` | [Other theorems](#other-theorems) | `Leanonia/Dataset.lean` |
| `apply_extends` | [Other theorems](#other-theorems) | `Leanonia/Submit.lean` |
| `Query.mem_run`, `Query.nodup_run`, `Query.mem_lines`, `Query.nodup_lines`, `Graph.mem_rows` | [Other theorems](#other-theorems) | `Leanonia/QuerySound.lean` |

## How to check a theorem

Run this from the repository root. It prints nothing and exits with code 0 when the library proves every fixed statement:

```text
$ lake env lean evals/Statements.lean
```

A proof can rest on axioms. To list them, put `#print axioms` with the full name of a theorem in a Lean file that imports `Leanonia`, and run `lake env lean <file>`:

```lean
#print axioms Leanonia.check_sound
```

```text
'Leanonia.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every theorem in this document uses at most these three standard axioms of Lean:

| Axiom | Statement |
|---|---|
| `propext` | Two propositions that imply each other are equal. |
| `Classical.choice` | From a proof that a type is nonempty, it gives an element of that type. The law of the excluded middle follows from it. |
| `Quot.sound` | Two related elements have the same class in a quotient. Function extensionality follows from it. |

The axioms of a proof that uses `sorry` include `sorryAx`, and Lean prints a warning. The check `python -I -X utf8 evals/run.py --gate forbidden` also rejects `sorry`, `admit`, and `native_decide` in the source.

## The four fixed theorems

### Checking is sound and complete

```lean
theorem ac09_check_sound :
    ∀ (O : Ontology) (d : Dataset O), (check d).violations = [] → d.Satisfies :=
  fun _ d => Leanonia.check_sound d

theorem ac09_check_complete :
    ∀ (O : Ontology) (d : Dataset O), d.Satisfies → (check d).violations = [] :=
  fun _ d => Leanonia.check_complete d
```

For every ontology and dataset, `check d` reports no violation exactly when `d.Satisfies` holds. `Dataset.Satisfies` has four fields: every schema rule holds in every context (`rules`), no slot of a live entity holds a void and a filled value together (`voids`), the event records are consistent (`events`), and every binding holds (`bindings`). [checker.md](checker.md) defines each part.

| Library theorem | Axioms |
|---|---|
| `Leanonia.check_sound` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.check_complete` | `propext`, `Classical.choice`, `Quot.sound` |

### The classifier finds the least fixpoint

```lean
theorem ac09_classify : ∀ (O : Ontology) (d : Dataset O) (c : Context O.Aspect) (n : NodeId)
    (k : (O.schemaOf c).Class),
    n ∈ (d.view.get c).classify.instances k ↔ (d.view.get c).Classified n k :=
  fun _ d c n k => (d.view.get c).mem_instances n k

theorem ac09_classified_fixpoint : ∀ (S : Schema) (g : Graph S),
    (∀ n k, g.Derives g.Classified n k ↔ g.Classified n k) ∧
      ∀ M, g.Closed M → ∀ n k, g.Classified n k → M n k :=
  fun _ g => ⟨g.classified_fixpoint, fun _ hM _ _ h => g.classified_least hM h⟩
```

The classifier lists the entity `n` under the class `k` exactly when `Graph.Classified n k` holds. `Graph.Classified` is a fixpoint of `Graph.Derives`, the one step that adds recorded types and the classes whose definitions match. It is also contained in every relation that is closed under that step, so it is the least fixpoint. [classification.md](classification.md) defines these names.

The third statement of this part names a small graph that `evals/Statements.lean` defines in `namespace ClassifyLevel`, so it compiles only in that file:

```text
theorem ac09_classified_least :
    ClassifyLevel.graph.Classified ⟨0⟩ .blue ∧ ¬ ClassifyLevel.graph.Classified ⟨3⟩ .red ∧
      (∃ M, (∀ n k, M n k → ClassifyLevel.graph.Derives M n k) ∧ M ⟨3⟩ .red) ∧
      ClassifyLevel.graph.Classified ⟨5⟩ .red ∧ ClassifyLevel.graph.Classified ⟨5⟩ .blue :=
  ⟨ClassifyLevel.classified_through_cycle, ClassifyLevel.not_classified,
    ⟨ClassifyLevel.loop, ClassifyLevel.loop_supported, .inr (.inl ⟨rfl, rfl⟩)⟩,
    ClassifyLevel.multiple⟩
```

In that graph, `red` and `blue` have definitions that refer to each other. Entity 0 is `blue` through a chain of both definitions. Entities 3 and 4 support each other's membership in a loop with no recorded start, so entity 3 is not `red`, although a relation exists that the loop alone supports. Entity 5 is in both classes.

| Library theorem | Axioms |
|---|---|
| `Leanonia.Graph.mem_instances` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Graph.classified_fixpoint` | `propext` |
| `Leanonia.Graph.classified_least` | `propext` |

### Accepted steps keep the data valid

```lean
theorem ac09_preservation :
    ∀ (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
      (lc : LocalCheck O),
      d.Satisfies → d.apply step = .accepted d' r lc → d'.Satisfies :=
  fun _ d step d' r lc hs h => Leanonia.apply_preserves d step d' r lc hs h

theorem ac09_local_check :
    ∀ (O : Ontology) (d d' : Dataset O),
      d.Satisfies → (localCheck d d').findings = [] → d'.Satisfies :=
  fun _ d d' hs hf => Leanonia.localCheck_sound d d' hs hf
```

If `d.Satisfies` holds and `d.apply step` accepts the step, the new dataset `d'` satisfies `Dataset.Satisfies` too. `Dataset.apply` accepts a step only when the local check of the step finds nothing, and the second statement shows that this is enough. The premise and the result are the whole `Dataset.Satisfies`, with its voids, events, and bindings. [actions.md](actions.md) describes steps and the local check.

`apply_preserves_rules` and `localCheck_rules_sound` are library theorems outside the four fixed statements. They assume only `d.RulesHold` and `d.BindingsHold`, and they conclude the same two parts for `d'`. An accepted step therefore keeps the schema rules and the bindings even when the data breaks a void or event condition:

```lean
example {O : Ontology} (d d' : Dataset O) (step : Step O) (r : Records O) (lc : LocalCheck O)
    (hr : d.RulesHold) (hb : d.BindingsHold) (h : d.apply step = .accepted d' r lc) :
    d'.RulesHold ∧ d'.BindingsHold :=
  apply_preserves_rules d step d' r lc hr hb h
```

| Library theorem | Axioms |
|---|---|
| `Leanonia.apply_preserves` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.localCheck_sound` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.apply_preserves_rules` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.localCheck_rules_sound` | `propext`, `Classical.choice`, `Quot.sound` |

### SHACL shapes agree with the checker

```lean
theorem ac09_shacl_agreement :
    ∀ (O : Ontology) (d : Dataset O) (c : Context O.Aspect),
      Schema.problems (O.schemaOf c) = [] → Shacl.problems (O.schemaOf c) = [] →
      Shacl.dataProblems (d.view.get c) d.iri = [] →
      ∀ r ∈ (O.schemaOf c).allRules, ∀ t,
        Shacl.Violates (Shacl.render (d.view.get c) d.iri) (Shacl.exportRule (O.schemaOf c) r) t ↔
          ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations :=
  fun _ d c hP hX hD => Shacl.shacl_agreement d c hP hX hD
```

For a schema and data that `shacl --view` accepts, the SHACL Core model finds a violation of the exported shape of a rule at a node of the rendered view exactly when `check` reports that rule for that entity. The three assumptions are the checks that the command runs before it writes a file. The statement covers `Finding.rule` rows only. [shacl.md](shacl.md) describes the model, the assumptions, and the rows without a shape.

| Library theorem | Axioms |
|---|---|
| `Leanonia.Shacl.shacl_agreement` | `propext`, `Classical.choice`, `Quot.sound` |

## Other theorems

`append` keeps everything that was in the dataset. New names, types, facts, events, and statuses come after the old ones:

```lean
example {O : Ontology} (d : Dataset O) (r : Records O) : d.Extends (d.append r) :=
  Dataset.append_extends d r
```

An accepted step appends the records that it returns. `evals/Statements.lean` fixes this as `ac06_prefix`:

```lean
theorem ac06_prefix :
    ∀ (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
      (lc : LocalCheck O),
      d.apply step = .accepted d' r lc → d' = d.append r ∧ d.Extends d' :=
  fun _ d step d' r lc h => Leanonia.apply_extends d step d' r lc h
```

A report with no violation and no pending void also means that no slot of the current state holds a void. `evals/Statements.lean` fixes this as `ac09_check_settled`:

```lean
theorem ac09_check_settled :
    ∀ (O : Ontology) (d : Dataset O), (check d).violations = [] → (check d).pending = [] →
      d.Satisfies ∧ ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property)
        (v : NodeId), Slot.void v ∉ (d.view.get c).cells e p :=
  fun _ d => Leanonia.check_settled d
```

`classify d` lists a membership of `n` in `k` exactly when `k` has a definition and `Graph.Classified n k` holds:

```lean
example {O : Ontology} (d : Dataset O) (c : Context O.Aspect) (n : NodeId)
    (k : (O.schemaOf c).Class) :
    (∃ definitions,
        ({ context := c, entity := n, cls := k, recorded := (d.view.get c).hasType n k,
           definitions } : Membership O) ∈ (classify d).memberships) ↔
      k ∈ (O.schemaOf c).defined ∧ (d.view.get c).Classified n k :=
  mem_classify d c n k
```

Whether a binding is active depends only on the default context and the IRIs. `evals/Statements.lean` fixes this as `ac07_activation` and proves it there with `simp`, without a separate library theorem:

```lean
theorem ac07_activation :
    ∀ (O : Ontology) (d d' : Dataset O), d.view.base = d'.view.base → d.iri = d'.iri →
      ∀ (b : Binding O.base O.Aspect O.schema) (e : NodeId), d.Active b e ↔ d'.Active b e :=
  fun _ d d' hbase hiri _ _ => by simp only [Dataset.Active, Graphs.Active, hbase, hiri]
```

The query theorems show that `Query.run` returns exactly the answers of `Query.Answers` and that `Query.lines` prints each of them once. [queries.md](queries.md#guarantees) gives their statements.

| Library theorem | Statement | Axioms |
|---|---|---|
| `Leanonia.Dataset.append_extends` | `d.Extends (d.append r)` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.apply_extends` | An accepted step gives `d.append r`, which extends `d` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.check_settled` | No violation and no pending void give `d.Satisfies` and no void in the view | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.mem_classify` | `classify d` lists exactly the classified memberships of defined classes | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Query.mem_run` | `row ∈ q.run d ↔ q.Answers d row` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Query.nodup_run` | `(q.run d).Nodup` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Query.mem_lines` | `l ∈ q.lines d ↔ ∃ row ∈ q.run d, Query.line row = l` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Query.nodup_lines` | `(q.lines d).Nodup` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Graph.mem_rows` | `r ∈ g.rows find pattern select ↔ g.Answers find pattern select r` | `propext`, `Classical.choice`, `Quot.sound` |

## Examples that fix the meaning

A statement names definitions such as `Dataset.Satisfies` but does not fix what they mean. If `check` never reported anything and `Dataset.Satisfies` were always true, the soundness statement would still hold. So `evals/Statements.lean` also proves small examples that pin the meaning down. For instance, an absent value does not count toward `minCount 1`:

```lean
section
variable (vt : ValueTest Unit → Value NodeId → Bool)

example : ¬ Test.Holds vt (.minCount 1) (· = Slot.absent) := by
  rintro ⟨l, -, hlen, hall⟩
  match l, hlen with
  | c :: _, _ =>
    have h := hall c (by simp)
    rw [h.1] at h
    simp [Slot.promisesValue] at h

end
```

The examples are in these groups of the file:

| Group | What the examples show |
|---|---|
| `section TestLevel` | `minCount 1` holds for one filled value, one unknown value, or one void, and fails for one absent value or no slot. `each` passes unknown, absent, and void slots, and fails on a filled value that fails the test. `maxCount 1` does not count a void. `consistent` fails when a filled value comes with an absent or unknown marker, and holds for markers alone or a filled value with a void. |
| `namespace GraphLevel` | On a one-entity graph, the rule `p-required` (`minCount 1`) fails for an absent slot and for no slot, and holds for a void. `range(p)` fails for an integer 7 in a decimal property and holds for an absent slot. |
| `section EventLevel` | `Dataset.Satisfies` fails for an event that is both committed and aborted, for two committed fills of one void, for a fill that the void does not accept, and for a void and a value in one live slot. |
| `section Generic` | `Dataset.Satisfies` fails when a binding is active for an entity that has only one of its two classes. |
| `namespace BindingLevel` | Without bindings, `Dataset.Satisfies` is the other three parts, and an accepted step keeps those three. A binding with the condition "temperature at least 80" is active for 80.0 in its unit, and not for 79.9, for another unit, or for an unknown, absent, or void temperature. A subclass in the right aspect satisfies the binding. |
| `namespace ClassifyLevel` | The graph of `ac09_classified_least`: classification through a cycle of definitions, a self-supporting loop that is not classified, and an entity in two classes. |
| `namespace ShaclLevel` | A schema and a dataset for which the three assumptions of `Shacl.shacl_agreement` hold. The shape of `p-required` is violated at the entity with an absent value, and the shape of `range(p)` is violated at no node. |
