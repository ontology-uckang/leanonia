# Theorems

The library proves its main properties in Lean. Each section below states a theorem as an `example` that applies the library theorem, so you can paste it into a Lean file and check it. The examples assume `import Leanonia` and `open Leanonia`.

| Name | Section | Defined in |
|---|---|---|
| `check_sound`, `check_complete`, `check_settled` | [Checking is sound and complete](#checking-is-sound-and-complete), [Other theorems](#other-theorems) | `Leanonia/CheckSound.lean` |
| `ValueTest.reads_mono`, `Test.reads_mono`, `Test.not_holds_iff`, `Test.not_settled_iff` | [The two readings of a test](#the-two-readings-of-a-test) | `Leanonia/Semantics.lean` |
| `Graph.mem_instances`, `Graph.classified_fixpoint`, `Graph.classified_least`, `mem_classify` | [The classifier finds the least fixpoint](#the-classifier-finds-the-least-fixpoint), [Other theorems](#other-theorems) | `Leanonia/ClassifySound.lean` |
| `apply_preserves`, `localCheck_sound`, `apply_preserves_rules`, `localCheck_rules_sound` | [Accepted steps keep the data valid](#accepted-steps-keep-the-data-valid) | `Leanonia/Preserve.lean` |
| `Shacl.shacl_agreement`, `Shacl.shacl_agreement_schema`, `Shacl.rule_agree`, `Shacl.SchemaOk.of_problems`, `Shacl.DataOk.of_dataProblems`, `Shacl.dataProblems_eq_nil`, `Shacl.comparisonProblems_eq_nil`, `Shacl.measuredProblems_eq_nil` | [SHACL shapes agree with the checker](#shacl-shapes-agree-with-the-checker) | `Leanonia/ShaclAgree.lean` |
| `Dataset.append_extends` | [Other theorems](#other-theorems) | `Leanonia/Dataset.lean` |
| `apply_extends` | [Other theorems](#other-theorems) | `Leanonia/Submit.lean` |
| `mem_sum` | [Other theorems](#other-theorems) | `Leanonia/Extend.lean` |
| `Query.mem_run`, `Query.nodup_run`, `Query.mem_lines`, `Query.nodup_lines`, `Graph.mem_rows`, `Graph.sat_path_iff`, `Query.pairs_complete` | [Queries](#queries) | `Leanonia/QuerySound.lean` |

## How to check a theorem

`lake build` checks every proof of the library. A proof that Lean does not accept stops the build with an error.

A proof can rest on axioms. To list them, put `#print axioms` with the full name of a theorem in a Lean file that imports `Leanonia`, and run `lake env lean <file>` from the repository root:

```lean
import Leanonia

#print axioms Leanonia.check_sound
#print axioms Leanonia.Shacl.shacl_agreement
```

```text
'Leanonia.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Leanonia.Shacl.shacl_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The theorems hold for every schema, so they also cover nested shapes and the schemas that `Schema.extend` composes. Every theorem in this document uses at most these three standard axioms of Lean:

| Axiom | Statement |
|---|---|
| `propext` | Two propositions that imply each other are equal. |
| `Classical.choice` | From a proof that a type is nonempty, it gives an element of that type. The law of the excluded middle follows from it. |
| `Quot.sound` | Two related elements have the same class in a quotient. Function extensionality follows from it. |

The axioms of a proof that uses `sorry` include `sorryAx`, and Lean prints a warning.

## Main theorems

### Checking is sound and complete

```lean
example {O : Ontology} (d : Dataset O) : (check d).violations = [] → d.Satisfies :=
  check_sound d

example {O : Ontology} (d : Dataset O) : d.Satisfies → (check d).violations = [] :=
  check_complete d
```

For every ontology and dataset, `check d` reports no violation exactly when `d.Satisfies` holds. `Dataset.Satisfies` has four fields: every schema rule holds in every context (`rules`), no slot of a live entity holds a void and a filled value together (`voids`), the event records are consistent (`events`), and every binding holds (`bindings`). [checker.md](checker.md) defines each part.

| Library theorem | Axioms |
|---|---|
| `Leanonia.check_sound` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.check_complete` | `propext`, `Classical.choice`, `Quot.sound` |

### The two readings of a test

A rule holds when its test holds in the `Test.Holds` reading. `Test.Settled` is the reading in which the voids count against the test, and `.not t` exchanges the two readings. [schema.md](schema.md#holds-and-settled) gives the verdicts for each slot state. A value test has the same two readings, because a nested shape `property path t` reads a test. `ValueTest.reads_mono` and `Test.reads_mono` call each other, and together they prove that `Settled` implies `Holds`:

```lean
example {C P : Type} (F : Frame C P) (t : Test C P) (e : Value NodeId) (V : Cell → Prop) :
    t.Reads F true e V → t.Reads F false e V :=
  Test.reads_mono F t e V

example {C P : Type} (F : Frame C P) (t : ValueTest C P) (x : Value NodeId) :
    t.Reads F true x → t.Reads F false x :=
  ValueTest.reads_mono F t x

example {C P : Type} (F : Frame C P) (t : Test C P) (e : Value NodeId) (V : Cell → Prop) :
    (Test.not t).Holds F e V ↔ ¬ t.Settled F e V :=
  Test.not_holds_iff F t e V

example {C P : Type} (F : Frame C P) (t : Test C P) (e : Value NodeId) (V : Cell → Prop) :
    (Test.not t).Settled F e V ↔ ¬ t.Holds F e V :=
  Test.not_settled_iff F t e V
```

| Library theorem | Axioms |
|---|---|
| `Leanonia.ValueTest.reads_mono` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Test.reads_mono` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Test.not_holds_iff` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Test.not_settled_iff` | `propext`, `Classical.choice`, `Quot.sound` |

### The classifier finds the least fixpoint

```lean
example {O : Ontology} (d : Dataset O) (c : Context O.Aspect) (n : NodeId)
    (k : (O.schemaOf c).Class) :
    n ∈ (d.view.get c).classify.instances k ↔ (d.view.get c).Classified n k :=
  (d.view.get c).mem_instances n k

example {S : Schema} (g : Graph S) :
    (∀ n k, g.Derives g.Classified n k ↔ g.Classified n k) ∧
      ∀ M, g.Closed M → ∀ n k, g.Classified n k → M n k :=
  ⟨g.classified_fixpoint, fun _ hM _ _ h => g.classified_least hM h⟩
```

The classifier lists the entity `n` under the class `k` exactly when `Graph.Classified n k` holds. `Graph.Classified` is a fixpoint of `Graph.Derives`, the one step that adds recorded types and the classes whose definitions match. It is also contained in every relation that is closed under that step, so it is the least fixpoint. A membership that only a loop of definitions supports, with no recorded type to start from, is not in the least fixpoint. [classification.md](classification.md) defines these names and shows such a loop.

| Library theorem | Axioms |
|---|---|
| `Leanonia.Graph.mem_instances` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Graph.classified_fixpoint` | `propext` |
| `Leanonia.Graph.classified_least` | `propext` |

### Accepted steps keep the data valid

```lean
example {O : Ontology} (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (hs : d.Satisfies) (h : d.apply step = .accepted d' r lc) :
    d'.Satisfies :=
  apply_preserves d step d' r lc hs h

example {O : Ontology} (d d' : Dataset O) (hs : d.Satisfies)
    (hf : (localCheck d d').findings = []) : d'.Satisfies :=
  localCheck_sound d d' hs hf
```

If `d.Satisfies` holds and `d.apply step` accepts the step, the new dataset `d'` satisfies `Dataset.Satisfies` too. `Dataset.apply` accepts a step only when the local check of the step finds nothing, and the second statement shows that this is enough. The premise and the result are the whole `Dataset.Satisfies`, with its voids, events, and bindings. [actions.md](actions.md) describes steps and the local check.

`apply_preserves_rules` and `localCheck_rules_sound` assume only `d.RulesHold` and `d.BindingsHold`, and they conclude the same two parts for `d'`. An accepted step therefore keeps the schema rules and the bindings even when the data breaks a void or event condition:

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
example {O : Ontology} (d : Dataset O) (c : Context O.Aspect)
    (hP : Schema.problems (O.schemaOf c) = []) (hX : Shacl.problems (O.schemaOf c) = [])
    (hD : Shacl.dataProblems (d.view.get c) d.iri = []) :
    ∀ r ∈ (O.schemaOf c).allRules, ∀ t,
      Shacl.Violates (Shacl.render (d.view.get c) d.iri) (Shacl.exportRule (O.schemaOf c) r) t ↔
        ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations :=
  Shacl.shacl_agreement d c hP hX hD
```

For a schema and data that `shacl --view` accepts, the SHACL Core model finds a violation of the exported shape of a rule at a node of the rendered view exactly when `check` reports that rule for that entity. The three assumptions are the checks that the command runs before it writes a file. The statement covers `Finding.rule` rows only. `Shacl.shacl_agreement_schema` states the same for all shapes of the export, by shape IRI.

The proof goes through `Shacl.rule_agree`, whose assumptions are `Shacl.SchemaOk` and `Shacl.DataOk`. `Shacl.SchemaOk.of_problems` and `Shacl.DataOk.of_dataProblems` derive these structures from the checks. `Shacl.dataProblems_eq_nil`, `Shacl.comparisonProblems_eq_nil`, and `Shacl.measuredProblems_eq_nil` show that the data checks refuse only data for which a condition fails. [shacl.md](shacl.md#the-model-and-the-theorem) gives these statements, the model, and the rows without a shape.

| Library theorem | Axioms |
|---|---|
| `Leanonia.Shacl.shacl_agreement` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Shacl.shacl_agreement_schema` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Shacl.rule_agree` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Shacl.SchemaOk.of_problems` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Shacl.DataOk.of_dataProblems` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Shacl.dataProblems_eq_nil` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Shacl.comparisonProblems_eq_nil` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Shacl.measuredProblems_eq_nil` | `propext`, `Classical.choice`, `Quot.sound` |

## Queries

The query theorems show that `Query.run` returns exactly the answers of `Query.Answers` and that `Query.lines` prints each of them once. [queries.md](queries.md#guarantees) gives their statements. `Graph.sat_path_iff` shows that the condition `g.Occurs v` on the start of a path atom changes nothing for a path that is not nullable ([queries.md](queries.md#meaning)). `Query.pairs_complete` shows that the evaluator finds every pair that a path atom allows, from a start that occurs:

```lean
example {S : Schema} {g : Graph S} {find : IRI → Option NodeId} {β : Query.Solution}
    {σ : Query.Assignment} {s o : Query.Term} {p : Path S.Property} {v w : Value NodeId}
    (hβ : Query.Extends β.assignment σ) (hs : s.value? find σ = some v)
    (ho : o.value? find σ = some w) (hv : g.Occurs v) (hr : g.Reach p v (.filled w)) :
    (v, w) ∈ Query.pairs (Check.Index.build g) find β s p o :=
  Query.pairs_complete hβ hs ho hv hr
```

| Library theorem | Statement | Axioms |
|---|---|---|
| `Leanonia.Query.mem_run` | `row ∈ q.run d ↔ q.Answers d row` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Query.nodup_run` | `(q.run d).Nodup` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Query.mem_lines` | `l ∈ q.lines d ↔ ∃ row ∈ q.run d, Query.line row = l` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Query.nodup_lines` | `(q.lines d).Nodup` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Graph.mem_rows` | `r ∈ g.rows find pattern select ↔ g.Answers find pattern select r` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.Graph.sat_path_iff` | For a path that is not nullable, `Sat` of a path atom does not need `g.Occurs v` | `propext` |
| `Leanonia.Query.pairs_complete` | Every pair `(v, w)` with `g.Occurs v` and `g.Reach p v (.filled w)` is in `Query.pairs` | `propext`, `Classical.choice`, `Quot.sound` |

## Other theorems

`append` keeps everything that was in the dataset. New names, types, facts, events, and statuses come after the old ones. An accepted step appends the records that it returns:

```lean
example {O : Ontology} (d : Dataset O) (r : Records O) : d.Extends (d.append r) :=
  Dataset.append_extends d r

example {O : Ontology} (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (h : d.apply step = .accepted d' r lc) :
    d' = d.append r ∧ d.Extends d' :=
  apply_extends d step d' r lc h
```

A report with no violation and no pending void also means that no slot of the current state holds a void:

```lean
example {O : Ontology} (d : Dataset O) (hv : (check d).violations = []) (hp : (check d).pending = []) :
    d.Satisfies ∧ ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property)
      (v : NodeId), Slot.void v ∉ (d.view.get c).cells e p :=
  check_settled d hv hp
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

`mem_sum` proves that a joined list of two complete lists is complete. `Schema.extend` and `Extension.also` use it for `classes_complete` and `properties_complete`, so a composed schema needs no proof of its own:

```lean
example {α β : Type} {xs : List α} {ys : List β} (hx : ∀ a, a ∈ xs) (hy : ∀ b, b ∈ ys) :
    ∀ s : α ⊕ β, s ∈ xs.map .inl ++ ys.map .inr :=
  mem_sum hx hy
```

Whether a binding is active depends only on the default context and the IRIs. `simp` proves this from the definitions, without a separate library theorem:

```lean
example {O : Ontology} (d d' : Dataset O) (hbase : d.view.base = d'.view.base) (hiri : d.iri = d'.iri)
    (b : Binding O.base O.Aspect O.schema) (e : NodeId) : d.Active b e ↔ d'.Active b e := by
  simp only [Dataset.Active, Graphs.Active, hbase, hiri]
```

| Library theorem | Statement | Axioms |
|---|---|---|
| `Leanonia.Dataset.append_extends` | `d.Extends (d.append r)` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.apply_extends` | An accepted step gives `d.append r`, which extends `d` | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.check_settled` | No violation and no pending void give `d.Satisfies` and no void in the view | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.mem_classify` | `classify d` lists exactly the classified memberships of defined classes | `propext`, `Classical.choice`, `Quot.sound` |
| `Leanonia.mem_sum` | `xs.map .inl ++ ys.map .inr` lists every value of `α ⊕ β` when `xs` and `ys` are complete | `propext`, `Quot.sound` |

## Examples that fix the meaning

A theorem names definitions such as `Dataset.Satisfies` but does not fix what they mean. If `check` never reported anything and `Dataset.Satisfies` were always true, the soundness theorem would still hold. Small examples pin the meaning down. For instance, an absent value does not count toward `minCount 1`:

```lean
section
variable (F : Frame Unit Unit) (e : Value NodeId)

example : ¬ Test.Holds F (.minCount 1) e (· = Slot.absent) := by
  rintro ⟨l, -, hlen, hall⟩
  match l, hlen with
  | c :: _, _ =>
    have h := hall c (by simp)
    rw [h.1] at h
    simp [Slot.promisesValue] at h

end
```

The verdict table in [schema.md](schema.md#holds-and-settled) lists the verdict of each test for each slot state, as `Check.Test.verdict` computes it on a small graph.
