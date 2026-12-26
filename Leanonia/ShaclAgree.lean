import Leanonia.ShaclModel
import Leanonia.CheckSound

namespace Leanonia.Shacl

section Agree
variable {S : Schema} {g : Graph S} {iri : NodeId → IRI}

theorem reach_ok {π : Leanonia.Path S.Property} {v : Value NodeId} {c : Cell}
    (h : g.Reach π v c) (hv : CellOk g (.filled v)) : CellOk g c := by
  induction h with
  | prop hc => exact CellIn.ok ⟨_, _, mem_cellRows.mpr hc⟩
  | inv hc => exact Or.inr ⟨_, rfl, HasNode.subject (mem_cellRows.mpr hc)⟩
  | seq _ _ ih1 ih2 => exact ih2 (ih1 hv)
  | seqEnd _ _ _ ih => exact ih hv
  | altLeft _ ih => exact ih hv
  | altRight _ ih => exact ih hv
  | plusOne _ ih => exact ih hv
  | plusMore _ _ ih1 ih2 => exact ih2 (ih1 hv)
  | starZero => exact hv
  | starMore _ ih => exact ih hv

theorem Reach.marker {π : Leanonia.Path S.Property} {v : Value NodeId} {c : Cell}
    (h : g.Reach π v c) (hc : ∀ x, c ≠ .filled x) : mayEndInMarker π = true := by
  induction h with
  | prop _ => rfl
  | inv _ => exact absurd rfl (hc _)
  | seq _ _ _ ih2 => simp [mayEndInMarker, ih2 hc]
  | seqEnd _ _ hb ih => simp [mayEndInMarker, hb, ih hc]
  | altLeft _ ih => simp [mayEndInMarker, ih hc]
  | altRight _ ih => simp [mayEndInMarker, ih hc]
  | plusOne _ ih => exact ih hc
  | plusMore _ _ _ ih2 => exact ih2 hc
  | starZero => exact absurd rfl (hc _)
  | starMore _ ih => exact ih hc

theorem filled?_eq_none {c : Cell} : c.filled? = none ↔ ∀ x, c ≠ .filled x := by
  cases c <;> simp [Slot.filled?]

theorem dead_end (hS : SchemaOk S) (hD : DataOk g iri) (π : Leanonia.Path S.Property)
    (hf : startsForward π = true) {c : Cell} (hm : ∀ x, c ≠ .filled x) (t : RTerm) :
    PathValue (render g iri) (exportPath S π) (object iri c) t ↔
      π.nullable = true ∧ t = object iri c := by
  induction π generalizing t with
  | prop p =>
    simp only [Leanonia.Path.nullable, Bool.false_eq_true, false_and, iff_false]
    exact marker_no_step hS hD hm p
  | inv p => simp [startsForward] at hf
  | seq a b iha ihb =>
    simp only [startsForward, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hf
    have hb : a.nullable = true → startsForward b = true := fun ha => by
      rcases hf.2 with h | h
      · rw [ha] at h; cases h
      · exact h
    simp only [exportPath, pathValue_seq, Leanonia.Path.nullable, Bool.and_eq_true]
    constructor
    · rintro ⟨m, h1, h2⟩
      obtain ⟨ha, rfl⟩ := (iha hf.1 m).mp h1
      obtain ⟨hn, rfl⟩ := (ihb (hb ha) t).mp h2
      exact ⟨⟨ha, hn⟩, rfl⟩
    · rintro ⟨⟨ha, hn⟩, rfl⟩
      exact ⟨_, (iha hf.1 _).mpr ⟨ha, rfl⟩, (ihb (hb ha) _).mpr ⟨hn, rfl⟩⟩
  | alternative a b iha ihb =>
    simp only [startsForward, Bool.and_eq_true] at hf
    simp only [exportPath, pathValue_alternative, iha hf.1, ihb hf.2, Leanonia.Path.nullable,
      Bool.or_eq_true, or_and_right]
  | plus a iha =>
    simp only [exportPath, Leanonia.Path.nullable]
    rw [oneOrMore_self (fun y hy => ((iha hf y).mp hy).2), iha hf]
  | zeroOrMore a iha =>
    simp only [exportPath, Leanonia.Path.nullable, pathValue_zeroOrMore, true_and]
    rw [oneOrMore_self (fun y hy => ((iha hf y).mp hy).2), iha hf]
    exact ⟨fun h => h.elim id And.right, Or.inl⟩

theorem plus_iff (hS : SchemaOk S) (hD : DataOk g iri) {a : Leanonia.Path S.Property}
    (hsafe : mayEndInMarker a = false ∨ startsForward a = true)
    (iha : ∀ v, CellOk g (.filled v) → ∀ t,
      PathValue (render g iri) (exportPath S a) (object iri (.filled v)) t ↔
        ∃ c, g.Reach a v c ∧ t = object iri c)
    (v : Value NodeId) (hv : CellOk g (.filled v)) (t : RTerm) :
    PathValue (render g iri) (.oneOrMore (exportPath S a)) (object iri (.filled v)) t ↔
      ∃ c, g.Reach (.plus a) v c ∧ t = object iri c := by
  constructor
  · intro h
    generalize hs : object iri (.filled v) = s at h
    generalize hP : PropertyPath.oneOrMore (exportPath S a) = P at h
    induction h generalizing v with
    | one h1 =>
      cases hP
      subst hs
      obtain ⟨c, hr, rfl⟩ := (iha v hv _).mp h1
      exact ⟨c, Graph.Reach.plusOne hr, rfl⟩
    | more h1 h2 _ ih2 =>
      cases hP
      subst hs
      obtain ⟨c1, hr1, rfl⟩ := (iha v hv _).mp h1
      by_cases hm : ∃ w, c1 = .filled w
      · obtain ⟨w, rfl⟩ := hm
        obtain ⟨c, hr2, rfl⟩ := ih2 w (reach_ok hr1 hv) rfl rfl
        exact ⟨c, Graph.Reach.plusMore hr1 hr2, rfl⟩
      · have hm' : ∀ x, c1 ≠ .filled x := fun x hx => hm ⟨x, hx⟩
        have hf : startsForward a = true := by
          rcases hsafe with h | h
          · rw [Reach.marker hr1 hm'] at h; cases h
          · exact h
        obtain ⟨-, rfl⟩ := (dead_end hS hD (.plus a) hf hm' _).mp h2
        exact ⟨c1, Graph.Reach.plusOne hr1, rfl⟩
    | _ => cases hP
  · rintro ⟨c, hc, rfl⟩
    generalize hP : Leanonia.Path.plus a = P at hc
    induction hc with
    | plusOne h1 =>
      cases hP
      exact .one ((iha _ hv _).mpr ⟨_, h1, rfl⟩)
    | plusMore h1 _ _ ih2 =>
      cases hP
      exact .more ((iha _ hv _).mpr ⟨_, h1, rfl⟩) (ih2 (reach_ok h1 hv) rfl)
    | _ => cases hP

theorem path_iff (hS : SchemaOk S) (hD : DataOk g iri) (π : Leanonia.Path S.Property)
    (hπ : pathExportable π = true) (v : Value NodeId) (hv : CellOk g (.filled v)) (t : RTerm) :
    PathValue (render g iri) (exportPath S π) (object iri (.filled v)) t ↔
      ∃ c, g.Reach π v c ∧ t = object iri c := by
  induction π generalizing v t with
  | prop p =>
    simp only [exportPath, pathValue_pred]
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨e, c, hr, rfl, rfl⟩ := (mem_render_prop hS).mp h
      rcases object_iri hs with ⟨n, hn, he⟩ | ⟨hn, -⟩
      · cases hn
        have := hD.unique n e hv.hasNode (HasNode.subject hr) he.symm
        subst this
        exact ⟨c, Graph.Reach.prop (mem_cellRows.mp hr), rfl⟩
      · cases hn
    · rintro ⟨c, hc, rfl⟩
      cases hc with
      | prop hc => exact ⟨_, rfl, (mem_render_prop hS).mpr ⟨_, c, mem_cellRows.mpr hc, rfl, rfl⟩⟩
  | inv p =>
    simp only [exportPath, pathValue_inv]
    constructor
    · rintro ⟨s, rfl, h⟩
      obtain ⟨e, c, hr, rfl, hc⟩ := (mem_render_prop hS).mp h
      have := object_inj hD hv (CellIn.ok ⟨e, p, hr⟩) hc
      subst this
      exact ⟨_, Graph.Reach.inv (mem_cellRows.mp hr), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      cases hc with
      | inv hc => exact ⟨_, rfl, (mem_render_prop hS).mpr ⟨_, _, mem_cellRows.mpr hc, rfl, rfl⟩⟩
  | seq a b iha ihb =>
    simp only [pathExportable, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hπ
    obtain ⟨⟨ha, hb⟩, hsafe⟩ := hπ
    have hf : ∀ {c : Cell}, g.Reach a v c → (∀ x, c ≠ .filled x) → startsForward b = true :=
      fun hr hm => by
        rcases hsafe with h | h
        · rw [Reach.marker hr hm] at h; cases h
        · exact h
    simp only [exportPath, pathValue_seq]
    constructor
    · rintro ⟨m, h1, h2⟩
      obtain ⟨c1, hr1, rfl⟩ := (iha ha v hv _).mp h1
      by_cases hm : ∃ w, c1 = .filled w
      · obtain ⟨w, rfl⟩ := hm
        obtain ⟨c, hr2, rfl⟩ := (ihb hb w (reach_ok hr1 hv) _).mp h2
        exact ⟨c, Graph.Reach.seq hr1 hr2, rfl⟩
      · have hm' : ∀ x, c1 ≠ .filled x := fun x hx => hm ⟨x, hx⟩
        obtain ⟨hn, rfl⟩ := (dead_end hS hD b (hf hr1 hm') hm' _).mp h2
        exact ⟨c1, Graph.Reach.seqEnd hr1 (filled?_eq_none.mpr hm') hn, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      cases hc with
      | seq h1 h2 =>
        exact ⟨_, (iha ha v hv _).mpr ⟨_, h1, rfl⟩, (ihb hb _ (reach_ok h1 hv) _).mpr ⟨_, h2, rfl⟩⟩
      | seqEnd h1 hc hn =>
        have hm := filled?_eq_none.mp hc
        exact ⟨_, (iha ha v hv _).mpr ⟨_, h1, rfl⟩, (dead_end hS hD b (hf h1 hm) hm _).mpr ⟨hn, rfl⟩⟩
  | alternative a b iha ihb =>
    simp only [pathExportable, Bool.and_eq_true] at hπ
    simp only [exportPath, pathValue_alternative]
    constructor
    · rintro (h | h)
      · obtain ⟨c, hc, rfl⟩ := (iha hπ.1 v hv _).mp h
        exact ⟨c, .altLeft hc, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := (ihb hπ.2 v hv _).mp h
        exact ⟨c, .altRight hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      cases hc with
      | altLeft hc => exact Or.inl ((iha hπ.1 v hv _).mpr ⟨c, hc, rfl⟩)
      | altRight hc => exact Or.inr ((ihb hπ.2 v hv _).mpr ⟨c, hc, rfl⟩)
  | plus a iha =>
    simp only [pathExportable, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hπ
    exact plus_iff hS hD hπ.2 (iha hπ.1) v hv t
  | zeroOrMore a iha =>
    simp only [pathExportable, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hπ
    simp only [exportPath, pathValue_zeroOrMore]
    rw [plus_iff hS hD hπ.2 (iha hπ.1) v hv t]
    constructor
    · rintro (rfl | ⟨c, hc, rfl⟩)
      · exact ⟨_, .starZero, rfl⟩
      · exact ⟨c, .starMore hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      cases hc with
      | starZero => exact Or.inl rfl
      | starMore hc => exact Or.inr ⟨c, hc, rfl⟩

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy)) h.2⟩
    intro hm
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have := hinj y (.tail _ hy) a (.head _) hfy
    subst this
    exact h.1 hy

theorem nodup_of_map {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun ha => h.1 (List.mem_map_of_mem ha), ih h.2⟩

theorem lift_list {α β : Type} {f : α → β} {Q : α → Prop} (l : List β)
    (h : ∀ t ∈ l, ∃ x, Q x ∧ t = f x) : ∃ l' : List α, l'.map f = l ∧ ∀ x ∈ l', Q x := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons t l ih =>
    obtain ⟨x, hx, rfl⟩ := h t (.head _)
    obtain ⟨l', hl', hq⟩ := ih (fun t ht => h t (.tail _ ht))
    refine ⟨x :: l', by simp [hl'], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hq y hy

theorem transport (hD : DataOk g iri) {M : RTerm → Prop} {P : Cell → Prop}
    (hok : ∀ c, P c → CellOk g c) (hM : ∀ y, M y ↔ ∃ c, P c ∧ y = object iri c) (n : Nat) :
    (AtLeast n M ↔ Count.AtLeast n P) ∧ (AtMost n M ↔ Count.AtMost n P) := by
  have inj : ∀ l : List Cell, (∀ c ∈ l, P c) →
      ∀ x ∈ l, ∀ y ∈ l, object iri x = object iri y → x = y :=
    fun l hl x hx y hy => object_inj hD (hok x (hl x hx)) (hok y (hl y hy))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨l, hnd, hlen, hall⟩
    obtain ⟨l', hmap, hP⟩ := lift_list l (fun t ht => (hM t).mp (hall t ht))
    subst hmap
    exact ⟨l', nodup_of_map hnd, by simpa using hlen, hP⟩
  · rintro ⟨l, hnd, hlen, hall⟩
    refine ⟨l.map (object iri), nodup_map_of_inj (inj l hall) hnd, by simpa using hlen, ?_⟩
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact (hM _).mpr ⟨c, hall c hc, rfl⟩
  · intro h l hnd hall
    have := h (l.map (object iri)) (nodup_map_of_inj (inj l hall) hnd) (by
      intro t ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      exact (hM _).mpr ⟨c, hall c hc, rfl⟩)
    simpa using this
  · intro h l hnd hall
    obtain ⟨l', hmap, hP⟩ := lift_list l (fun t ht => (hM t).mp (hall t ht))
    subst hmap
    have := h l' (nodup_of_map hnd) hP
    simpa using this

theorem count_atLeast_one {P : Cell → Prop} : Count.AtLeast 1 P ↔ ∃ c, P c := atLeast_one

theorem count_atLeast_zero {P : Cell → Prop} : Count.AtLeast 0 P := atLeast_zero

theorem count_atMost_zero {P : Cell → Prop} : Count.AtMost 0 P ↔ ∀ c, ¬ P c := atMost_zero

theorem order_none {k l : Literal} (hk : k.magnitude? = none) : l.order? k = none := by
  unfold Literal.order?
  rw [hk]
  cases l.magnitude? with
  | none => rfl
  | some m => cases m <;> rfl

theorem order_number {k l : Literal} {b : Decimal} {v : Option IRI}
    (hk : k.magnitude? = some (.number b v)) : l.order? k =
      match l.magnitude? with
      | some (.number a u) => if v = none ∨ u = v then some (Decimal.cmp a b) else none
      | _ => none := by
  unfold Literal.order?
  rw [hk]
  cases l.magnitude? with
  | none => rfl
  | some m =>
    cases m with
    | date _ => rfl
    | dateTime _ => rfl
    | number a u =>
      cases v with
      | none => simp
      | some w => simp

theorem order_date {k l : Literal} {b : Date} (hk : k.magnitude? = some (.date b)) :
    l.order? k = match l.magnitude? with
      | some (.date a) => some (compare a b)
      | _ => none := by
  unfold Literal.order?
  rw [hk]
  cases l.magnitude? with
  | none => rfl
  | some m => cases m <;> rfl

theorem order_dateTime {k l : Literal} {b : DateTime} (hk : k.magnitude? = some (.dateTime b)) :
    l.order? k = match l.magnitude? with
      | some (.dateTime a) => a.cmp? b
      | _ => none := by
  unfold Literal.order?
  rw [hk]
  cases l.magnitude? with
  | none => rfl
  | some m => cases m <;> rfl

theorem compare_iff (hS : SchemaOk S) {x : Value NodeId} (hx : CellOk g (.filled x))
    (op : Op) (k : Literal) :
    Conforms (render g iri) (compareShape op k) (object iri (.filled x)) ↔
      orderTest op.accepts k x = true := by
  unfold compareShape
  cases hk : k.magnitude? with
  | none =>
    rcases x with n | l
    · simp [Conforms, orderTest]
    · simp [Conforms, orderTest, order_none hk]
  | some m =>
    cases m with
    | date b =>
      simp only [conforms_and, conforms_datatype, conforms_compare]
      rcases x with n | l
      · simp [orderTest]
      · simp only [orderTest, order_date hk]
        cases l with
        | date d =>
          cases hv : d.valid <;> simp [Literal.magnitude?, hv, Xsd.accepts, Op.holds]
        | dateTime t =>
          cases hv : t.valid <;> simp [Literal.magnitude?, hv, Xsd.accepts]
        | rawQuantity v w => cases v <;> simp [Literal.magnitude?, Xsd.accepts]
        | _ => simp [Literal.magnitude?, Xsd.accepts]
    | dateTime b =>
      simp only [conforms_and, conforms_datatype, conforms_compare]
      rcases x with n | l
      · simp [orderTest]
      · simp only [orderTest, order_dateTime hk]
        cases l with
        | dateTime t =>
          cases hv : t.valid <;> cases hz : t.zoned <;> cases hb : b.zoned <;>
            simp [Literal.magnitude?, hv, hz, hb, Xsd.accepts, Op.holds, DateTime.cmp?]
        | date d =>
          cases hv : d.valid <;> simp [Literal.magnitude?, hv, Xsd.accepts]
        | rawQuantity v w => cases v <;> simp [Literal.magnitude?, Xsd.accepts]
        | _ => simp [Literal.magnitude?, Xsd.accepts]
    | number b v =>
      cases v with
      | none =>
        simp only [conforms_or, conforms_plain, conforms_amount hS hx]
        rcases x with n | l
        · simp [orderTest, plainNumber, quantityAmount]
        · simp only [orderTest, order_number hk]
          cases l with
          | rawQuantity v w =>
            cases v <;> simp [Literal.magnitude?, plainNumber, quantityAmount]
          | date d =>
            cases hv : d.valid <;> simp [Literal.magnitude?, hv, plainNumber, quantityAmount]
          | dateTime t =>
            cases hv : t.valid <;> simp [Literal.magnitude?, hv, plainNumber, quantityAmount]
          | _ => simp [Literal.magnitude?, plainNumber, quantityAmount]
      | some u =>
        simp only [conforms_and, conforms_unitIn hS hx, conforms_amount hS hx]
        rcases x with n | l
        · simp [orderTest, quantityAmount]
        · simp only [orderTest, order_number hk]
          cases l with
          | rawQuantity v w =>
            cases v <;> simp [Literal.magnitude?, quantityAmount, Literal.unit?]
            all_goals (by_cases h : w = some u <;> simp [h])
          | quantity q =>
            simp [Literal.magnitude?, quantityAmount, Literal.unit?]
            by_cases h : q.unit = u <;> simp [h]
          | date d =>
            cases hv : d.valid <;> simp [Literal.magnitude?, hv, quantityAmount, Literal.unit?]
          | dateTime t =>
            cases hv : t.valid <;> simp [Literal.magnitude?, hv, quantityAmount, Literal.unit?]
          | _ => simp [Literal.magnitude?, quantityAmount, Literal.unit?]

theorem isA_iff (hS : SchemaOk S) (hD : DataOk g iri) {x : Value NodeId}
    (hx : CellOk g (.filled x)) (c : S.Class) :
    Conforms (render g iri) (isAShape S c) (object iri (.filled x)) ↔
      (ValueTest.isA (P := S.Property) c).atom g.hasType iri x = true := by
  rw [isAShape, conforms_anyOf]
  simp only [List.mem_map, subclasses, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨k, ⟨-, hk⟩, rfl⟩, h⟩
    rcases (conforms_cls hS hD hx).mp h with ⟨n, k', hn, ht, he⟩ | ⟨u, hu, -⟩ | ⟨v, hv, -⟩
    · cases hn
      cases hS.classIri_inj _ _ he
      exact (Graph.hasType_iff g n c).mpr ⟨k, ht, hk⟩
    · cases hu
    · cases hv
  · intro h
    rcases x with n | l
    · obtain ⟨k, ht, hk⟩ := (Graph.hasType_iff g n c).mp h
      refine ⟨_, ⟨k, ⟨S.classes_complete k, hk⟩, rfl⟩, ?_⟩
      exact (conforms_cls hS hD hx).mpr (Or.inl ⟨n, k, rfl, ht, rfl⟩)
    · simp [ValueTest.atom] at h

theorem fits_datatypes {C : Type} (h : NodeId → C → Bool) (allowed : List Datatype)
    (x : Value NodeId) :
    (Range.datatypes allowed).fits h x = true ↔
      ∃ d ∈ allowed, (Range.datatypes [d]).fits h x = true := by
  have listed (ds : List Datatype) (l : Literal) :
      (Typed.decode ds l).isSome = true ↔ ∃ d ∈ ds, (d.decode l).isSome = true := by
    simp [Typed.decode, List.findSome?_isSome_iff]
  rcases x with n | l
  · simp [Range.fits, Range.decode]
  · cases l <;> simp [Range.fits, Range.decode, listed, ← and_assoc, exists_and_right]

theorem datatype_iff {x : Value NodeId} (d : Datatype) :
    Conforms (render g iri) (datatypeShape d) (object iri (.filled x)) ↔
      (Range.datatypes (C := S.Class) [d]).fits g.hasType x = true := by
  rcases x with n | l
  · cases d <;> simp [datatypeShape, conforms_or, conforms_datatype, Range.fits, Range.decode]
  · cases d <;> cases l <;> simp [datatypeShape, conforms_or, conforms_datatype, Range.fits,
      Range.decode, Typed.decode, Datatype.decode, Xsd.accepts, and_comm]
    rename_i t
    cases t.zoned <;> simp

theorem range_iff (hS : SchemaOk S) (hD : DataOk g iri) {x : Value NodeId}
    (hx : CellOk g (.filled x)) (r : Range S.Class) :
    Conforms (render g iri) (rangeShape S r) (object iri (.filled x)) ↔
      r.fits g.hasType x = true := by
  cases r with
  | entity c =>
    rw [rangeShape, isA_iff hS hD hx]
    rcases x with n | l
    · simp [ValueTest.atom, Range.fits, Range.decode]
    · simp [ValueTest.atom, Range.fits, Range.decode]
  | quantity us =>
    rw [rangeShape, conforms_wellFormed hS hx]
    rcases x with n | l
    · simp [isWellFormed, Range.fits, Range.decode]
    · cases l <;> simp [isWellFormed, Range.fits, Range.decode]
  | anyEntity =>
    simp only [rangeShape, conforms_and, conforms_not, conforms_isNode, conforms_quantityNode hS hx]
    rcases x with n | l
    · simp [Range.fits, Range.decode]
    · cases l <;> simp [Range.fits, Range.decode]
  | text =>
    simp only [rangeShape, datatypeShape, conforms_or, conforms_datatype]
    rcases x with n | l
    · simp [Range.fits, Range.decode]
    · cases l <;> simp [Range.fits, Range.decode, Xsd.accepts]
  | date =>
    simp only [rangeShape, datatypeShape, conforms_datatype]
    rcases x with n | l
    · simp [Range.fits, Range.decode]
    · cases l <;> simp [Range.fits, Range.decode, Xsd.accepts]
  | dateTime =>
    simp only [rangeShape, datatypeShape, conforms_or, conforms_datatype]
    rcases x with n | l
    · simp [Range.fits, Range.decode]
    · cases l <;> simp [Range.fits, Range.decode, Xsd.accepts]
      rename_i t
      cases t.zoned <;> simp
  | dateTimeStamp =>
    simp only [rangeShape, datatypeShape, conforms_datatype]
    rcases x with n | l
    · simp [Range.fits, Range.decode]
    · cases l <;> simp [Range.fits, Range.decode, Xsd.accepts, and_comm]
  | datatypes allowed =>
    rw [rangeShape, conforms_anyOf, fits_datatypes]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, h⟩
      exact ⟨d, hd, (datatype_iff d).mp h⟩
    · rintro ⟨d, hd, h⟩
      exact ⟨_, ⟨d, hd, rfl⟩, (datatype_iff d).mpr h⟩
  | _ =>
    simp only [rangeShape, datatypeShape, conforms_datatype]
    rcases x with n | l
    · simp [Range.fits, Range.decode]
    · cases l <;> simp [Range.fits, Range.decode, Xsd.accepts]

theorem conforms_number {x : Value NodeId} :
    Conforms (render g iri) numberLiteral (object iri (.filled x)) ↔
      (∃ i, x = .lit (.integer i)) ∨ ∃ d, x = .lit (.decimal d) := by
  rcases x with n | a
  · simp [numberLiteral, conforms_or, conforms_datatype]
  · cases a <;> simp [numberLiteral, conforms_or, conforms_datatype, Xsd.accepts]

theorem conforms_date {x : Value NodeId} :
    Conforms (render g iri) (.datatype .date) (object iri (.filled x)) ↔
      ∃ d, x = .lit (.date d) ∧ d.valid = true := by
  rcases x with n | a
  · simp [conforms_datatype]
  · cases a <;> simp [conforms_datatype, Xsd.accepts]

theorem conforms_dateTime {x : Value NodeId} {zoned : Bool} :
    Conforms (render g iri) (.datatype (.dateTime zoned)) (object iri (.filled x)) ↔
      ∃ t, x = .lit (.dateTime t) ∧ t.valid = true ∧ t.zoned = zoned := by
  rcases x with n | a
  · simp [conforms_datatype]
  · cases a <;> simp [conforms_datatype, Xsd.accepts]

theorem isSome_of_before {strict : Bool} {x y : Value NodeId} (h : before strict x y = true) :
    (pairOrder? x y).isSome = true := by
  unfold before at h
  cases hp : pairOrder? x y with
  | none => simp [hp] at h
  | some o => rfl

theorem termBefore_eq {strict : Bool} {a b : Literal} {x y : Value NodeId}
    (h : literalOrder? a b = pairOrder? x y) :
    termBefore strict (.lit a : RTerm) (.lit b) = before strict x y := by
  simp only [termBefore, before, h]
  generalize pairOrder? x y = o
  cases o with
  | none => rfl
  | some o => cases o <;> rfl

theorem kind_before {k : Shape} (hk : k ∈ orderKinds) {x y : Value NodeId}
    (hx : Conforms (render g iri) k (object iri (.filled x)))
    (hy : Conforms (render g iri) k (object iri (.filled y))) (strict : Bool) :
    termBefore strict (object iri (.filled x)) (object iri (.filled y)) = before strict x y := by
  simp only [orderKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [conforms_number] at hx hy
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact termBefore_eq (by simp [literalOrder?, literalNumber?, pairOrder?, Literal.plain?,
        Literal.magnitude?])
  · rw [conforms_date] at hx hy
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨b, rfl, hb⟩ := hy
    exact termBefore_eq (by simp [literalOrder?, literalNumber?, pairOrder?, Literal.plain?,
      Literal.magnitude?, ha, hb])
  all_goals
    rw [conforms_dateTime] at hx hy
    obtain ⟨a, rfl, ha, -⟩ := hx
    obtain ⟨b, rfl, hb, -⟩ := hy
    exact termBefore_eq (by simp [literalOrder?, literalNumber?, pairOrder?, Literal.plain?,
      Literal.magnitude?, ha, hb])

theorem comparable_kind {x y : Value NodeId} (h : (pairOrder? x y).isSome = true) :
    ∃ k ∈ orderKinds, Conforms (render g iri) k (object iri (.filled y)) := by
  simp only [orderKinds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, conforms_number, conforms_date, conforms_dateTime]
  rcases x with n | a <;> rcases y with m | b
  all_goals try simp [pairOrder?] at h
  cases a <;> cases b <;> simp [Literal.plain?, Literal.magnitude?] at h ⊢
  all_goals (rename_i d; cases hd : d.valid <;> (try cases d.zoned) <;> simp_all)

theorem kind_left {k : Shape} (hk : k ∈ orderKinds) {x y : Value NodeId}
    (hy : Conforms (render g iri) k (object iri (.filled y)))
    (h : (pairOrder? x y).isSome = true) : Conforms (render g iri) k (object iri (.filled x)) := by
  simp only [orderKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [conforms_number] at hy ⊢
    rcases x with n | a
    · simp [pairOrder?] at h
    · rcases hy with ⟨i, rfl⟩ | ⟨d, rfl⟩ <;> cases a <;>
        simp [pairOrder?, Literal.plain?, Literal.magnitude?] at h ⊢
      all_goals (split at h <;> simp at h)
  · rw [conforms_date] at hy ⊢
    obtain ⟨d, rfl, hd⟩ := hy
    rcases x with n | a
    · simp [pairOrder?] at h
    · cases a <;> simp [pairOrder?, Literal.plain?, Literal.magnitude?, hd] at h ⊢
      all_goals (rename_i d'; cases hv : d'.valid <;> simp_all)
  all_goals
    rw [conforms_dateTime] at hy ⊢
    obtain ⟨d, rfl, hd, hz⟩ := hy
    rcases x with n | a
    · simp [pairOrder?] at h
    · cases a <;> simp [pairOrder?, Literal.plain?, Literal.magnitude?, hd] at h ⊢
      all_goals (rename_i d'; cases hv : d'.valid <;> simp_all [DateTime.cmp?])

theorem kind_right {k : Shape} (hk : k ∈ orderKinds) {x y : Value NodeId}
    (hx : Conforms (render g iri) k (object iri (.filled x)))
    (h : (pairOrder? x y).isSome = true) : Conforms (render g iri) k (object iri (.filled y)) := by
  simp only [orderKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [conforms_number] at hx ⊢
    rcases y with n | b
    · rcases hx with ⟨i, rfl⟩ | ⟨d, rfl⟩ <;> simp [pairOrder?] at h
    · rcases hx with ⟨i, rfl⟩ | ⟨d, rfl⟩ <;> cases b <;>
        simp [pairOrder?, Literal.plain?, Literal.magnitude?] at h ⊢
      all_goals (split at h <;> simp at h)
  · rw [conforms_date] at hx ⊢
    obtain ⟨d, rfl, hd⟩ := hx
    rcases y with n | b
    · simp [pairOrder?] at h
    · cases b <;> simp [pairOrder?, Literal.plain?, Literal.magnitude?, hd] at h ⊢
      all_goals (rename_i d'; cases hv : d'.valid <;> simp_all)
  all_goals
    rw [conforms_dateTime] at hx ⊢
    obtain ⟨d, rfl, hd, hz⟩ := hx
    rcases y with n | b
    · simp [pairOrder?] at h
    · cases b <;> simp [pairOrder?, Literal.plain?, Literal.magnitude?, hd] at h ⊢
      all_goals (rename_i d'; cases hv : d'.valid <;> simp_all [DateTime.cmp?])

section Focus
variable (hS : SchemaOk S) (hD : DataOk g iri) {u : Value NodeId} (hu : CellOk g (.filled u))
  {π : Leanonia.Path S.Property} (hπ : pathExportable π = true)
include hS hD hu hπ

theorem values_iff (s : Shape) (Q : Cell → Prop)
    (hQ : ∀ c, g.Reach π u c → CellOk g c → (Conforms (render g iri) s (object iri c) ↔ Q c))
    (y : RTerm) :
    (PathValue (render g iri) (exportPath S π) (object iri (.filled u)) y ∧
        Conforms (render g iri) s y) ↔
      ∃ c, (g.Reach π u c ∧ Q c) ∧ y = object iri c := by
  rw [path_iff hS hD π hπ u hu]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hs⟩
    exact ⟨c, ⟨hc, (hQ c hc (reach_ok hc hu)).mp hs⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hq⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, (hQ c hc (reach_ok hc hu)).mpr hq⟩

theorem count_iff (s : Shape) (Q : Cell → Prop)
    (hQ : ∀ c, g.Reach π u c → CellOk g c → (Conforms (render g iri) s (object iri c) ↔ Q c))
    (n : Nat) (mx : Option Nat) :
    Conforms (render g iri) (.count (exportPath S π) s n mx) (object iri (.filled u)) ↔
      Count.AtLeast n (fun c => g.Reach π u c ∧ Q c) ∧
        ∀ m, mx = some m → Count.AtMost m (fun c => g.Reach π u c ∧ Q c) := by
  have ht := fun k => transport hD (fun c hc => reach_ok hc.1 hu)
    (values_iff hS hD hu hπ s Q hQ) k
  simp only [Conforms]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(ht n).1.mp h1, fun m hm => (ht m).2.mp (h2 m hm)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(ht n).1.mpr h1, fun m hm => (ht m).2.mpr (h2 m hm)⟩

theorem all_iff (s : Shape) (Q : Cell → Prop)
    (hQ : ∀ c, g.Reach π u c → CellOk g c → (Conforms (render g iri) s (object iri c) ↔ Q c)) :
    Conforms (render g iri) (.all (exportPath S π) s) (object iri (.filled u)) ↔
      ∀ c, g.Reach π u c → Q c := by
  simp only [Conforms]
  simp only [path_iff hS hD π hπ u hu]
  constructor
  · intro h c hc
    exact (hQ c hc (reach_ok hc hu)).mp (h _ ⟨c, hc, rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩
    exact (hQ c hc (reach_ok hc hu)).mpr (h c hc)

theorem reach_values (y : RTerm) :
    PathValue (render g iri) (exportPath S π) (object iri (.filled u)) y ↔
      ∃ c, g.Reach π u c ∧ y = object iri c :=
  path_iff hS hD π hπ u hu y

theorem noFilled_iff :
    Conforms (render g iri) (noFilled (exportPath S π)) (object iri (.filled u)) ↔
      ∀ x, ¬ g.Reach π u (.filled x) := by
  rw [noFilled, count_iff hS hD hu hπ _ (fun c => ∃ x, c = .filled x)
    (fun c _ hc => conforms_filled hS hD hc)]
  simp only [Option.some.injEq, forall_eq', count_atMost_zero, count_atLeast_zero, true_and]
  constructor
  · intro h x hx
    exact h _ ⟨hx, x, rfl⟩
  · rintro h c ⟨hc, x, rfl⟩
    exact h x hc

theorem noVoidAt_iff :
    Conforms (render g iri) (noVoidAt (exportPath S π)) (object iri (.filled u)) ↔
      ∀ v, ¬ g.Reach π u (.void v) := by
  rw [noVoidAt, count_iff hS hD hu hπ _ (fun c => ∃ v, c = .void v)
    (fun c _ hc => conforms_void hS hD hc)]
  simp only [Option.some.injEq, forall_eq', count_atMost_zero, count_atLeast_zero, true_and]
  constructor
  · intro h v hv
    exact h _ ⟨hv, v, rfl⟩
  · rintro h c ⟨hc, v, rfl⟩
    exact h v hc

theorem sameKind_iff (p : S.Property) :
    Conforms (render g iri) (sameKind (exportPath S π) (S.propertyIri p)) (object iri (.filled u)) ↔
      ∃ k ∈ orderKinds, (∀ c, g.Reach π u c → Conforms (render g iri) k (object iri c)) ∧
        ∀ c, g.Reach (.prop p) u c → Conforms (render g iri) k (object iri c) := by
  have hV := fun k => all_iff hS hD hu hπ k _ (fun _ _ _ => Iff.rfl)
  have hW := fun k => all_iff hS hD hu (π := .prop p) rfl k _ (fun _ _ _ => Iff.rfl)
  simp only [exportPath] at hW
  rw [sameKind, conforms_anyOf]
  constructor
  · rintro ⟨_, hm, h⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    rw [conforms_and, hV, hW] at h
    exact ⟨k, hk, h⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨_, List.mem_map_of_mem hk, ?_⟩
    rw [conforms_and, hV, hW]
    exact h

theorem pairShape_iff (p : S.Property) (sure : Bool) (op : PairOp) (R : Prop)
    (hs : Conforms (render g iri) (pairShape (exportPath S π) (S.propertyIri p) false op)
      (object iri (.filled u)) ↔ R) :
    Conforms (render g iri) (pairShape (exportPath S π) (S.propertyIri p) sure op)
        (object iri (.filled u)) ↔
      R ∧ (sure = true → ∀ v, ¬ g.Reach π u (.void v) ∧
        ¬ g.Reach (.prop p) u (.void v)) := by
  cases sure with
  | false => simp [hs]
  | true =>
    have hW := noVoidAt_iff hS hD hu (π := .prop p) rfl
    simp only [exportPath] at hW
    have hsplit : pairShape (exportPath S π) (S.propertyIri p) true op =
        .and (pairShape (exportPath S π) (S.propertyIri p) false op)
          (.and (noVoidAt (exportPath S π)) (noVoidAt (.pred (S.propertyIri p)))) := by
      cases op <;> rfl
    rw [hsplit, conforms_and, conforms_and, hs, noVoidAt_iff hS hD hu hπ, hW]
    simp only [true_implies, forall_and]

theorem equals_iff (p : S.Property) (hV : Unmixed (g.Reach π u))
    (hW : Unmixed (g.Reach (.prop p) u)) :
    Conforms (render g iri) (pairShape (exportPath S π) (S.propertyIri p) false .equals)
        (object iri (.filled u)) ↔
      ∀ x, g.Reach π u (.filled x) ↔ g.Reach (.prop p) u (.filled x) := by
  have hW' := noFilled_iff hS hD hu (π := .prop p) rfl
  have hpv := fun y => reach_values hS hD hu (π := .prop p) rfl y
  simp only [exportPath] at hW' hpv
  simp only [pairShape, Bool.false_eq_true, ↓reduceIte, conforms_or, Conforms,
    noFilled_iff hS hD hu hπ, hW', reach_values hS hD hu hπ, hpv]
  constructor
  · rintro (⟨h1, h2⟩ | h) x
    · exact ⟨fun hx => absurd hx (h1 x), fun hx => absurd hx (h2 x)⟩
    · constructor
      · intro hx
        obtain ⟨c, hc, heq⟩ := (h _).mp ⟨_, hx, rfl⟩
        exact object_inj hD (reach_ok hx hu) (reach_ok hc hu) heq ▸ hc
      · intro hx
        obtain ⟨c, hc, heq⟩ := (h _).mpr ⟨_, hx, rfl⟩
        exact object_inj hD (reach_ok hx hu) (reach_ok hc hu) heq ▸ hc
  · intro h
    by_cases hf : ∃ x, g.Reach π u (.filled x)
    · have hf' : ∃ x, g.Reach (.prop p) u (.filled x) := hf.imp fun x hx => (h x).mp hx
      refine Or.inr fun y => ⟨?_, ?_⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨x, rfl⟩ := hV hf c hc
        exact ⟨_, (h x).mp hc, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨x, rfl⟩ := hW hf' c hc
        exact ⟨_, (h x).mpr hc, rfl⟩
    · exact Or.inl ⟨fun x hx => hf ⟨x, hx⟩, fun x hx => hf ⟨x, (h x).mpr hx⟩⟩

theorem disjoint_iff (p : S.Property) (hV : Unmixed (g.Reach π u)) :
    Conforms (render g iri) (pairShape (exportPath S π) (S.propertyIri p) false .disjoint)
        (object iri (.filled u)) ↔
      ∀ x, ¬ (g.Reach π u (.filled x) ∧ g.Reach (.prop p) u (.filled x)) := by
  have hW' := noFilled_iff hS hD hu (π := .prop p) rfl
  have hpv := fun y => reach_values hS hD hu (π := .prop p) rfl y
  simp only [exportPath] at hW' hpv
  simp only [pairShape, Bool.false_eq_true, ↓reduceIte, conforms_or, Conforms,
    noFilled_iff hS hD hu hπ, hW', reach_values hS hD hu hπ, hpv]
  constructor
  · rintro (h | h | h) x ⟨hx, hy⟩
    · exact h x hx
    · exact h x hy
    · exact h _ ⟨⟨_, hx, rfl⟩, ⟨_, hy, rfl⟩⟩
  · intro h
    by_cases hf : ∃ x, g.Reach π u (.filled x)
    · by_cases hf' : ∃ x, g.Reach (.prop p) u (.filled x)
      · refine Or.inr (Or.inr ?_)
        rintro y ⟨⟨c, hc, rfl⟩, ⟨c', hc', heq⟩⟩
        obtain ⟨x, rfl⟩ := hV hf c hc
        have := object_inj hD (reach_ok hc hu) (reach_ok hc' hu) heq
        exact h x ⟨hc, this ▸ hc'⟩
      · exact Or.inr (Or.inl fun x hx => hf' ⟨x, hx⟩)
    · exact Or.inl fun x hx => hf ⟨x, hx⟩

theorem order_iff (p : S.Property) (strict : Bool) (hV : Unmixed (g.Reach π u))
    (hW : Unmixed (g.Reach (.prop p) u)) :
    (Conforms (render g iri) (noFilled (exportPath S π)) (object iri (.filled u)) ∨
      Conforms (render g iri) (noFilled (.pred (S.propertyIri p))) (object iri (.filled u)) ∨
      Conforms (render g iri) (sameKind (exportPath S π) (S.propertyIri p))
          (object iri (.filled u)) ∧
        ∀ y z, PathValue (render g iri) (exportPath S π) (object iri (.filled u)) y →
          PathValue (render g iri) (.pred (S.propertyIri p)) (object iri (.filled u)) z →
            termBefore strict y z = true) ↔
      ∀ x y, g.Reach π u (.filled x) → g.Reach (.prop p) u (.filled y) →
        before strict x y = true := by
  have hW' := noFilled_iff hS hD hu (π := .prop p) rfl
  have hpv := fun y => reach_values hS hD hu (π := .prop p) rfl y
  simp only [exportPath] at hW' hpv
  rw [noFilled_iff hS hD hu hπ, hW', sameKind_iff hS hD hu hπ p]
  simp only [reach_values hS hD hu hπ, hpv]
  constructor
  · rintro (h | h | ⟨⟨k, hk, hkV, hkW⟩, h⟩) x y hx hy
    · exact absurd hx (h x)
    · exact absurd hy (h y)
    · rw [← kind_before hk (hkV _ hx) (hkW _ hy) strict]
      exact h _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
  · intro h
    by_cases hf : ∃ x, g.Reach π u (.filled x)
    · by_cases hf' : ∃ y, g.Reach (.prop p) u (.filled y)
      · obtain ⟨x0, hx0⟩ := hf
        obtain ⟨y0, hy0⟩ := hf'
        have h0 := isSome_of_before (h x0 y0 hx0 hy0)
        obtain ⟨k, hk, hky0⟩ := comparable_kind (g := g) (iri := iri) h0
        have hkx0 := kind_left hk hky0 h0
        have hx : ∀ x, g.Reach π u (.filled x) →
            Conforms (render g iri) k (object iri (.filled x)) :=
          fun x hc => kind_left hk hky0 (isSome_of_before (h x y0 hc hy0))
        have hy : ∀ y, g.Reach (.prop p) u (.filled y) →
            Conforms (render g iri) k (object iri (.filled y)) :=
          fun y hc => kind_right hk hkx0 (isSome_of_before (h x0 y hx0 hc))
        refine Or.inr (Or.inr ⟨⟨k, hk, ?_, ?_⟩, ?_⟩)
        · intro c hc
          obtain ⟨x, rfl⟩ := hV ⟨x0, hx0⟩ c hc
          exact hx x hc
        · intro c hc
          obtain ⟨y, rfl⟩ := hW ⟨y0, hy0⟩ c hc
          exact hy y hc
        · rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
          obtain ⟨x, rfl⟩ := hV ⟨x0, hx0⟩ c hc
          obtain ⟨y, rfl⟩ := hW ⟨y0, hy0⟩ c' hc'
          rw [kind_before hk (hx x hc) (hy y hc') strict]
          exact h x y hc hc'
      · exact Or.inr (Or.inl fun y hy => hf' ⟨y, hy⟩)
    · exact Or.inl fun x hx => hf ⟨x, hx⟩

theorem lessThan_iff (p : S.Property) (hV : Unmixed (g.Reach π u))
    (hW : Unmixed (g.Reach (.prop p) u)) :
    Conforms (render g iri) (pairShape (exportPath S π) (S.propertyIri p) false .lessThan)
        (object iri (.filled u)) ↔
      ∀ x y, g.Reach π u (.filled x) → g.Reach (.prop p) u (.filled y) →
        before true x y = true := by
  simp only [pairShape, Bool.false_eq_true, ↓reduceIte, conforms_or, Conforms]
  exact order_iff hS hD hu hπ p true hV hW

theorem lessThanOrEquals_iff (p : S.Property) (hV : Unmixed (g.Reach π u))
    (hW : Unmixed (g.Reach (.prop p) u)) :
    Conforms (render g iri) (pairShape (exportPath S π) (S.propertyIri p) false .lessThanOrEquals)
        (object iri (.filled u)) ↔
      ∀ x y, g.Reach π u (.filled x) → g.Reach (.prop p) u (.filled y) →
        before false x y = true := by
  simp only [pairShape, Bool.false_eq_true, ↓reduceIte, conforms_or, Conforms]
  exact order_iff hS hD hu hπ p false hV hW

end Focus

theorem shape_each (hS : SchemaOk S) (hD : DataOk g iri) (s : Shape) (R : Value NodeId → Prop)
    (c : Cell) (hc : CellOk g c)
    (hs : ∀ x, c = .filled x → (Conforms (render g iri) s (object iri (.filled x)) ↔ R x)) :
    Conforms (render g iri) (.or unknownShape (.or absentShape (.or voidShape s))) (object iri c) ↔
      ∀ x, c = .filled x → R x := by
  simp only [conforms_or, conforms_unknown hS hD hc, conforms_absent hD hc, conforms_void hS hD hc]
  rcases c with x | u | _ | v
  · rw [hs x rfl]
    simp
  all_goals simp

theorem shape_mayMatch (hS : SchemaOk S) (hD : DataOk g iri) (s : Shape) (R : Value NodeId → Prop)
    (c : Cell) (hc : CellOk g c)
    (hs : ∀ x, c = .filled x → (Conforms (render g iri) s (object iri (.filled x)) ↔ R x)) :
    Conforms (render g iri)
        (.and (.not absentShape) (.or unknownShape (.or voidShape s))) (object iri c) ↔
      match (generalizing := false) c with
      | .filled x => R x
      | .unknown _ => True
      | .absent => False
      | .void _ => false = false := by
  simp only [conforms_and, conforms_not, conforms_or, conforms_unknown hS hD hc,
    conforms_absent hD hc, conforms_void hS hD hc]
  rcases c with x | u | _ | v
  · rw [hs x rfl]
    simp
  all_goals simp

theorem shape_passes (hS : SchemaOk S) (hD : DataOk g iri) (s : Shape) (R : Value NodeId → Prop)
    (c : Cell) (hc : CellOk g c)
    (hs : ∀ x, c = .filled x → (Conforms (render g iri) s (object iri (.filled x)) ↔ R x)) :
    Conforms (render g iri) (.and filledShape s) (object iri c) ↔
      match (generalizing := false) c with
      | .filled x => R x
      | .void _ => false = true
      | _ => False := by
  rw [conforms_and, conforms_filled hS hD hc]
  rcases c with x | u | _ | v
  · rw [hs x rfl]
    simp
  all_goals simp

theorem shape_eachSettled (hS : SchemaOk S) (hD : DataOk g iri) (s : Shape)
    (R : Value NodeId → Prop) (c : Cell) (hc : CellOk g c)
    (hs : ∀ x, c = .filled x → (Conforms (render g iri) s (object iri (.filled x)) ↔ R x)) :
    Conforms (render g iri) (.or unknownShape (.or absentShape (.and filledShape s)))
        (object iri c) ↔
      (∀ x, c = .filled x → R x) ∧ ∀ v, c ≠ .void v := by
  rw [conforms_or, conforms_or, conforms_unknown hS hD hc, conforms_absent hD hc,
    shape_passes hS hD s R c hc hs]
  rcases c with x | u | _ | v <;> simp

theorem shape_passesOrUnknown (hS : SchemaOk S) (hD : DataOk g iri) (s : Shape)
    (R : Value NodeId → Prop) (c : Cell) (hc : CellOk g c)
    (hs : ∀ x, c = .filled x → (Conforms (render g iri) s (object iri (.filled x)) ↔ R x)) :
    Conforms (render g iri) (.or unknownShape (.and filledShape s)) (object iri c) ↔
      match (generalizing := false) c with
      | .filled x => R x
      | .unknown _ => True
      | .absent => False
      | .void _ => true = false := by
  rw [conforms_or, conforms_unknown hS hD hc, shape_passes hS hD s R c hc hs]
  rcases c with x | u | _ | v <;> simp

theorem shape_passesOrVoid (hS : SchemaOk S) (hD : DataOk g iri) (s : Shape)
    (R : Value NodeId → Prop) (c : Cell) (hc : CellOk g c)
    (hs : ∀ x, c = .filled x → (Conforms (render g iri) s (object iri (.filled x)) ↔ R x)) :
    Conforms (render g iri) (.or voidShape (.and filledShape s)) (object iri c) ↔
      match (generalizing := false) c with
      | .filled x => R x
      | .void _ => true = true
      | _ => False := by
  rw [conforms_or, conforms_void hS hD hc, shape_passes hS hD s R c hc hs]
  rcases c with x | u | _ | v <;> simp

theorem testNested_eq {C P : Type} :
    ∀ t : Test C P, testNested t = t.valueTests.flatMap valueNested
  | .each _ | .minCountOf _ _ | .maxCountOf _ _ => by simp [testNested, Test.valueTests]
  | .not t => by simpa [testNested, Test.valueTests] using testNested_eq t
  | .stated | .minCount _ | .maxCount _ | .consistent | .equals _ | .disjoint _ | .lessThan _
  | .lessThanOrEquals _ => by simp [testNested, Test.valueTests]

mutual

theorem value_iff (hS : SchemaOk S) (hD : DataOk g iri) {r : Rule S.Class S.Property}
    (hrule : r ∈ S.allRules) :
    ∀ (t : ValueTest S.Class S.Property) (sure : Bool) (x : Value NodeId),
      t.listed.any Value.isQuantity = false → valueExportable t = true → CellOk g (.filled x) →
      (t.measures = true → Named iri (· = .filled x)) →
      (∀ u ∈ valueProperties t, Nested g r (u.1, u.2, x)) →
      (Conforms (render g iri) (valueShape S sure t) (object iri (.filled x)) ↔
        t.Reads (g.frame iri) sure x)
  | .isA c, _, _, _, _, hx, _, _ => isA_iff hS hD hx c
  | .fits range, _, _, _, _, hx, _, _ => range_iff hS hD hx range
  | .unitIn us, _, x, _, _, hx, _, _ => by
    rw [valueShape, conforms_unitIn hS hx]
    rcases x with n | l
    · simp [ValueTest.Reads, ValueTest.atom]
    · simp only [ValueTest.Reads, ValueTest.atom]
      cases hu : l.unit? <;> simp [hu]
  | .atLeast k, _, _, _, _, hx, _, _ => compare_iff hS hx .minInclusive k
  | .atMost k, _, _, _, _, hx, _, _ => compare_iff hS hx .maxInclusive k
  | .greaterThan k, _, _, _, _, hx, _, _ => compare_iff hS hx .minExclusive k
  | .lessThan k, _, _, _, _, hx, _, _ => compare_iff hS hx .maxExclusive k
  | .oneOf values, _, x, ht, _, _, _, _ => by
    simp only [ValueTest.listed, List.any_eq_false] at ht
    simp only [valueShape, Conforms, ValueTest.Reads, ValueTest.atom, Graph.frame,
      List.contains_iff_mem]
    rcases x with n | l
    · constructor
      · rintro ⟨v, hv, h⟩
        rcases v with i | l <;> simp [object, Term.ofValue] at h
        subst h; simpa [Value.map] using hv
      · intro h
        exact ⟨_, h, rfl⟩
    · constructor
      · rintro ⟨v, hv, h⟩
        rcases v with i | l'
        · cases l <;> simp [object, litObject, Term.ofValue] at h
        · have hc := ht _ hv
          cases l <;> cases l' <;> simp_all [object, litObject, Term.ofValue, Value.isQuantity,
            Value.map]
      · intro h
        have hc := ht _ h
        refine ⟨_, h, ?_⟩
        cases l <;> simp_all [object, litObject, Term.ofValue, Value.isQuantity, Value.map]
  | .minLength n, _, _, _, _, _, hw, _ => by
    simp [valueShape, Conforms, ValueTest.Reads, ValueTest.atom, Graph.frame,
      stringTest_eq (hw rfl), Option.any_eq_true]
  | .maxLength n, _, _, _, _, _, hw, _ => by
    simp [valueShape, Conforms, ValueTest.Reads, ValueTest.atom, Graph.frame,
      stringTest_eq (hw rfl), Option.any_eq_true]
  | .pattern allowed min max, _, _, _, _, _, hw, _ => by
    simp [valueShape, Conforms, ValueTest.Reads, ValueTest.atom, Graph.frame,
      stringTest_eq (hw rfl), Option.any_eq_true, Option.all_eq_true, inSet, and_assoc]
  | .not t, sure, x, ht, hv, hx, hw, hN => by
    simp only [ValueTest.listed] at ht
    simp only [valueProperties] at hN
    simp only [valueShape, conforms_not, ValueTest.Reads]
    exact not_congr (value_iff hS hD hrule t (!sure) x ht hv hx hw hN)
  | .and a b, sure, x, ht, hv, hx, hw, hN => by
    simp only [ValueTest.listed, List.any_append, Bool.or_eq_false_iff] at ht
    simp only [valueExportable, valueNested, List.all_append, Bool.and_eq_true] at hv
    simp only [valueProperties, List.mem_append] at hN
    simp only [valueShape, conforms_and, ValueTest.Reads]
    exact and_congr
      (value_iff hS hD hrule a sure x ht.1 hv.1 hx (fun h => hw (by simp [ValueTest.measures, h]))
        fun u hu => hN u (Or.inl hu))
      (value_iff hS hD hrule b sure x ht.2 hv.2 hx (fun h => hw (by simp [ValueTest.measures, h]))
        fun u hu => hN u (Or.inr hu))
  | .or a b, sure, x, ht, hv, hx, hw, hN => by
    simp only [ValueTest.listed, List.any_append, Bool.or_eq_false_iff] at ht
    simp only [valueExportable, valueNested, List.all_append, Bool.and_eq_true] at hv
    simp only [valueProperties, List.mem_append] at hN
    simp only [valueShape, conforms_or, ValueTest.Reads]
    exact or_congr
      (value_iff hS hD hrule a sure x ht.1 hv.1 hx (fun h => hw (by simp [ValueTest.measures, h]))
        fun u hu => hN u (Or.inl hu))
      (value_iff hS hD hrule b sure x ht.2 hv.2 hx (fun h => hw (by simp [ValueTest.measures, h]))
        fun u hu => hN u (Or.inr hu))
  | .property path t, sure, x, ht, hv, hx, _, hN => by
    simp only [ValueTest.listed] at ht
    simp only [valueExportable, valueNested, List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨hp, hn⟩ := hv
    rw [testNested_eq] at hn
    have hx' : Nested g r (path, t, x) := hN (path, t) (by simp [valueProperties])
    simp only [valueShape, conforms_node, ValueTest.Reads]
    exact test_iff hS hD hrule t sure path hp x hx ht
      (fun op q h => ⟨(hD.compared r hrule path t x hx' op q h path (by simp)).1,
        (hD.compared r hrule path t x hx' op q h (.prop q) (by simp)).1⟩)
      ((hD.measured r hrule).1 path t x hx')
      (fun u hu => List.all_eq_true.mpr fun a ha =>
        List.all_eq_true.mp hn a (List.mem_flatMap.mpr ⟨u, hu, ha⟩))
      fun u hu w hw y hy => .property hx' hu hw hy

theorem test_iff (hS : SchemaOk S) (hD : DataOk g iri) {r : Rule S.Class S.Property}
    (hrule : r ∈ S.allRules) :
    ∀ (t : Test S.Class S.Property) (sure : Bool) (π : Leanonia.Path S.Property),
      pathExportable π = true → ∀ (z : Value NodeId), CellOk g (.filled z) →
      t.listed.any Value.isQuantity = false →
      (∀ op p, comparison? t = some (op, p) →
        Unmixed (g.Reach π z) ∧ Unmixed (g.Reach (.prop p) z)) →
      (t.valueTests.any ValueTest.measures = true → Named iri (g.Reach π z)) →
      (∀ u ∈ t.valueTests, valueExportable u = true) →
      (∀ u ∈ t.valueTests, ∀ w ∈ valueProperties u, ∀ y, g.Reach π z (.filled y) →
        Nested g r (w.1, w.2, y)) →
      (Conforms (render g iri) (testShape S (exportPath S π) sure t) (object iri (.filled z)) ↔
        t.Reads (g.frame iri) sure z (g.Reach π z))
  | .stated, _, π, hπ, z, hz, _, _, _, _, _ => by
    rw [testShape, count_iff hS hD hz hπ .any (fun _ => True) (fun _ _ _ => Iff.rfl)]
    simp [Test.Reads, count_atLeast_one]
  | .minCount n, false, π, hπ, z, hz, _, _, _, _, _ => by
    simp only [testShape, Bool.false_eq_true, ↓reduceIte]
    rw [count_iff hS hD hz hπ _ (fun c => Slot.promisesValue c = true)
      (fun _ _ hc => conforms_promisesValue hD hc)]
    simp [Test.Reads]
  | .minCount n, true, π, hπ, z, hz, _, _, _, _, _ => by
    simp only [testShape, ↓reduceIte]
    rw [count_iff hS hD hz hπ _ (fun c => Slot.hasValue c = true)
      (fun _ _ hc => conforms_hasValue hS hD hc)]
    simp [Test.Reads]
  | .maxCount n, false, π, hπ, z, hz, _, _, _, _, _ => by
    simp only [testShape, Bool.false_eq_true, ↓reduceIte]
    rw [count_iff hS hD hz hπ _ (fun c => Slot.hasValue c = true)
      (fun _ _ hc => conforms_hasValue hS hD hc)]
    simp [Test.Reads, count_atLeast_zero]
  | .maxCount n, true, π, hπ, z, hz, _, _, _, _, _ => by
    simp only [testShape, ↓reduceIte]
    rw [count_iff hS hD hz hπ _ (fun c => Slot.promisesValue c = true)
      (fun _ _ hc => conforms_promisesValue hD hc)]
    simp [Test.Reads, count_atLeast_zero]
  | .each t, false, π, hπ, z, hz, ht, _, hM, hV, hN => by
    simp only [Test.listed] at ht
    have hv := hV t (by simp [Test.valueTests])
    simp only [testShape, Bool.false_eq_true, ↓reduceIte]
    rw [all_iff hS hD hz hπ _ _ (fun c hr hc => shape_each hS hD (valueShape S false t)
      (t.Reads (g.frame iri) false) c hc fun x hcx => by
        subst hcx
        exact value_iff hS hD hrule t false x ht hv hc (fun hm =>
          (hM (by simp [Test.valueTests, hm])).at hr)
          fun w hw => hN t (by simp [Test.valueTests]) w hw x hr)]
    simp only [Test.Reads, Bool.false_eq_true, ite_false]
    constructor
    · intro h x hx
      exact h _ hx x rfl
    · rintro h c hc x rfl
      exact h x hc
  | .each t, true, π, hπ, z, hz, ht, _, hM, hV, hN => by
    simp only [Test.listed] at ht
    have hv := hV t (by simp [Test.valueTests])
    simp only [testShape, ↓reduceIte]
    rw [all_iff hS hD hz hπ _ _ (fun c hr hc => shape_eachSettled hS hD (valueShape S true t)
      (t.Reads (g.frame iri) true) c hc fun x hcx => by
        subst hcx
        exact value_iff hS hD hrule t true x ht hv hc (fun hm =>
          (hM (by simp [Test.valueTests, hm])).at hr)
          fun w hw => hN t (by simp [Test.valueTests]) w hw x hr)]
    simp only [Test.Reads, ↓reduceIte]
    constructor
    · intro h
      exact ⟨fun x hx => (h _ hx).1 x rfl, fun v hv => (h _ hv).2 v rfl⟩
    · rintro ⟨h1, h2⟩ c hc
      exact ⟨fun x hx => h1 x (hx ▸ hc), fun v hv => h2 v (hv ▸ hc)⟩
  | .minCountOf n t, false, π, hπ, z, hz, ht, _, hM, hV, hN => by
    simp only [Test.listed] at ht
    have hv := hV t (by simp [Test.valueTests])
    simp only [testShape, Bool.false_eq_true, ↓reduceIte]
    rw [count_iff hS hD hz hπ _ _ (fun c hr hc => shape_mayMatch hS hD (valueShape S false t)
      (t.Reads (g.frame iri) false) c hc fun x hcx => by
        subst hcx
        exact value_iff hS hD hrule t false x ht hv hc (fun hm =>
          (hM (by simp [Test.valueTests, hm])).at hr)
          fun w hw => hN t (by simp [Test.valueTests]) w hw x hr)]
    exact ⟨fun h => h.1, fun h => ⟨h, fun m hm => by cases hm⟩⟩
  | .minCountOf n t, true, π, hπ, z, hz, ht, _, hM, hV, hN => by
    simp only [Test.listed] at ht
    have hv := hV t (by simp [Test.valueTests])
    simp only [testShape, ↓reduceIte]
    rw [count_iff hS hD hz hπ _ _ (fun c hr hc => shape_passesOrUnknown hS hD
      (valueShape S true t) (t.Reads (g.frame iri) true) c hc fun x hcx => by
        subst hcx
        exact value_iff hS hD hrule t true x ht hv hc (fun hm =>
          (hM (by simp [Test.valueTests, hm])).at hr)
          fun w hw => hN t (by simp [Test.valueTests]) w hw x hr)]
    exact ⟨fun h => h.1, fun h => ⟨h, fun m hm => by cases hm⟩⟩
  | .maxCountOf n t, false, π, hπ, z, hz, ht, _, hM, hV, hN => by
    simp only [Test.listed] at ht
    have hv := hV t (by simp [Test.valueTests])
    simp only [testShape, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [count_iff hS hD hz hπ _ _ (fun c hr hc => shape_passes hS hD (valueShape S true t)
      (t.Reads (g.frame iri) true) c hc fun x hcx => by
        subst hcx
        exact value_iff hS hD hrule t true x ht hv hc (fun hm =>
          (hM (by simp [Test.valueTests, hm])).at hr)
          fun w hw => hN t (by simp [Test.valueTests]) w hw x hr)]
    exact ⟨fun h => h.2 n rfl, fun h => ⟨count_atLeast_zero, fun m hm => by cases hm; exact h⟩⟩
  | .maxCountOf n t, true, π, hπ, z, hz, ht, _, hM, hV, hN => by
    simp only [Test.listed] at ht
    have hv := hV t (by simp [Test.valueTests])
    simp only [testShape, ↓reduceIte, Bool.not_true]
    rw [count_iff hS hD hz hπ _ _ (fun c hr hc => shape_passesOrVoid hS hD (valueShape S false t)
      (t.Reads (g.frame iri) false) c hc fun x hcx => by
        subst hcx
        exact value_iff hS hD hrule t false x ht hv hc (fun hm =>
          (hM (by simp [Test.valueTests, hm])).at hr)
          fun w hw => hN t (by simp [Test.valueTests]) w hw x hr)]
    exact ⟨fun h => h.2 n rfl, fun h => ⟨count_atLeast_zero, fun m hm => by cases hm; exact h⟩⟩
  | .consistent, false, π, hπ, z, hz, _, _, _, _, _ => by
    simp only [testShape, Bool.false_eq_true, ↓reduceIte]
    rw [conforms_or,
      count_iff hS hD hz hπ _ (fun c => ∃ x, c = .filled x) (fun c _ hc => conforms_filled hS hD hc),
      count_iff hS hD hz hπ _ (fun c => Slot.isMarker c = true)
        (fun c _ hc => conforms_marker hS hD hc)]
    simp only [Test.Reads, Bool.false_eq_true, ite_false, Option.some.injEq, forall_eq',
      count_atMost_zero]
    simp only [count_atLeast_zero, true_and]
    constructor
    · rintro (h | h) ⟨⟨x, hx⟩, m, hm, hmk⟩
      · exact h _ ⟨hx, x, rfl⟩
      · exact h m ⟨hm, hmk⟩
    · intro h
      by_cases hf : ∃ x, g.Reach π z (.filled x)
      · refine Or.inr fun m ⟨hm, hmk⟩ => h ⟨hf, m, hm, hmk⟩
      · refine Or.inl fun c ⟨hc, x, hx⟩ => hf ⟨x, hx ▸ hc⟩
  | .consistent, true, π, hπ, z, hz, _, _, _, _, _ => by
    simp only [testShape, ↓reduceIte]
    rw [conforms_or,
      count_iff hS hD hz hπ _ (fun c => (∃ x, c = .filled x) ∨ ∃ v, c = .void v)
        (fun c _ hc => conforms_unmarked hS hD hc),
      count_iff hS hD hz hπ _ (fun c => Slot.isMarker c = true)
        (fun c _ hc => conforms_marker hS hD hc)]
    simp only [Test.Reads, ↓reduceIte, Option.some.injEq, forall_eq', count_atMost_zero]
    simp only [count_atLeast_zero, true_and]
    constructor
    · rintro (h | h) ⟨hf, m, hm, hmk⟩
      · rcases hf with ⟨x, hx⟩ | ⟨v, hv⟩
        · exact h _ ⟨hx, Or.inl ⟨x, rfl⟩⟩
        · exact h _ ⟨hv, Or.inr ⟨v, rfl⟩⟩
      · exact h m ⟨hm, hmk⟩
    · intro h
      by_cases hf : (∃ x, g.Reach π z (.filled x)) ∨ ∃ v, g.Reach π z (.void v)
      · exact Or.inr fun m ⟨hm, hmk⟩ => h ⟨hf, m, hm, hmk⟩
      · refine Or.inl fun c ⟨hc, hq⟩ => hf ?_
        rcases hq with ⟨x, rfl⟩ | ⟨v, rfl⟩
        · exact Or.inl ⟨x, hc⟩
        · exact Or.inr ⟨v, hc⟩
  | .equals p, sure, π, hπ, z, hz, _, hU, _, _, _ => by
    obtain ⟨hV, hW⟩ := hU _ _ rfl
    rw [testShape, pairShape_iff hS hD hz hπ p sure _ _ (equals_iff hS hD hz hπ p hV hW)]
    simp only [Test.Reads, Graph.frame]
  | .disjoint p, sure, π, hπ, z, hz, _, hU, _, _, _ => by
    obtain ⟨hV, -⟩ := hU _ _ rfl
    rw [testShape, pairShape_iff hS hD hz hπ p sure _ _ (disjoint_iff hS hD hz hπ p hV)]
    simp only [Test.Reads, Graph.frame]
  | .lessThan p, sure, π, hπ, z, hz, _, hU, _, _, _ => by
    obtain ⟨hV, hW⟩ := hU _ _ rfl
    rw [testShape, pairShape_iff hS hD hz hπ p sure _ _ (lessThan_iff hS hD hz hπ p hV hW)]
    simp only [Test.Reads, Graph.frame]
  | .lessThanOrEquals p, sure, π, hπ, z, hz, _, hU, _, _, _ => by
    obtain ⟨hV, hW⟩ := hU _ _ rfl
    rw [testShape,
      pairShape_iff hS hD hz hπ p sure _ _ (lessThanOrEquals_iff hS hD hz hπ p hV hW)]
    simp only [Test.Reads, Graph.frame]
  | .not t, sure, π, hπ, z, hz, ht, hU, hM, hV, hN => by
    simp only [Test.listed] at ht
    simp only [testShape, conforms_not, Test.Reads]
    exact not_congr (test_iff hS hD hrule t (!sure) π hπ z hz ht hU hM hV hN)

end

theorem cond_iff (hS : SchemaOk S) (hD : DataOk g iri) {r : Rule S.Class S.Property}
    (hrule : r ∈ S.allRules) (w : Condition S.Class S.Property)
    (hw : conditionExportable w = true) (hl : w.listed.any Value.isQuantity = false) {e : NodeId}
    (he : HasNode g e)
    (hM : ∀ u ∈ w.pathTests, u.2.measures = true → Named iri (g.Reach u.1 (.node e)))
    (hV : ∀ u ∈ w.pathTests, valueExportable u.2 = true)
    (hN : ∀ u ∈ w.pathTests, ∀ v ∈ valueProperties u.2, ∀ y, g.Reach u.1 (.node e) (.filled y) →
      Nested g r (v.1, v.2, y)) (sure : Bool) :
    Conforms (render g iri) (conditionShape S sure w) (.node (.iri (iri e))) ↔
      g.When iri sure w e := by
  induction w generalizing sure with
  | always => simp [conditionShape, Conforms, Graph.When]
  | is c =>
    rw [conditionShape, show (Term.node (.iri (iri e)) : RTerm) = object iri (.filled (.node e)) from rfl,
      isA_iff hS hD (Or.inr ⟨e, rfl, he⟩) c]
    simp [ValueTest.atom, Graph.When]
  | some path t =>
    simp only [conditionExportable] at hw
    simp only [Condition.listed] at hl
    have hv := hV (path, t) (by simp [Condition.pathTests])
    rw [conditionShape,
      show (Term.node (.iri (iri e)) : RTerm) = object iri (.filled (.node e)) from rfl, count_iff hS hD (Or.inr ⟨e, rfl, he⟩) hw _ _ (fun c hr hc => shape_passes hS hD
        (valueShape S sure t) (t.Reads (g.frame iri) sure) c hc fun x hcx => by
          subst hcx
          exact value_iff hS hD hrule t sure x hl hv hc
            (fun hm => (hM (path, t) (by simp [Condition.pathTests]) hm).at hr)
            fun v hv' => hN (path, t) (by simp [Condition.pathTests]) v hv' x hr)]
    simp only [count_atLeast_one, reduceCtorEq, false_implies, implies_true, and_true, Graph.When]
    constructor
    · rintro ⟨c, hc, hp⟩
      rcases c with x | u | _ | v
      · exact ⟨x, hc, hp⟩
      all_goals cases hp
    · rintro ⟨x, hc, hp⟩
      exact ⟨_, hc, hp⟩
  | not c ih =>
    simp only [conditionExportable] at hw
    simp only [Condition.listed] at hl
    simp only [conditionShape, conforms_not, Graph.When]
    exact not_congr (ih hw hl hM hV hN (!sure))
  | and a b iha ihb =>
    simp only [conditionExportable, Bool.and_eq_true] at hw
    simp only [Condition.listed, List.any_append, Bool.or_eq_false_iff] at hl
    simp [conditionShape, conforms_and, Graph.When,
      iha hw.1 hl.1 (fun u hu => hM u (by simp [Condition.pathTests, hu]))
        (fun u hu => hV u (by simp [Condition.pathTests, hu]))
        (fun u hu => hN u (by simp [Condition.pathTests, hu])) sure,
      ihb hw.2 hl.2 (fun u hu => hM u (by simp [Condition.pathTests, hu]))
        (fun u hu => hV u (by simp [Condition.pathTests, hu]))
        (fun u hu => hN u (by simp [Condition.pathTests, hu])) sure]
  | or a b iha ihb =>
    simp only [conditionExportable, Bool.and_eq_true] at hw
    simp only [Condition.listed, List.any_append, Bool.or_eq_false_iff] at hl
    simp [conditionShape, conforms_or, Graph.When,
      iha hw.1 hl.1 (fun u hu => hM u (by simp [Condition.pathTests, hu]))
        (fun u hu => hV u (by simp [Condition.pathTests, hu]))
        (fun u hu => hN u (by simp [Condition.pathTests, hu])) sure,
      ihb hw.2 hl.2 (fun u hu => hM u (by simp [Condition.pathTests, hu]))
        (fun u hu => hV u (by simp [Condition.pathTests, hu]))
        (fun u hu => hN u (by simp [Condition.pathTests, hu])) sure]

theorem targets_hasNode {T : Leanonia.Target S.Class S.Property} {e : NodeId}
    (h : g.Targets T e) : HasNode g e := by
  cases T with
  | classes cs =>
    obtain ⟨c, -, hc⟩ := h
    obtain ⟨k, hk, -⟩ := (Graph.hasType_iff g e c).mp hc
    exact HasNode.type hk
  | subjectsOf p =>
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
    exact HasNode.subject (mem_cellRows.mpr hc)
  | objectsOf p =>
    obtain ⟨s, hs⟩ := h
    exact Or.inr ⟨s, p, hs⟩

theorem body_iff (hS : SchemaOk S) (hD : DataOk g iri) {r : Rule S.Class S.Property}
    (hrule : r ∈ S.allRules) {e : NodeId} (he : g.Targets r.target e) :
    Conforms (render g iri) (ruleBody S r) (.node (.iri (iri e))) ↔ g.Holds iri r e := by
  have hr := hS.paths r hrule
  have hl := hS.values r hrule
  simp only [ruleExportable, Bool.and_eq_true, List.all_eq_true] at hr
  simp only [Rule.listed, List.any_append, Bool.or_eq_false_iff] at hl
  obtain ⟨⟨hπ, hw⟩, hV⟩ := hr
  have hn := targets_hasNode he
  have he' : Nested g r (r.path, r.test, .node e) := .target he
  have htest : Conforms (render g iri) (testShape S (exportPath S r.path) false r.test)
      (.node (.iri (iri e))) ↔ r.test.Holds (g.frame iri) (.node e) (g.Reach r.path (.node e)) :=
    test_iff hS hD hrule r.test false r.path hπ (.node e) (Or.inr ⟨e, rfl, hn⟩) hl.1
      (fun op p hc => ⟨(hD.compared r hrule _ _ _ he' op p hc r.path (by simp)).1,
        (hD.compared r hrule _ _ _ he' op p hc (.prop p) (by simp)).1⟩)
      ((hD.measured r hrule).1 _ _ _ he')
      (fun u hu => hV (r.path, u) (by simp [Rule.pathTests, hu]))
      fun u hu w hw y hy => .property he' hu hw hy
  have hcond := cond_iff hS hD hrule r.when hw hl.2 hn ((hD.measured r hrule).2 e he)
    (fun u hu => hV u (by simp [Rule.pathTests, hu])) (fun u hu v hv y hy => .condition he hu hv hy)
    true
  unfold ruleBody Graph.Holds
  split
  · rename_i h
    rw [htest]
    simp [h, Graph.When]
  · rw [conforms_or, conforms_not, hcond, htest]
    constructor
    · rintro (h | h) hw
      · exact absurd hw h
      · exact h
    · intro h
      by_cases hw : g.When iri true r.when e
      · exact Or.inr (h hw)
      · exact Or.inl hw

theorem focus_of_targets (hS : SchemaOk S) {T : Leanonia.Target S.Class S.Property} {e : NodeId}
    (h : g.Targets T e) :
    ∃ T' ∈ exportTarget S T, Focus (render g iri) T' (.node (.iri (iri e))) := by
  cases T with
  | classes cs =>
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨k, hk, hkc⟩ := (Graph.hasType_iff g e c).mp h
    simp only [exportTarget, List.mem_map, List.mem_filter, Function.comp]
    exact ⟨_, ⟨k, ⟨S.classes_complete k, List.any_eq_true.mpr ⟨c, hc, hkc⟩⟩, rfl⟩,
      (focus_class hS k _).mpr ⟨e, rfl, hk⟩⟩
  | subjectsOf p =>
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
    simp only [exportTarget, List.mem_singleton, exists_eq_left, Focus]
    exact ⟨_, _, rfl, (mem_render_prop hS).mpr ⟨e, c, mem_cellRows.mpr hc, rfl, rfl⟩⟩
  | objectsOf p =>
    obtain ⟨s, hs⟩ := h
    simp only [exportTarget, List.mem_singleton, exists_eq_left, Focus]
    exact ⟨_, (mem_render_prop hS).mpr ⟨s, _, mem_cellRows.mpr hs, rfl, rfl⟩⟩

theorem nonEntity_object {c : Cell} (hc : ∀ n, c ≠ .filled (.node n)) :
    Conforms (render g iri) nonEntityShape (object iri c) := by
  simp only [nonEntityShape, conforms_or, conforms_not]
  rcases c with (⟨n | l⟩ | u | _ | v)
  · exact absurd rfl (hc n)
  · exact Or.inl fun ⟨i, h⟩ => litObject_ne_iri l i h
  · exact Or.inl (by simp [Conforms, object])
  · exact Or.inr rfl
  · exact Or.inl (by simp [Conforms, object])

theorem not_nonEntity (hD : DataOk g iri) {e : NodeId} (he : HasNode g e) :
    ¬ Conforms (render g iri) nonEntityShape (.node (.iri (iri e))) := by
  rintro (h | h)
  · exact h ⟨_, rfl⟩
  · exact hD.not_absent e he (by simpa [absentShape, Conforms, Term.ofValue] using h)

theorem guardBody_iff (hD : DataOk g iri) (T : Leanonia.Target S.Class S.Property) (s : Shape)
    {e : NodeId} (he : HasNode g e) :
    Conforms (render g iri) (guardBody T s) (.node (.iri (iri e))) ↔
      Conforms (render g iri) s (.node (.iri (iri e))) := by
  cases T <;> simp only [guardBody, conforms_or, not_nonEntity hD he, false_or]

theorem focus_cases (hS : SchemaOk S) (T : Leanonia.Target S.Class S.Property) {t : RTerm}
    (h : ∃ T' ∈ exportTarget S T, Focus (render g iri) T' t) :
    (∃ e, t = .node (.iri (iri e)) ∧ g.Targets T e) ∨
      ∀ s, Conforms (render g iri) (guardBody T s) t := by
  cases T with
  | classes cs =>
    simp only [exportTarget, List.mem_map, List.mem_filter, Function.comp] at h
    obtain ⟨_, ⟨k, ⟨-, hk⟩, rfl⟩, hf⟩ := h
    obtain ⟨e, rfl, he⟩ := (focus_class hS k t).mp hf
    obtain ⟨c, hc, hkc⟩ := List.any_eq_true.mp hk
    exact Or.inl ⟨e, rfl, c, hc, (Graph.hasType_iff g e c).mpr ⟨k, he, hkc⟩⟩
  | subjectsOf p =>
    simp only [exportTarget, List.mem_singleton, exists_eq_left, Focus] at h
    obtain ⟨s, o, rfl, h⟩ := h
    obtain ⟨e, c, hr, rfl, -⟩ := (mem_render_prop hS).mp h
    exact Or.inl ⟨e, rfl, List.ne_nil_of_mem (mem_cellRows.mp hr)⟩
  | objectsOf p =>
    simp only [exportTarget, List.mem_singleton, exists_eq_left, Focus] at h
    obtain ⟨s, h⟩ := h
    obtain ⟨e, c, hr, rfl, rfl⟩ := (mem_render_prop hS).mp h
    by_cases hn : ∃ n, c = .filled (.node n)
    · obtain ⟨n, rfl⟩ := hn
      exact Or.inl ⟨n, rfl, e, mem_cellRows.mp hr⟩
    · refine Or.inr fun s => ?_
      simp only [guardBody, conforms_or]
      exact Or.inl (nonEntity_object fun n hc => hn ⟨n, hc⟩)

theorem violates_entity (hS : SchemaOk S) {r : Rule S.Class S.Property} {t : RTerm}
    (h : Violates (render g iri) (exportRule S r) t) :
    ∃ e, t = .node (.iri (iri e)) ∧ g.Targets r.target e :=
  (focus_cases hS r.target h.1).resolve_right fun hs => h.2 (hs _)

theorem rule_agree (hS : SchemaOk S) (hD : DataOk g iri) (r : Rule S.Class S.Property)
    (hr : r ∈ S.allRules) (t : RTerm) :
    Violates (render g iri) (exportRule S r) t ↔
      ∃ e, t = .node (.iri (iri e)) ∧ g.Targets r.target e ∧ ¬ g.Holds iri r e := by
  have hb := fun {e : NodeId} (he : g.Targets r.target e) =>
    (guardBody_iff hD r.target (ruleBody S r) (targets_hasNode he)).trans (body_iff hS hD hr he)
  constructor
  · intro hv
    obtain ⟨e, rfl, he⟩ := violates_entity hS hv
    exact ⟨e, rfl, he, fun h => hv.2 ((hb he).mpr h)⟩
  · rintro ⟨e, rfl, he, hh⟩
    exact ⟨focus_of_targets hS he, fun h => hh ((hb he).mp h)⟩

end Agree

section Checks
variable {S : Schema}

theorem filter_nil {α : Type} {p : α → Bool} {l : List α} (h : l.filter p = []) :
    ∀ x ∈ l, p x = false := by
  intro x hx
  cases hp : p x
  · rfl
  · have : x ∈ l.filter p := List.mem_filter.mpr ⟨hx, hp⟩
    rw [h] at this
    cases this

theorem two_le_count {α β : Type} [DecidableEq β] {f : α → β} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hf : f a = f b) : 2 ≤ (l.map f).count (f a) := by
  induction l with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.map_cons, List.count_cons]
    by_cases hx : x = a
    · subst hx
      have hb' : b ∈ rest := (List.mem_cons.mp hb).resolve_left fun h => hab h.symm
      have : 0 < (rest.map f).count (f x) :=
        List.count_pos_iff.mpr (by rw [hf]; exact List.mem_map_of_mem hb')
      rw [ite_eq_left (beq_self_eq_true _)]
      omega
    · have ha' : a ∈ rest := (List.mem_cons.mp ha).resolve_left fun h => hx h.symm
      have h1 : 0 < (rest.map f).count (f a) := List.count_pos_iff.mpr (List.mem_map_of_mem ha')
      by_cases hxb : x = b
      · subst hxb
        rw [ite_eq_left (by simp [hf])]
        omega
      · have hb' : b ∈ rest := (List.mem_cons.mp hb).resolve_left fun h => hxb h.symm
        have := ih ha' hb'
        split <;> omega

theorem inj_of_duplicates {α β : Type} [DecidableEq β] {f : α → β} {l : List α}
    (hl : ∀ a : α, a ∈ l) (h : Util.duplicates (l.map f) = []) : ∀ a b, f a = f b → a = b := by
  intro a b hf
  apply Classical.byContradiction
  intro hab
  have hc := two_le_count (hl a) (hl b) hab hf
  have hm : f a ∈ ((l.map f).filter fun x => (l.map f).count x > 1) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem (hl a), by simp; omega⟩
  have : f a ∈ Util.duplicates (l.map f) := List.mem_eraseDups.mpr hm
  rw [h] at this
  cases this

theorem SchemaOk.of_problems (hP : Schema.problems S = []) (hX : problems S = []) :
    SchemaOk S := by
  simp only [Leanonia.Schema.problems, List.append_eq_nil_iff, List.map_eq_nil_iff] at hP
  simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff] at hX
  refine ⟨inj_of_duplicates S.classes_complete hP.1.1.1.1.1.1.1.1,
    inj_of_duplicates S.properties_complete hP.1.1.1.1.1.1.1.2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have := filter_nil hX.1.1.1.1.1.1 p (S.properties_complete p)
    simp [hp] at this
  · intro c hc
    have := filter_nil hX.1.1.1.1.1.2 c (S.classes_complete c)
    simp [hc] at this
  · intro r hr
    have hp := filter_nil hX.1.1.1.1.2 r hr
    simp only [Bool.not_eq_false', Bool.and_eq_true] at hp
    obtain ⟨⟨hπ, hw⟩, hpaths⟩ := hp
    simp only [ruleExportable, hπ, hw, Bool.true_and, List.all_eq_true]
    intro u hu
    simp only [valueExportable, List.all_eq_true]
    intro v hv
    exact List.all_eq_true.mp hpaths v (List.mem_flatMap.mpr ⟨u, hu, hv⟩)
  · intro r hr
    exact filter_nil hP.2 r hr

theorem mem_nodes {g : Graph S} {n : NodeId} (h : HasNode g n) : n ∈ nodes g := by
  simp only [nodes, List.mem_append, List.mem_map, List.mem_flatMap, Prod.exists]
  rcases h with (⟨k, hk⟩ | ⟨p, c, hc⟩) | ⟨s, p, hc⟩
  · exact Or.inl ⟨n, k, hk, rfl⟩
  · exact Or.inr ⟨n, p, c, mem_cellRows.mpr hc, List.mem_cons_self ..⟩
  · exact Or.inr ⟨s, p, _, mem_cellRows.mpr hc, by simp⟩

theorem mixedCells_eq_false {cells : List Cell} :
    mixedCells cells = false ↔ Unmixed (· ∈ cells) := by
  unfold mixedCells Unmixed
  constructor
  · rintro h ⟨x, hx⟩ c hc
    have hs : cells.any (·.filled?.isSome) = true := List.any_eq_true.mpr ⟨_, hx, rfl⟩
    rw [hs, Bool.true_and] at h
    have := List.any_eq_false.mp h c hc
    cases c <;> simp_all [Slot.filled?]
  · intro h
    cases hs : cells.any (·.filled?.isSome)
    · rfl
    · obtain ⟨c, hc, hf⟩ := List.any_eq_true.mp hs
      cases c with
      | filled x =>
        rw [Bool.true_and]
        apply List.any_eq_false.mpr
        intro c' hc'
        obtain ⟨y, rfl⟩ := h ⟨x, hc⟩ c' hc'
        simp [Slot.filled?]
      | _ => simp [Slot.filled?] at hf

theorem side_iff (g : Graph S) (op : PairOp) (π : Leanonia.Path S.Property) (v : Value NodeId) :
    (mixedCells ((Check.Index.build g).follow π v) = false ∧
        ((Check.Index.build g).follow π v).any op.refuses = false) ↔
      Unmixed (g.Reach π v) ∧ ∀ c, g.Reach π v c → op.refuses c = false := by
  have h : (· ∈ (Check.Index.build g).follow π v) = g.Reach π v :=
    funext fun c => propext (Check.Index.mem_follow g π v c)
  rw [mixedCells_eq_false, h, List.any_eq_false]
  simp only [Check.Index.mem_follow, Bool.not_eq_true]

theorem mem_targetsOf {g : Graph S} {r : Rule S.Class S.Property} {e : NodeId} :
    e ∈ targetsOf (Check.Index.build g) r ↔ g.Targets r.target e := by
  simp only [targetsOf, List.mem_filter]
  exact ⟨fun h => (Check.Index.isTarget_build g _ e).mp h.2,
    fun h => ⟨Check.Index.mem_candidates g _ e h, (Check.Index.isTarget_build g _ e).mpr h⟩⟩

theorem mem_nextValues {g : Graph S} {π : Leanonia.Path S.Property} {xs : List (Value NodeId)}
    {y : Value NodeId} :
    y ∈ nextValues (Check.Index.build g) π xs ↔ ∃ x ∈ xs, g.Reach π x (.filled y) := by
  simp only [nextValues, Util.mem_dedup, List.mem_flatMap, List.mem_filterMap,
    Check.Index.mem_follow]
  constructor
  · rintro ⟨x, hx, c, hc, hf⟩
    rcases c with a | _ | _ | _ <;> simp [Slot.filled?] at hf
    subst hf
    exact ⟨x, hx, hc⟩
  · rintro ⟨x, hx, hc⟩
    exact ⟨x, hx, _, hc, rfl⟩

theorem mem_valueFoci {g : Graph S} {ys : List (Value NodeId)} {y : Value NodeId} (hy : y ∈ ys) :
    ∀ (v : ValueTest S.Class S.Property) (u : Leanonia.Path S.Property × Test S.Class S.Property),
      u ∈ valueProperties v → (u.1, u.2, y) ∈ valueFoci (Check.Index.build g) ys v
  | .not v, u, hu => by
    simp only [valueProperties] at hu
    simp only [valueFoci]
    exact mem_valueFoci hy v u hu
  | .and a b, u, hu | .or a b, u, hu => by
    simp only [valueProperties, List.mem_append] at hu
    simp only [valueFoci, List.mem_append]
    exact hu.imp (mem_valueFoci hy a u) (mem_valueFoci hy b u)
  | .property path t, u, hu => by
    simp only [valueProperties, List.mem_singleton] at hu
    subst hu
    simp only [valueFoci, List.mem_append, List.mem_map]
    exact Or.inl ⟨y, hy, rfl⟩
  | .isA _, _, hu | .fits _, _, hu | .unitIn _, _, hu | .atLeast _, _, hu | .atMost _, _, hu
  | .greaterThan _, _, hu | .lessThan _, _, hu | .oneOf _, _, hu | .minLength _, _, hu
  | .maxLength _, _, hu | .pattern _ _ _, _, hu => by
    simp [valueProperties] at hu

theorem children_mem_testFoci {g : Graph S} {π : Leanonia.Path S.Property}
    {xs : List (Value NodeId)} {x y : Value NodeId} (hx : x ∈ xs) (hy : g.Reach π x (.filled y)) :
    ∀ (t : Test S.Class S.Property) (v : ValueTest S.Class S.Property)
      (u : Leanonia.Path S.Property × Test S.Class S.Property), v ∈ t.valueTests →
      u ∈ valueProperties v → (u.1, u.2, y) ∈ testFoci (Check.Index.build g) π xs t
  | .each w, v, u, hv, hu | .minCountOf _ w, v, u, hv, hu | .maxCountOf _ w, v, u, hv, hu => by
    simp only [Test.valueTests, List.mem_singleton] at hv
    simp only [testFoci]
    exact mem_valueFoci (mem_nextValues.mpr ⟨x, hx, hy⟩) w u (hv ▸ hu)
  | .not t, v, u, hv, hu => by
    simp only [Test.valueTests] at hv
    simp only [testFoci]
    exact children_mem_testFoci hx hy t v u hv hu
  | .stated, _, _, hv, _ | .minCount _, _, _, hv, _ | .maxCount _, _, _, hv, _
  | .consistent, _, _, hv, _ | .equals _, _, _, hv, _ | .disjoint _, _, _, hv, _
  | .lessThan _, _, _, hv, _ | .lessThanOrEquals _, _, _, hv, _ => by
    simp [Test.valueTests] at hv

mutual

theorem valueFoci_closed {g : Graph S} :
    ∀ (v : ValueTest S.Class S.Property) (ys : List (Value NodeId))
      (q : Leanonia.Path S.Property × Test S.Class S.Property × Value NodeId),
      q ∈ valueFoci (Check.Index.build g) ys v → ∀ w ∈ q.2.1.valueTests,
      ∀ u ∈ valueProperties w, ∀ y, g.Reach q.1 q.2.2 (.filled y) →
        (u.1, u.2, y) ∈ valueFoci (Check.Index.build g) ys v
  | .not v, ys, q, hq, w, hw, u, hu, y, hy => by
    simp only [valueFoci] at hq ⊢
    exact valueFoci_closed v ys q hq w hw u hu y hy
  | .and a b, ys, q, hq, w, hw, u, hu, y, hy | .or a b, ys, q, hq, w, hw, u, hu, y, hy => by
    simp only [valueFoci, List.mem_append] at hq ⊢
    exact hq.imp (fun h => valueFoci_closed a ys q h w hw u hu y hy)
      (fun h => valueFoci_closed b ys q h w hw u hu y hy)
  | .property path t, ys, q, hq, w, hw, u, hu, y, hy => by
    simp only [valueFoci, List.mem_append, List.mem_map] at hq ⊢
    rcases hq with ⟨x, hx, rfl⟩ | hq
    · exact Or.inr (children_mem_testFoci hx hy t w u hw hu)
    · exact Or.inr (testFoci_closed t path ys q hq w hw u hu y hy)
  | .isA _, _, _, hq, _, _, _, _, _, _ | .fits _, _, _, hq, _, _, _, _, _, _
  | .unitIn _, _, _, hq, _, _, _, _, _, _ | .atLeast _, _, _, hq, _, _, _, _, _, _
  | .atMost _, _, _, hq, _, _, _, _, _, _ | .greaterThan _, _, _, hq, _, _, _, _, _, _
  | .lessThan _, _, _, hq, _, _, _, _, _, _ | .oneOf _, _, _, hq, _, _, _, _, _, _
  | .minLength _, _, _, hq, _, _, _, _, _, _ | .maxLength _, _, _, hq, _, _, _, _, _, _
  | .pattern _ _ _, _, _, hq, _, _, _, _, _, _ => by
    simp [valueFoci] at hq

theorem testFoci_closed {g : Graph S} :
    ∀ (s : Test S.Class S.Property) (π : Leanonia.Path S.Property) (xs : List (Value NodeId))
      (q : Leanonia.Path S.Property × Test S.Class S.Property × Value NodeId),
      q ∈ testFoci (Check.Index.build g) π xs s → ∀ w ∈ q.2.1.valueTests,
      ∀ u ∈ valueProperties w, ∀ y, g.Reach q.1 q.2.2 (.filled y) →
        (u.1, u.2, y) ∈ testFoci (Check.Index.build g) π xs s
  | .each v, π, xs, q, hq, w, hw, u, hu, y, hy
  | .minCountOf _ v, π, xs, q, hq, w, hw, u, hu, y, hy
  | .maxCountOf _ v, π, xs, q, hq, w, hw, u, hu, y, hy => by
    simp only [testFoci] at hq ⊢
    exact valueFoci_closed v _ q hq w hw u hu y hy
  | .not s, π, xs, q, hq, w, hw, u, hu, y, hy => by
    simp only [testFoci] at hq ⊢
    exact testFoci_closed s π xs q hq w hw u hu y hy
  | .stated, _, _, _, hq, _, _, _, _, _, _ | .minCount _, _, _, _, hq, _, _, _, _, _, _
  | .maxCount _, _, _, _, hq, _, _, _, _, _, _ | .consistent, _, _, _, hq, _, _, _, _, _, _
  | .equals _, _, _, _, hq, _, _, _, _, _, _ | .disjoint _, _, _, _, hq, _, _, _, _, _, _
  | .lessThan _, _, _, _, hq, _, _, _, _, _, _
  | .lessThanOrEquals _, _, _, _, hq, _, _, _, _, _, _ => by
    simp [testFoci] at hq

end

mutual

theorem valueFoci_nested {g : Graph S} {r : Rule S.Class S.Property} :
    ∀ (v : ValueTest S.Class S.Property) (ys : List (Value NodeId)),
      (∀ y ∈ ys, ∀ u ∈ valueProperties v, Nested g r (u.1, u.2, y)) →
      ∀ q ∈ valueFoci (Check.Index.build g) ys v, Nested g r q
  | .not v, ys, h, q, hq => by
    simp only [valueFoci] at hq
    exact valueFoci_nested v ys (fun y hy u hu => h y hy u (by simpa [valueProperties] using hu))
      q hq
  | .and a b, ys, h, q, hq | .or a b, ys, h, q, hq => by
    simp only [valueFoci, List.mem_append] at hq
    rcases hq with hq | hq
    · exact valueFoci_nested a ys (fun y hy u hu => h y hy u (by simp [valueProperties, hu])) q hq
    · exact valueFoci_nested b ys (fun y hy u hu => h y hy u (by simp [valueProperties, hu])) q hq
  | .property path t, ys, h, q, hq => by
    simp only [valueFoci, List.mem_append, List.mem_map] at hq
    have hp : ∀ y ∈ ys, Nested g r (path, t, y) :=
      fun y hy => h y hy (path, t) (by simp [valueProperties])
    rcases hq with ⟨y, hy, rfl⟩ | hq
    · exact hp y hy
    · exact testFoci_nested t path ys (fun x hx w hw u hu y hy => .property (hp x hx) hw hu hy) q hq
  | .isA _, _, _, _, hq | .fits _, _, _, _, hq | .unitIn _, _, _, _, hq
  | .atLeast _, _, _, _, hq | .atMost _, _, _, _, hq | .greaterThan _, _, _, _, hq
  | .lessThan _, _, _, _, hq | .oneOf _, _, _, _, hq | .minLength _, _, _, _, hq
  | .maxLength _, _, _, _, hq | .pattern _ _ _, _, _, _, hq => by
    simp [valueFoci] at hq

theorem testFoci_nested {g : Graph S} {r : Rule S.Class S.Property} :
    ∀ (s : Test S.Class S.Property) (π : Leanonia.Path S.Property) (xs : List (Value NodeId)),
      (∀ x ∈ xs, ∀ w ∈ s.valueTests, ∀ u ∈ valueProperties w, ∀ y, g.Reach π x (.filled y) →
        Nested g r (u.1, u.2, y)) →
      ∀ q ∈ testFoci (Check.Index.build g) π xs s, Nested g r q
  | .each v, π, xs, h, q, hq | .minCountOf _ v, π, xs, h, q, hq
  | .maxCountOf _ v, π, xs, h, q, hq => by
    simp only [testFoci] at hq
    refine valueFoci_nested v _ (fun y hy u hu => ?_) q hq
    obtain ⟨x, hx, hr⟩ := mem_nextValues.mp hy
    exact h x hx v (by simp [Test.valueTests]) u hu y hr
  | .not s, π, xs, h, q, hq => by
    simp only [testFoci] at hq
    exact testFoci_nested s π xs (fun x hx w hw => h x hx w (by simpa [Test.valueTests] using hw))
      q hq
  | .stated, _, _, _, _, hq | .minCount _, _, _, _, _, hq | .maxCount _, _, _, _, _, hq
  | .consistent, _, _, _, _, hq | .equals _, _, _, _, _, hq | .disjoint _, _, _, _, _, hq
  | .lessThan _, _, _, _, _, hq | .lessThanOrEquals _, _, _, _, _, hq => by
    simp [testFoci] at hq

end

theorem mem_nestedFoci {g : Graph S} {r : Rule S.Class S.Property}
    {q : Leanonia.Path S.Property × Test S.Class S.Property × Value NodeId} :
    q ∈ nestedFoci (Check.Index.build g) r ↔ Nested g r q := by
  constructor
  · intro hq
    simp only [nestedFoci, List.mem_append, List.mem_map, List.mem_flatMap] at hq
    rcases hq with (⟨_, ⟨e, he, rfl⟩, rfl⟩ | hq) | ⟨u, hu, hq⟩
    · exact .target (mem_targetsOf.mp he)
    · refine testFoci_nested r.test r.path _ (fun x hx w hw v hv y hy => ?_) q hq
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact .property (.target (mem_targetsOf.mp he)) hw hv hy
    · refine valueFoci_nested u.2 _ (fun y hy v hv => ?_) q hq
      obtain ⟨x, hx, hr⟩ := mem_nextValues.mp hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact .condition (mem_targetsOf.mp he) hu hv hr
  · intro hq
    induction hq with
    | @target e he =>
      simp only [nestedFoci, List.mem_append, List.mem_map, List.mem_flatMap]
      exact Or.inl (Or.inl ⟨_, ⟨e, mem_targetsOf.mpr he, rfl⟩, rfl⟩)
    | @condition e path π v t y he hu hv hy =>
      simp only [nestedFoci, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨_, hu, mem_valueFoci (mem_nextValues.mpr
        ⟨_, List.mem_map_of_mem (mem_targetsOf.mpr he), hy⟩) v (π, t) hv⟩
    | @property path π s t v x y _ hv hu hy ih =>
      simp only [nestedFoci, List.mem_append, List.mem_map, List.mem_flatMap] at ih ⊢
      rcases ih with (⟨_, ⟨e, he, rfl⟩, heq⟩ | ih) | ⟨w, hw, ih⟩
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        exact Or.inl (Or.inr (children_mem_testFoci (List.mem_map_of_mem he) hy r.test v (π, t)
          hv hu))
      · exact Or.inl (Or.inr (testFoci_closed r.test r.path _ _ ih v hv (π, t) hu y hy))
      · exact Or.inr ⟨w, hw, valueFoci_closed w.2 _ _ ih v hv (π, t) hu y hy⟩

theorem comparisonProblems_eq_nil {g : Graph S} {iri : NodeId → IRI} :
    comparisonProblems g iri = [] ↔ ComparedOk g := by
  simp only [comparisonProblems, ComparedOk, List.flatMap_eq_nil_iff, Option.mem_toList,
    Prod.forall, List.map_eq_nil_iff, List.append_eq_nil_iff, ite_eq_right_iff, List.cons_ne_nil,
    imp_false, Bool.not_eq_true, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_false_iff, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, mem_nestedFoci]
  apply forall₂_congr
  intro r _
  apply forall_congr'
  intro π
  apply forall_congr'
  intro t
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  apply forall_congr'
  intro op
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  have h1 := side_iff g op π x
  have h2 := side_iff g op (.prop p) x
  constructor
  · rintro ⟨⟨a1, a2⟩, b1, b2⟩
    exact ⟨h1.mp ⟨a1, b1⟩, h2.mp ⟨a2, b2⟩⟩
  · rintro ⟨c1, c2⟩
    obtain ⟨a1, b1⟩ := h1.mpr c1
    obtain ⟨a2, b2⟩ := h2.mpr c2
    exact ⟨⟨a1, a2⟩, b1, b2⟩

theorem blankValue_eq_none {iri : NodeId → IRI} {c : Cell} :
    blankValue iri c = none ↔ Named iri (· = c) := by
  rcases c with (⟨n | l⟩ | u | _ | v) <;> simp [blankValue, Named]

theorem blanks_eq_nil {g : Graph S} {iri : NodeId → IRI} {π : Leanonia.Path S.Property}
    {x : Value NodeId} :
    ((Check.Index.build g).follow π x).filterMap (blankValue iri) = [] ↔
      Named iri (g.Reach π x) := by
  simp only [List.filterMap_eq_nil_iff, blankValue_eq_none, Check.Index.mem_follow]
  constructor
  · intro h n hn
    exact h _ hn n rfl
  · rintro h c hc n rfl
    exact h n hc

theorem measuredProblems_eq_nil {g : Graph S} {iri : NodeId → IRI} :
    measuredProblems g iri = [] ↔ MeasuredOk g iri := by
  simp only [measuredProblems, MeasuredOk, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
    blanks_eq_nil]
  apply forall₂_congr
  intro r _
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap, mem_nestedFoci,
    mem_targetsOf]
  constructor
  · intro h
    exact ⟨fun π t x hn hm => h (π, x) (Or.inl ⟨(π, t, x), ⟨hn, hm⟩, rfl⟩),
      fun e he u hu hm => h (u.1, .node e) (Or.inr ⟨e, he, u, ⟨hu, hm⟩, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ u (⟨q, ⟨hq, hm⟩, rfl⟩ | ⟨e, he, w, ⟨hw, hm⟩, rfl⟩)
    · exact h1 q.1 q.2.1 q.2.2 hq hm
    · exact h2 e he w hw hm

theorem properties_sub_nested {C P : Type} :
    ∀ (v : ValueTest C P) (u : Leanonia.Path P × Test C P), u ∈ valueProperties v →
      u ∈ valueNested v
  | .not v, u, h => by
    simp only [valueProperties] at h
    simp only [valueNested]
    exact properties_sub_nested v u h
  | .and a b, u, h | .or a b, u, h => by
    simp only [valueProperties, valueNested, List.mem_append] at h ⊢
    exact h.imp (properties_sub_nested a u) (properties_sub_nested b u)
  | .property path t, u, h => by
    simp only [valueProperties, List.mem_singleton] at h
    simp [valueNested, h]
  | .isA _, _, h | .fits _, _, h | .unitIn _, _, h | .atLeast _, _, h | .atMost _, _, h
  | .greaterThan _, _, h | .lessThan _, _, h | .oneOf _, _, h | .minLength _, _, h
  | .maxLength _, _, h | .pattern _ _ _, _, h => by
    simp [valueProperties] at h

mutual

theorem valueNested_closed {C P : Type} :
    ∀ (v : ValueTest C P) (u : Leanonia.Path P × Test C P), u ∈ valueNested v →
      ∀ w ∈ testNested u.2, w ∈ valueNested v
  | .not v, u, h, w, hw => by
    simp only [valueNested] at h ⊢
    exact valueNested_closed v u h w hw
  | .and a b, u, h, w, hw | .or a b, u, h, w, hw => by
    simp only [valueNested, List.mem_append] at h ⊢
    exact h.imp (fun h => valueNested_closed a u h w hw) (fun h => valueNested_closed b u h w hw)
  | .property path t, u, h, w, hw => by
    simp only [valueNested, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact Or.inr hw
    · exact Or.inr (testNested_closed t u h w hw)
  | .isA _, _, h, _, _ | .fits _, _, h, _, _ | .unitIn _, _, h, _, _ | .atLeast _, _, h, _, _
  | .atMost _, _, h, _, _ | .greaterThan _, _, h, _, _ | .lessThan _, _, h, _, _
  | .oneOf _, _, h, _, _ | .minLength _, _, h, _, _ | .maxLength _, _, h, _, _
  | .pattern _ _ _, _, h, _, _ => by
    simp [valueNested] at h

theorem testNested_closed {C P : Type} :
    ∀ (s : Test C P) (u : Leanonia.Path P × Test C P), u ∈ testNested s →
      ∀ w ∈ testNested u.2, w ∈ testNested s
  | .each v, u, h, w, hw | .minCountOf _ v, u, h, w, hw | .maxCountOf _ v, u, h, w, hw => by
    simp only [testNested] at h ⊢
    exact valueNested_closed v u h w hw
  | .not s, u, h, w, hw => by
    simp only [testNested] at h ⊢
    exact testNested_closed s u h w hw
  | .stated, _, h, _, _ | .minCount _, _, h, _, _ | .maxCount _, _, h, _, _
  | .consistent, _, h, _, _ | .equals _, _, h, _, _ | .disjoint _, _, h, _, _
  | .lessThan _, _, h, _, _ | .lessThanOrEquals _, _, h, _, _ => by
    simp [testNested] at h

end

theorem Nested.shape {g : Graph S} {r : Rule S.Class S.Property}
    {q : Leanonia.Path S.Property × Test S.Class S.Property × Value NodeId} (h : Nested g r q) :
    q.2.1 = r.test ∨ (q.1, q.2.1) ∈ nestedShapes r := by
  induction h with
  | target _ => exact Or.inl rfl
  | @condition e path π v t y _ hu hv _ =>
    exact Or.inr (List.mem_flatMap.mpr
      ⟨(path, v), by simp [Rule.pathTests, hu], properties_sub_nested v _ hv⟩)
  | @property path π s t v x y _ hv hu _ ih =>
    refine Or.inr ?_
    rcases ih with h | h
    · have h : s = r.test := h
      subst h
      exact List.mem_flatMap.mpr
        ⟨(r.path, v), by simp [Rule.pathTests, hv], properties_sub_nested v _ hu⟩
    · obtain ⟨w, hw, hn⟩ := List.mem_flatMap.mp h
      refine List.mem_flatMap.mpr ⟨w, hw, valueNested_closed w.2 _ hn _ ?_⟩
      rw [testNested_eq]
      exact List.mem_flatMap.mpr ⟨v, hv, properties_sub_nested v _ hu⟩

theorem ComparedOk.of_none {g : Graph S}
    (h : ∀ r ∈ S.allRules, comparison? r.test = none ∧
      ∀ u ∈ nestedShapes r, comparison? u.2 = none) :
    ComparedOk g := by
  intro r hr π t x hn op p hc
  rcases hn.shape with ht | ht
  · have ht : t = r.test := ht
    rw [ht, (h r hr).1] at hc
    cases hc
  · have h0 : comparison? t = none := (h r hr).2 _ ht
    rw [h0] at hc
    cases hc

theorem MeasuredOk.of_none {g : Graph S} {iri : NodeId → IRI}
    (h : ∀ r ∈ S.allRules, r.pathTests.any (·.2.measures) = false ∧
      ∀ u ∈ nestedShapes r, u.2.valueTests.any ValueTest.measures = false) :
    MeasuredOk g iri := by
  intro r hr
  refine ⟨fun π t x hn hm => ?_, fun _ _ u hu hm =>
    absurd hm (List.any_eq_false.mp (h r hr).1 u (by simp [Rule.pathTests, hu]))⟩
  rcases hn.shape with ht | ht
  · have ht : t = r.test := ht
    subst ht
    obtain ⟨v, hv, hvm⟩ := List.any_eq_true.mp hm
    exact absurd hvm (List.any_eq_false.mp (h r hr).1 (r.path, v) (by simp [Rule.pathTests, hv]))
  · have h0 : t.valueTests.any ValueTest.measures = false := (h r hr).2 _ ht
    rw [h0] at hm
    cases hm

theorem DataOk.of_dataProblems {g : Graph S} {iri : NodeId → IRI} (h : dataProblems g iri = []) :
    DataOk g iri := by
  simp only [dataProblems, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hdup, habs⟩, -⟩, hlit⟩, hcmp⟩, hmeas⟩, -⟩ := h
  have hown : ∀ n ∈ nodes g, (iriOwners iri (nodes g))[iri n]? = some n := by
    intro n hn
    have hf : ((nodes g).filter fun n => (iriOwners iri (nodes g))[iri n]? != some n) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      have : iri x ∈ Util.dedup (((nodes g).filter fun n =>
          (iriOwners iri (nodes g))[iri n]? != some n).map iri) :=
        (Util.mem_dedup _ _).mpr (List.mem_map_of_mem hx)
      rw [hdup] at this
      cases this
    have := filter_nil hf n hn
    simpa using this
  refine ⟨fun a b ha hb hab => ?_, fun a ha hab => ?_, comparisonProblems_eq_nil.mp hcmp,
    fun e p l hl => ?_, measuredProblems_eq_nil.mp hmeas⟩
  · have h1 := hown a (mem_nodes ha)
    have h2 := hown b (mem_nodes hb)
    rw [hab, h2] at h1
    exact (Option.some.inj h1).symm
  · split at habs
    · rename_i hany
      cases habs
    · rename_i hany
      exact hany (List.any_eq_true.mpr ⟨a, mem_nodes ha, by simp [hab]⟩)
  · have h := List.filterMap_eq_nil_iff.mp hlit (e, p, .filled (.lit l)) (mem_cellRows.mpr hl)
    cases hp : printsAsOther l <;> cases hy : outsideYears l <;> simp [hp, hy] at h ⊢

theorem hasNode_of_mem_nodes {g : Graph S} {n : NodeId} (h : n ∈ nodes g) : HasNode g n := by
  simp only [nodes, List.mem_append, List.mem_map, List.mem_flatMap, Prod.exists] at h
  rcases h with ⟨a, k, hk, rfl⟩ | ⟨e, p, c, hr, hn⟩
  · exact HasNode.type hk
  · rcases List.mem_cons.mp hn with rfl | hn
    · exact HasNode.subject hr
    · split at hn
      · rw [List.mem_singleton] at hn
        subst hn
        exact HasNode.value hr
      · cases hn

theorem iriOwners_get {iri : NodeId → IRI} {ns : List NodeId} {n : NodeId}
    (hinj : ∀ a ∈ ns, iri a = iri n → a = n) (m : Std.HashMap IRI NodeId)
    (h : n ∈ ns ∨ m[iri n]? = some n) :
    (ns.foldl (fun m n => m.insert (iri n) n) m)[iri n]? = some n := by
  induction ns generalizing m with
  | nil => simpa using h
  | cons x rest ih =>
    rw [List.foldl_cons]
    apply ih (fun a ha => hinj a (List.mem_cons_of_mem _ ha))
    rw [Std.HashMap.getElem?_insert]
    by_cases hxi : iri x = iri n
    · right
      simp [hinj x List.mem_cons_self hxi]
    · simp only [beq_iff_eq, hxi]
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl hxi
        · exact Or.inl h
      · exact Or.inr h

theorem dataProblems_eq_nil {g : Graph S} {iri : NodeId → IRI}
    (hinj : ∀ a ∈ nodes g, ∀ b ∈ nodes g, iri a = iri b → a = b)
    (habs : ∀ a ∈ nodes g, iri a ≠ hrdfAbsent)
    (hblank : ∀ a ∈ nodes g, blankPrefix.toList.isPrefixOf (iri a).val.toList = false)
    (hlit : ∀ e p l, Slot.filled (.lit l) ∈ g.cells e p →
      printsAsOther l = false ∧ outsideYears l = false)
    (hcmp : ComparedOk g) (hmeas : MeasuredOk g iri)
    (htag : ∀ e p s l m, Slot.filled (.lit (.langString s l)) ∈ g.cells e p →
      Slot.filled (.lit (.langString s m)) ∈ g.cells e p → l.toLower = m.toLower → l = m) :
    dataProblems g iri = [] := by
  have hf : ((nodes g).filter fun n => (iriOwners iri (nodes g))[iri n]? != some n) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro n hn
    simp [iriOwners, iriOwners_get (fun a ha h => hinj a ha n hn h) {} (Or.inl hn)]
  have ha : ((nodes g).any fun n => iri n == hrdfAbsent) = false := by
    apply List.any_eq_false.mpr
    intro n hn h
    exact habs n hn (by simpa using h)
  have hb : ((nodes g).map iri).filter
      (fun i => blankPrefix.toList.isPrefixOf i.val.toList) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨a, hn, rfl⟩ := List.mem_map.mp hi
    simp [hblank a hn]
  have ht : tagCaseProblems g iri = [] := by
    simp only [tagCaseProblems, List.flatMap_eq_nil_iff]
    rintro ⟨e, p, c⟩ hr
    rcases c with (⟨n | (_ | ⟨s, l⟩ | _ | _ | _ | _ | _ | _ | _ | _)⟩ | u | _ | v) <;> try rfl
    simp only [List.map_eq_nil_iff, List.filterMap_eq_nil_iff]
    intro x hx
    rcases x with (⟨n | (_ | ⟨t, m⟩ | _ | _ | _ | _ | _ | _ | _ | _)⟩ | u | _ | v) <;> try rfl
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    rintro ⟨⟨rfl, hlt⟩, hlow⟩
    have := htag e p t l m (mem_cellRows.mp hr) ((Check.Index.mem_cellsAt g e p _).mp hx) hlow
    subst this
    exact Std.lt_irrefl hlt
  simp only [dataProblems, hf, ha, hb, List.map_nil, Util.dedup_eq_eraseDups, List.append_eq_nil_iff,
    List.filterMap_eq_nil_iff, comparisonProblems_eq_nil.mpr hcmp, measuredProblems_eq_nil.mpr hmeas,
    ht, and_true]
  refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨e, p, c⟩ hr
  rcases c with (⟨n | l⟩ | u | _ | v)
  · rfl
  · simp [hlit e p l (mem_cellRows.mp hr)]
  all_goals rfl

end Checks

-- ANCHOR: shacl-agreement
theorem shacl_agreement {O : Ontology} (d : Dataset O) (c : Context O.Aspect)
    (hP : Schema.problems (O.schemaOf c) = []) (hX : problems (O.schemaOf c) = [])
    (hD : dataProblems (d.view.get c) d.iri = []) :
    ∀ r ∈ (O.schemaOf c).allRules, ∀ t,
      Violates (render (d.view.get c) d.iri) (exportRule (O.schemaOf c) r) t ↔
        ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations := by
  intro r hr t
  rw [rule_agree (SchemaOk.of_problems hP hX) (DataOk.of_dataProblems hD) r hr t]
  constructor
  · rintro ⟨e, rfl, ht, hh⟩
    obtain ⟨detail, hd⟩ := (mem_check_violations d c r e).mpr ⟨hr, ht, hh⟩
    exact ⟨e, detail, rfl, hd⟩
  · rintro ⟨e, detail, rfl, hd⟩
    obtain ⟨-, ht, hh⟩ := (mem_check_violations d c r e).mp ⟨detail, hd⟩
    exact ⟨e, rfl, ht, hh⟩
-- ANCHOR_END: shacl-agreement

theorem shacl_agreement_schema {O : Ontology} (d : Dataset O) (c : Context O.Aspect)
    (hP : Schema.problems (O.schemaOf c) = []) (hX : problems (O.schemaOf c) = [])
    (hD : dataProblems (d.view.get c) d.iri = []) (shape : IRI) (t : RTerm) :
    Violation (render (d.view.get c) d.iri) (exportSchema (O.schemaOf c)) shape t ↔
      ∃ r ∈ (O.schemaOf c).allRules, (exportRule (O.schemaOf c) r).iri = shape ∧
        ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations := by
  simp only [Violation, exportSchema, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hs, hv⟩
    exact ⟨r, hr, hs, (shacl_agreement d c hP hX hD r hr t).mp hv⟩
  · rintro ⟨r, hr, hs, h⟩
    exact ⟨_, ⟨r, hr, rfl⟩, hs, (shacl_agreement d c hP hX hD r hr t).mpr h⟩

end Leanonia.Shacl
