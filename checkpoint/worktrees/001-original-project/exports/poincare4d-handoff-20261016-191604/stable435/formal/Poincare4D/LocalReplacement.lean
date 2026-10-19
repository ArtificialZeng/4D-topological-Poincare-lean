import Poincare4D.RelationDefs
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

/-!
The algebraic local replacement in Freedman (1982), Lemma 9.2, pp. 433–434.
The inputs include an actual stretching homeomorphism and an actual homeomorphism
of the two inverse-image cells. No existence of a replacement relation is assumed.
Geometric construction of these inputs is separate from this patching lemma.
-/

namespace Poincare4D

open Set _root_.Topology

section LocalReplacement

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
  (r : X → Z) (s : Y → Z) (B B' U : Set Z) (i : Z ≃ₜ Z)
  (j : {x : X // r x ∈ B'} ≃ₜ {y : Y // s y ∈ B})

/-- The new base map is the old map outside the replacement cell and
`i⁻¹ ∘ r ∘ j⁻¹` inside it. -/
noncomputable def localReplacementBase (y : Y) : Z := by
  classical
  exact if h : s y ∈ B then i.symm (r (j.symm ⟨y, h⟩)) else s y

/-- The three explicit closed pieces of Freedman's local relation. Closed
annuli are used so that the resulting union is closed before boundary formulas
are simplified. The middle piece is the actual graph of `j`. -/
def localReplacementRelation (R : Relation X Y) : Relation X Y :=
  {p | p ∈ R ∧ r p.1 ∉ interior B} ∪
    (fun x : {x : X // r x ∈ B'} => (x.1, (j x).1)) ''
      {x | r x.1 ∈ U} ∪
    (fun p : X × {y : Y // s y ∈ B} => (p.1, p.2.1)) ''
      {p | r p.1 ∈ B ∧ r p.1 ∉ interior U ∧
        r (j.symm p.2).1 = i (r p.1)}

@[simp] theorem localReplacementBase_of_mem {y : Y} (hy : s y ∈ B) :
    localReplacementBase r s B B' i j y = i.symm (r (j.symm ⟨y, hy⟩)) := by
  classical
  simp [localReplacementBase, hy]

@[simp] theorem localReplacementBase_of_not_mem {y : Y} (hy : s y ∉ B) :
    localReplacementBase r s B B' i j y = s y := by
  classical
  simp [localReplacementBase, hy]

/-- Closedness follows from the displayed formulas by compactness; it is not a
hypothesis about the replacement relation. -/
theorem isClosed_localReplacementRelation [CompactSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] [T2Space Z]
    (hr : Continuous r) (hs : Continuous s)
    (hB : IsClosed B) (hB' : IsClosed B') (hU : IsClosed U)
    {R : Relation X Y} (hR : IsClosed R) :
    IsClosed (localReplacementRelation r s B B' U i j R) := by
  let : CompactSpace {x : X // r x ∈ B'} :=
    isCompact_iff_compactSpace.mp ((hB'.preimage hr).isCompact)
  let : CompactSpace {y : Y // s y ∈ B} :=
    isCompact_iff_compactSpace.mp ((hB.preimage hs).isCompact)
  have hout : IsClosed {p : X × Y | p ∈ R ∧ r p.1 ∉ interior B} :=
    hR.inter ((isOpen_interior.preimage (hr.comp continuous_fst)).isClosed_compl)
  have hcore : IsCompact {x : {x : X // r x ∈ B'} | r x.1 ∈ U} :=
    (hU.preimage (hr.comp continuous_subtype_val)).isCompact
  have hcoreMap : Continuous (fun x : {x : X // r x ∈ B'} => (x.1, (j x).1)) :=
    continuous_subtype_val.prodMk (continuous_subtype_val.comp j.continuous)
  have hann : IsCompact {p : X × {y : Y // s y ∈ B} |
      r p.1 ∈ B ∧ r p.1 ∉ interior U ∧ r (j.symm p.2).1 = i (r p.1)} := by
    apply IsClosed.isCompact
    exact (hB.preimage (hr.comp continuous_fst)).inter
      (((isOpen_interior.preimage (hr.comp continuous_fst)).isClosed_compl).inter
        (isClosed_eq (hr.comp (continuous_subtype_val.comp
          (j.symm.continuous.comp continuous_snd)))
          (i.continuous.comp (hr.comp continuous_fst))))
  have hannMap : Continuous (fun p : X × {y : Y // s y ∈ B} => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact (hout.union (hcore.image hcoreMap).isClosed).union (hann.image hannMap).isClosed

/-- The boundary extension identity makes the new base map agree with the old
one on the closed exterior. It is stated in the target-cell coordinates. -/
theorem localReplacementBase_eq_outside
    (hboundary : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      r (j.symm y).1 = i (s y.1))
    {y : Y} (hy : s y ∉ interior B) :
    localReplacementBase r s B B' i j y = s y := by
  classical
  by_cases hyB : s y ∈ B
  · rw [localReplacementBase_of_mem r s B B' i j hyB,
      hboundary ⟨y, hyB⟩ hy, i.symm_apply_apply]
  · exact localReplacementBase_of_not_mem r s B B' i j hyB

/-- The piecewise base map is continuous, proved by pasting on two closed sets. -/
theorem continuous_localReplacementBase
    (hr : Continuous r) (hs : Continuous s) (hB : IsClosed B)
    (hboundary : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      r (j.symm y).1 = i (s y.1)) :
    Continuous (localReplacementBase r s B B' i j) := by
  have hin : ContinuousOn (localReplacementBase r s B B' i j) (s ⁻¹' B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun y : {y : Y // s y ∈ B} =>
      localReplacementBase r s B B' i j y.1)
    convert i.symm.continuous.comp (hr.comp
      (continuous_subtype_val.comp j.symm.continuous)) using 1
    funext y
    exact localReplacementBase_of_mem r s B B' i j y.2
  have hout : ContinuousOn (localReplacementBase r s B B' i j)
      (s ⁻¹' interior B)ᶜ := by
    apply hs.continuousOn.congr
    intro y hy
    exact localReplacementBase_eq_outside r s B B' i j hboundary hy
  have hcover : (s ⁻¹' B) ∪ (s ⁻¹' interior B)ᶜ = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : s y ∈ interior B
    · exact Or.inl (show s y ∈ B from interior_subset hy)
    · exact Or.inr hy
  rw [← continuousOn_univ, ← hcover]
  exact hin.union_of_isClosed hout (hB.preimage hs)
    ((isOpen_interior.preimage hs).isClosed_compl)

/-- Both projections of the relation remain full. This is proved by choosing
points in the original fibers, not supplied as a property of the new relation. -/
theorem localReplacementRelation_full
    (hrsurj : Function.Surjective r)
    (hU : U ⊆ B) (hiU : ∀ z ∈ U, i z = z) (hiB : i '' B = B')
    {R : Relation X Y}
    (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (hleft : ∀ x, ∃ y, (x, y) ∈ R) (hright : ∀ y, ∃ x, (x, y) ∈ R) :
    (∀ x, ∃ y, (x, y) ∈ localReplacementRelation r s B B' U i j R) ∧
      (∀ y, ∃ x, (x, y) ∈ localReplacementRelation r s B B' U i j R) := by
  constructor
  · intro x
    by_cases hx : r x ∉ interior B
    · obtain ⟨y, hxy⟩ := hleft x
      exact ⟨y, Or.inl (Or.inl ⟨hxy, hx⟩)⟩
    · have hxB : r x ∈ B := interior_subset (not_not.mp hx)
      by_cases hxU : r x ∈ U
      · have hxB' : r x ∈ B' := by
          rw [← hiB]
          exact ⟨r x, hU hxU, hiU (r x) hxU⟩
        let z : {x : X // r x ∈ B'} := ⟨x, hxB'⟩
        exact ⟨(j z).1, Or.inl (Or.inr ⟨z, hxU, rfl⟩)⟩
      · obtain ⟨x', hx'⟩ := hrsurj (i (r x))
        have hx'B' : r x' ∈ B' := by
          rw [hx', ← hiB]
          exact mem_image_of_mem i hxB
        let z : {x : X // r x ∈ B'} := ⟨x', hx'B'⟩
        refine ⟨(j z).1, Or.inr ⟨(x, j z), ?_, rfl⟩⟩
        refine ⟨hxB, fun hxI => hxU (interior_subset hxI), ?_⟩
        simpa [z] using hx'
  · intro y
    by_cases hy : s y ∈ B
    · let w : {y : Y // s y ∈ B} := ⟨y, hy⟩
      let z := j.symm w
      let t := i.symm (r z.1)
      have htB : t ∈ B := by
        have ht : i t ∈ B' := by simpa [t] using z.2
        rw [← hiB] at ht
        obtain ⟨a, ha, heq⟩ := ht
        exact (i.injective heq) ▸ ha
      by_cases htU : t ∈ U
      · have hzU : r z.1 ∈ U := by
          have heq : r z.1 = t := by
            calc
              r z.1 = i t := (i.apply_symm_apply _).symm
              _ = t := hiU t htU
          rwa [heq]
        refine ⟨z.1, Or.inl (Or.inr ⟨z, hzU, ?_⟩)⟩
        simp [z, w]
      · obtain ⟨x, hx⟩ := hrsurj t
        refine ⟨x, Or.inr ⟨(x, w), ?_, rfl⟩⟩
        refine ⟨hx ▸ htB, fun hxI => htU (hx ▸ interior_subset hxI), ?_⟩
        change r z.1 = i (r x)
        rw [hx]
        exact (i.apply_symm_apply _).symm
    · obtain ⟨x, hxy⟩ := hright y
      have hx : r x ∉ interior B := by
        rw [hbase (x, y) hxy]
        exact fun h => hy (interior_subset h)
      exact ⟨x, Or.inl (Or.inl ⟨hxy, hx⟩)⟩

/-- The new relation still lies over equal base points for the newly constructed
base map. The original base map `r` is unchanged. -/
theorem localReplacementRelation_base
    (hiU : ∀ z ∈ U, i z = z)
    (hboundary : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      r (j.symm y).1 = i (s y.1))
    {R : Relation X Y} (hbase : ∀ p ∈ R, r p.1 = s p.2) :
    ∀ p ∈ localReplacementRelation r s B B' U i j R,
      r p.1 = localReplacementBase r s B B' i j p.2 := by
  rintro p ((h | h) | h)
  · rw [localReplacementBase_eq_outside r s B B' i j hboundary
      (by
        intro hz
        exact h.2 ((hbase p h.1).symm ▸ hz))]
    exact hbase p h.1
  · obtain ⟨x, hxU, rfl⟩ := h
    rw [localReplacementBase_of_mem r s B B' i j (j x).2]
    simp only [j.symm_apply_apply]
    calc
      r x.1 = i.symm (i (r x.1)) := (i.symm_apply_apply _).symm
      _ = i.symm (r x.1) := congrArg i.symm (hiU (r x.1) hxU)
  · obtain ⟨⟨x, y⟩, ⟨_, _, hxy⟩, rfl⟩ := h
    rw [localReplacementBase_of_mem r s B B' i j y.2, hxy,
      i.symm_apply_apply]

/-- The replacement stays in the prescribed relation neighborhood provided the
actual rectangle over the cell is contained in it, as in Freedman's condition A. -/
theorem localReplacementRelation_subset
    (hU : U ⊆ B) {R N : Relation X Y} (hRN : R ⊆ N)
    (hrect : (r ⁻¹' B) ×ˢ (s ⁻¹' B) ⊆ N) :
    localReplacementRelation r s B B' U i j R ⊆ N := by
  rintro p ((h | h) | h)
  · exact hRN h.1
  · obtain ⟨x, hxU, rfl⟩ := h
    exact hrect ⟨hU hxU, (j x).2⟩
  · obtain ⟨⟨x, y⟩, ⟨hxB, _, _⟩, rfl⟩ := h
    exact hrect ⟨hxB, y.2⟩

/-- Full projection plus the proved base identity makes the piecewise base map
surjective. -/
theorem surjective_localReplacementBase
    (hrsurj : Function.Surjective r)
    (hU : U ⊆ B) (hiU : ∀ z ∈ U, i z = z) (hiB : i '' B = B')
    (hboundary : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      r (j.symm y).1 = i (s y.1))
    {R : Relation X Y} (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (hleft : ∀ x, ∃ y, (x, y) ∈ R) (hright : ∀ y, ∃ x, (x, y) ∈ R) :
    Function.Surjective (localReplacementBase r s B B' i j) := by
  intro a
  obtain ⟨x, hx⟩ := hrsurj a
  obtain ⟨y, hxy⟩ := (localReplacementRelation_full r s B B' U i j
    hrsurj hU hiU hiB hbase hleft hright).1 x
  exact ⟨y, (localReplacementRelation_base r s B B' U i j hiU
    hboundary hbase (x, y) hxy).symm.trans hx⟩

/-- Over the unchanged exterior the right fibers are exactly the old fibers. -/
theorem rightFiber_localReplacementRelation_outside
    {R : Relation X Y} (hbase : ∀ p ∈ R, r p.1 = s p.2)
    {y : Y} (hy : s y ∉ B) :
    rightFiber (localReplacementRelation r s B B' U i j R) y = rightFiber R y := by
  ext x
  constructor
  · rintro ((h | h) | h)
    · exact h.1
    · obtain ⟨z, _, heq⟩ := h
      have hyz : (j z).1 = y := congrArg Prod.snd heq
      exact (hy (hyz ▸ (j z).2)).elim
    · obtain ⟨⟨x', y'⟩, _, heq⟩ := h
      have hyz : y'.1 = y := congrArg Prod.snd heq
      exact (hy (hyz ▸ y'.2)).elim
  · intro hxy
    exact Or.inl (Or.inl ⟨hxy, by
      rw [hbase (x, y) hxy]
      exact fun h => hy (interior_subset h)⟩)

/-- The source-side relation is exactly unchanged off the replacement cell. -/
theorem localReplacementRelation_iff_outside
    (hUB : U ⊆ B) {R : Relation X Y} {x : X} {y : Y} (hx : r x ∉ B) :
    (x, y) ∈ localReplacementRelation r s B B' U i j R ↔ (x, y) ∈ R := by
  constructor
  · rintro ((h | h) | h)
    · exact h.1
    · obtain ⟨z, hz, heq⟩ := h
      have heq' : z.1 = x := congrArg Prod.fst heq
      exact (hx (heq' ▸ hUB hz)).elim
    · obtain ⟨⟨x', _⟩, ⟨hx'B, _, _⟩, heq⟩ := h
      have heq' : x' = x := congrArg Prod.fst heq
      exact (hx (heq' ▸ hx'B)).elim
  · intro hxy
    exact Or.inl (Or.inl ⟨hxy, fun h => hx (interior_subset h)⟩)

/-- Every point of the inner cell now has a singleton inverse relation. The only
extra input is the absence of singular fibers on the boundary of the inner
cell, not a shrinking statement. -/
theorem rightFiber_localReplacementRelation_core
    (hUB : U ⊆ interior B) (hiU : ∀ a ∈ U, i a = a)
    (hboundary : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      r (j.symm y).1 = i (s y.1))
    (hsingle : ∀ x x', r x ∈ U → r x ∉ interior U → r x = r x' → x = x')
    {R : Relation X Y} (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (z : {x : X // r x ∈ B'}) (hz : r z.1 ∈ U) :
    rightFiber (localReplacementRelation r s B B' U i j R) (j z).1 = {z.1} := by
  have hnewbase : localReplacementBase r s B B' i j (j z).1 = r z.1 := by
    rw [localReplacementBase_of_mem r s B B' i j (j z).2]
    simp only [j.symm_apply_apply]
    calc
      i.symm (r z.1) = i.symm (i (r z.1)) := congrArg i.symm (hiU _ hz).symm
      _ = r z.1 := i.symm_apply_apply _
  ext x
  constructor
  · intro hxy
    have heq : r x = r z.1 :=
      (localReplacementRelation_base r s B B' U i j hiU hboundary hbase
        (x, (j z).1) hxy).trans hnewbase
    rcases hxy with (hout | hcore) | hann
    · exact (hout.2 (heq ▸ hUB hz)).elim
    · obtain ⟨z', _, heq'⟩ := hcore
      have hj : j z' = j z := Subtype.ext (congrArg Prod.snd heq')
      have hzz : z' = z := j.injective hj
      have hx : z'.1 = x := congrArg Prod.fst heq'
      exact hx.symm.trans (congrArg Subtype.val hzz)
    · obtain ⟨⟨x', y'⟩, ⟨_, hx'I, _⟩, hp⟩ := hann
      have hxx' : x' = x := congrArg Prod.fst hp
      subst x'
      exact hsingle x z.1 (heq ▸ hz) hx'I heq
  · intro hx
    have hx' : x = z.1 := hx
    subst x
    exact Or.inl (Or.inr ⟨z, hz, rfl⟩)

/-- The replacement base map takes the replacement inverse-image cell into
`B`. This uses the specified equation `i '' B = B'`. -/
theorem localReplacementBase_mem
    (hiB : i '' B = B') {y : Y} (hy : s y ∈ B) :
    localReplacementBase r s B B' i j y ∈ B := by
  rw [localReplacementBase_of_mem r s B B' i j hy]
  have hz := (j.symm ⟨y, hy⟩).2
  have hz' : r (j.symm ⟨y, hy⟩).1 ∈ i '' B := by
    rw [hiB]
    exact hz
  obtain ⟨a, ha, heq⟩ := hz'
  rw [← heq, i.symm_apply_apply]
  exact ha

/-- The inner singleton description expressed in the new base coordinates. -/
theorem rightFiber_localReplacementRelation_singleton
    (hUB : U ⊆ interior B) (hiU : ∀ a ∈ U, i a = a)
    (hboundary : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      r (j.symm y).1 = i (s y.1))
    (hsingle : ∀ x x', r x ∈ U → r x ∉ interior U → r x = r x' → x = x')
    {R : Relation X Y} (hbase : ∀ p ∈ R, r p.1 = s p.2)
    {y : Y} (hy : s y ∈ B)
    (hnew : localReplacementBase r s B B' i j y ∈ U) :
    ∃ x, rightFiber (localReplacementRelation r s B B' U i j R) y = {x} := by
  let z := j.symm (⟨y, hy⟩ : {y : Y // s y ∈ B})
  have hzU : r z.1 ∈ U := by
    have hval : i.symm (r z.1) ∈ U := by
      simpa only [localReplacementBase_of_mem r s B B' i j hy] using hnew
    have heq : r z.1 = i.symm (r z.1) := by
      calc
        r z.1 = i (i.symm (r z.1)) := (i.apply_symm_apply _).symm
        _ = i.symm (r z.1) := hiU _ hval
    exact heq ▸ hval
  refine ⟨z.1, ?_⟩
  have h := rightFiber_localReplacementRelation_core r s B B' U i j hUB hiU
    hboundary hsingle hbase z hzU
  simpa [z] using h

end LocalReplacement

section LocalReplacementDiameter

variable {X Y Z : Type*} [MetricSpace X] [CompactSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
  (r : X → Z) (s : Y → Z) (B B' U : Set Z) (i : Z ≃ₜ Z)
  (j : {x : X // r x ∈ B'} ≃ₜ {y : Y // s y ∈ B})

/-- Quantitative form of the local patch: old exterior fibers stay small, inner
fibers become singletons, and the annular fibers are contained in the old small
`r`-fibers. These are precisely the three regions of the construction. -/
theorem rightFiber_diam_localReplacementRelation_lt
    {ε : ℝ} (hε : 0 < ε)
    (hUB : U ⊆ interior B) (hiU : ∀ a ∈ U, i a = a) (hiB : i '' B = B')
    (hboundary : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      r (j.symm y).1 = i (s y.1))
    (hsingle : ∀ x x', r x ∈ U → r x ∉ interior U → r x = r x' → x = x')
    {R : Relation X Y} (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (houtside : ∀ y, s y ∉ B → Metric.diam (rightFiber R y) < ε)
    (hannulus : ∀ a ∈ B, a ∉ U → Metric.diam (r ⁻¹' {a}) < ε) :
    ∀ y, Metric.diam (rightFiber (localReplacementRelation r s B B' U i j R) y) < ε := by
  intro y
  by_cases hy : s y ∈ B
  · by_cases hnew : localReplacementBase r s B B' i j y ∈ U
    · obtain ⟨x, hx⟩ := rightFiber_localReplacementRelation_singleton
        r s B B' U i j hUB hiU hboundary hsingle hbase hy hnew
      simpa only [hx, Metric.diam_singleton] using hε
    · have hsub : rightFiber (localReplacementRelation r s B B' U i j R) y ⊆
          r ⁻¹' {localReplacementBase r s B B' i j y} := by
        intro x hx
        exact localReplacementRelation_base r s B B' U i j hiU hboundary hbase (x, y) hx
      exact (Metric.diam_mono hsub Metric.isBounded_of_compactSpace).trans_lt
        (hannulus _ (localReplacementBase_mem r s B B' i j hiB hy) hnew)
  · rw [rightFiber_localReplacementRelation_outside r s B B' U i j hbase hy]
    exact houtside y hy

/-- A complete local patch assembled from the explicit geometric input maps.
This is the algebraic replacement step of Lemma 9.2, conditional only on the
listed cell geometry and on the old-fiber estimates. It does not assert the
existence of those geometric inputs. -/
theorem exists_localReplacement [CompactSpace Y] [T2Space Y] [T2Space Z]
    (hr : Continuous r) (hs : Continuous s) (hrsurj : Function.Surjective r)
    (hB : IsClosed B) (hB' : IsClosed B') (hU : IsClosed U)
    {ε : ℝ} (hε : 0 < ε)
    (hUB : U ⊆ interior B) (hiU : ∀ a ∈ U, i a = a) (hiB : i '' B = B')
    (hboundary : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      r (j.symm y).1 = i (s y.1))
    (hsingle : ∀ x x', r x ∈ U → r x ∉ interior U → r x = r x' → x = x')
    {R N : Relation X Y} (hR : IsClosed R) (hRN : R ⊆ N)
    (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (hleft : ∀ x, ∃ y, (x, y) ∈ R) (hright : ∀ y, ∃ x, (x, y) ∈ R)
    (hrect : (r ⁻¹' B) ×ˢ (s ⁻¹' B) ⊆ N)
    (houtside : ∀ y, s y ∉ B → Metric.diam (rightFiber R y) < ε)
    (hannulus : ∀ a ∈ B, a ∉ U → Metric.diam (r ⁻¹' {a}) < ε) :
    ∃ (R' : Relation X Y) (s' : Y → Z),
      IsClosed R' ∧ Continuous s' ∧ Function.Surjective s' ∧
      (∀ x, ∃ y, (x, y) ∈ R') ∧ (∀ y, ∃ x, (x, y) ∈ R') ∧
      (∀ p ∈ R', r p.1 = s' p.2) ∧ R' ⊆ N ∧
      (∀ y, Metric.diam (rightFiber R' y) < ε) := by
  have hUB' : U ⊆ B := hUB.trans interior_subset
  have hfull := localReplacementRelation_full r s B B' U i j hrsurj
    hUB' hiU hiB hbase hleft hright
  refine ⟨localReplacementRelation r s B B' U i j R,
    localReplacementBase r s B B' i j, ?_, ?_, ?_, hfull.1, hfull.2, ?_, ?_, ?_⟩
  · exact isClosed_localReplacementRelation r s B B' U i j hr hs hB hB' hU hR
  · exact continuous_localReplacementBase r s B B' i j hr hs hB hboundary
  · exact surjective_localReplacementBase r s B B' U i j hrsurj hUB' hiU hiB
      hboundary hbase hleft hright
  · exact localReplacementRelation_base r s B B' U i j hiU hboundary hbase
  · exact localReplacementRelation_subset r s B B' U i j hUB' hRN hrect
  · exact rightFiber_diam_localReplacementRelation_lt r s B B' U i j hε hUB
      hiU hiB hboundary hsingle hbase houtside hannulus

end LocalReplacementDiameter

end Poincare4D
