import Poincare4D.LocalReplacement
import Poincare4D.FiniteShrinking

/-!
Exact fiber transport and singular-value calculation for the explicit local
replacement. The calculation needs only the actual homeomorphisms `i`, `j` and
`i '' B = B'`. Boundary compatibility is needed for continuity, but is not an
extra input to this set-theoretic calculation.
-/

namespace Poincare4D

open Set _root_.Topology

section FiberTransport

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
  (r : X → Z) (s : Y → Z) (B B' : Set Z) (i : Z ≃ₜ Z)
  (j : {x : X // r x ∈ B'} ≃ₜ {y : Y // s y ∈ B})

/-- The changed base map preserves exactly the inverse-image replacement cell. -/
theorem localReplacementBase_mem_iff (hiB : i '' B = B') (y : Y) :
    localReplacementBase r s B B' i j y ∈ B ↔ s y ∈ B := by
  constructor
  · intro hnew
    by_contra hold
    rw [localReplacementBase_of_not_mem r s B B' i j hold] at hnew
    exact hold hnew
  · exact localReplacementBase_mem r s B B' i j hiB

/-- Each fiber over the complement of `B` is the old `s`-fiber, with the
underlying point unchanged in both directions. -/
def localReplacementFiberEquivOutside (hiB : i '' B = B')
    (a : Z) (ha : a ∉ B) :
    {y : Y // localReplacementBase r s B B' i j y = a} ≃ {y : Y // s y = a} where
  toFun y := ⟨y.1, by
    have hy : s y.1 ∉ B := by
      intro hyB
      exact ha (y.2 ▸ (localReplacementBase_mem r s B B' i j hiB hyB))
    simpa only [localReplacementBase_of_not_mem r s B B' i j hy] using y.2⟩
  invFun y := ⟨y.1, by
    have hy : s y.1 ∉ B := by rwa [y.2]
    simpa only [localReplacementBase_of_not_mem r s B B' i j hy] using y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every new fiber over `a ∈ B` is explicitly equivalent to the old
`r`-fiber over `i a`; the maps are restrictions of `j.symm` and `j`. -/
noncomputable def localReplacementFiberEquivInside (hiB : i '' B = B')
    (a : Z) (ha : a ∈ B) :
    {y : Y // localReplacementBase r s B B' i j y = a} ≃ {x : X // r x = i a} where
  toFun y := by
    have hy : s y.1 ∈ B := (localReplacementBase_mem_iff r s B B' i j hiB y.1).mp
      (y.2.symm ▸ ha)
    refine ⟨(j.symm ⟨y.1, hy⟩).1, ?_⟩
    have hval := congrArg i y.2
    rw [localReplacementBase_of_mem r s B B' i j hy, i.apply_symm_apply] at hval
    exact hval
  invFun x := by
    have hx : r x.1 ∈ B' := by
      rw [x.2, ← hiB]
      exact mem_image_of_mem i ha
    let z : {x : X // r x ∈ B'} := ⟨x.1, hx⟩
    refine ⟨(j z).1, ?_⟩
    rw [localReplacementBase_of_mem r s B B' i j (j z).2]
    simp only [j.symm_apply_apply]
    change i.symm (r x.1) = a
    rw [x.2, i.symm_apply_apply]
  left_inv y := by
    apply Subtype.ext
    simp only [j.apply_symm_apply]
  right_inv x := by
    apply Subtype.ext
    simp only [j.symm_apply_apply]

/-- Two distinct points of an actual fiber characterize a singular value. -/
theorem mem_singularValues_iff_distinct_fiber {A C : Type*} (f : A → C) (a : C) :
    a ∈ SingularValues f ↔ ∃ x x' : {x : A // f x = a}, x ≠ x' := by
  constructor
  · rintro ⟨x, x', hne, hx, hx'⟩
    exact ⟨⟨x, hx⟩, ⟨x', hx'⟩, fun h => hne (congrArg Subtype.val h)⟩
  · rintro ⟨x, x', hne⟩
    exact ⟨x.1, x'.1, fun h => hne (Subtype.ext h), x.2, x'.2⟩

private theorem exists_distinct_iff_equiv {A C : Type*} (e : A ≃ C) :
    (∃ x x' : A, x ≠ x') ↔ ∃ y y' : C, y ≠ y' := by
  constructor
  · rintro ⟨x, x', hne⟩
    exact ⟨e x, e x', fun h => hne (e.injective h)⟩
  · rintro ⟨y, y', hne⟩
    exact ⟨e.symm y, e.symm y', fun h => hne (e.symm.injective h)⟩

/-- Exact singularity calculation in the inner replacement cell. -/
theorem singular_localReplacementBase_inside (hiB : i '' B = B')
    {a : Z} (ha : a ∈ B) :
    a ∈ SingularValues (localReplacementBase r s B B' i j) ↔ i a ∈ SingularValues r := by
  rw [mem_singularValues_iff_distinct_fiber, mem_singularValues_iff_distinct_fiber]
  exact exists_distinct_iff_equiv (localReplacementFiberEquivInside r s B B' i j hiB a ha)

/-- Exact singularity calculation outside the replacement cell. -/
theorem singular_localReplacementBase_outside (hiB : i '' B = B')
    {a : Z} (ha : a ∉ B) :
    a ∈ SingularValues (localReplacementBase r s B B' i j) ↔ a ∈ SingularValues s := by
  rw [mem_singularValues_iff_distinct_fiber, mem_singularValues_iff_distinct_fiber]
  exact exists_distinct_iff_equiv (localReplacementFiberEquivOutside r s B B' i j hiB a ha)

/-- The singular values of the explicitly constructed new base map. Neither the
formula nor a fiber correspondence is an assumed hypothesis. -/
theorem singularValues_localReplacementBase (hiB : i '' B = B') :
    SingularValues (localReplacementBase r s B B' i j) =
      (SingularValues s \ B) ∪ (B ∩ i ⁻¹' SingularValues r) := by
  ext a
  by_cases ha : a ∈ B
  · simp only [mem_union, mem_sdiff, mem_inter_iff, mem_preimage, ha, not_true_eq_false,
      and_false, false_or, true_and]
    exact singular_localReplacementBase_inside r s B B' i j hiB ha
  · simp only [mem_union, mem_sdiff, mem_inter_iff, mem_preimage, ha, not_false_eq_true,
      and_true, false_and, or_false]
    exact singular_localReplacementBase_outside r s B B' i j hiB ha

/-- When the old singular values of `s` avoid the small cell and all singular
values of `r` lie in the large cell, the exact formula has this simpler form. -/
theorem singularValues_localReplacementBase_union
    (hiB : i '' B = B') (hrB' : SingularValues r ⊆ B')
    (hsB : Disjoint (SingularValues s) B) :
    SingularValues (localReplacementBase r s B B' i j) =
      SingularValues s ∪ i ⁻¹' SingularValues r := by
  rw [singularValues_localReplacementBase r s B B' i j hiB]
  ext a
  have hsnot : a ∈ SingularValues s → a ∉ B := fun ha =>
    fun haB => disjoint_left.mp hsB ha haB
  have hrin : i a ∈ SingularValues r → a ∈ B := by
    intro ha
    have haB' : i a ∈ B' := hrB' ha
    have haimage : i a ∈ i '' B := by simpa only [hiB] using haB'
    obtain ⟨b, hb, heq⟩ := haimage
    exact (i.injective heq) ▸ hb
  simp only [mem_union, mem_sdiff, mem_inter_iff, mem_preimage]
  constructor
  · rintro (⟨ha, _⟩ | ⟨_, ha⟩)
    · exact Or.inl ha
    · exact Or.inr ha
  · rintro (ha | ha)
    · exact Or.inl ⟨ha, hsnot ha⟩
    · exact Or.inr ⟨hrin ha, ha⟩

/-- Freedman's three singular-set changes, derived from the actual fiber
transport. The separation hypothesis is exactly the perturbation requirement
on the two singular sets outside `U`; it is not a hypothesis asserting any of
the three resulting identities. -/
theorem singularPartition_localReplacementBase
    (U : Set Z) (hUB : U ⊆ B) (hiU : ∀ a ∈ U, i a = a)
    (hiB : i '' B = B') (hrB' : SingularValues r ⊆ B')
    (hsB : Disjoint (SingularValues s) B)
    (hsep : Disjoint (SingularValues r \ U) ((i ⁻¹' SingularValues r) \ U)) :
    (SingularValues r \ SingularValues (localReplacementBase r s B B' i j) =
      (SingularValues r \ SingularValues s) \ U) ∧
    (SingularValues (localReplacementBase r s B B' i j) \ SingularValues r =
      (SingularValues s \ SingularValues r) ∪ ((i ⁻¹' SingularValues r) \ U)) ∧
    (SingularValues r ∩ SingularValues (localReplacementBase r s B B' i j) =
      (SingularValues r ∩ SingularValues s) ∪
        ((SingularValues r \ SingularValues s) ∩ U)) := by
  let E := SingularValues r
  let F := SingularValues s
  let P := i ⁻¹' SingularValues r
  have hnew : SingularValues (localReplacementBase r s B B' i j) = F ∪ P :=
    singularValues_localReplacementBase_union r s B B' i j hiB hrB' hsB
  have hFU (a : Z) (ha : a ∈ U) : a ∉ F := by
    intro hf
    exact disjoint_left.mp hsB hf (hUB ha)
  have hPU (a : Z) (ha : a ∈ U) : a ∈ P ↔ a ∈ E := by
    change i a ∈ SingularValues r ↔ a ∈ SingularValues r
    rw [hiU a ha]
  have hEP (a : Z) (haU : a ∉ U) (haE : a ∈ E) : a ∉ P := by
    intro haP
    exact disjoint_left.mp hsep ⟨haE, haU⟩ ⟨haP, haU⟩
  change (E \ SingularValues (localReplacementBase r s B B' i j) = (E \ F) \ U) ∧
    (SingularValues (localReplacementBase r s B B' i j) \ E = (F \ E) ∪ (P \ U)) ∧
    (E ∩ SingularValues (localReplacementBase r s B B' i j) = (E ∩ F) ∪ ((E \ F) ∩ U))
  rw [hnew]
  constructor
  · ext a
    by_cases haU : a ∈ U
    · have hf := hFU a haU
      have hp := hPU a haU
      simp only [mem_sdiff, mem_union]
      aesop
    · by_cases haE : a ∈ E
      · have hp := hEP a haU haE
        simp [haU, haE, hp]
      · simp [haE]
  constructor
  · ext a
    by_cases haU : a ∈ U
    · have hf := hFU a haU
      have hp := hPU a haU
      simp only [mem_sdiff, mem_union]
      aesop
    · by_cases haE : a ∈ E
      · have hp := hEP a haU haE
        simp [haU, haE, hp]
      · simp [haU, haE]
  · ext a
    by_cases haU : a ∈ U
    · have hf := hFU a haU
      have hp := hPU a haU
      simp only [mem_sdiff, mem_union, mem_inter_iff]
      aesop
    · by_cases haE : a ∈ E
      · have hp := hEP a haU haE
        simp [haU, haE, hp]
      · simp [haE]

/-- The new base map agrees with `s` on every protected set disjoint from `B`. -/
theorem localReplacementBase_eqOn_protected
    (C : Set Z) (hCB : Disjoint C B) :
    EqOn (localReplacementBase r s B B' i j) s (s ⁻¹' C) := by
  intro y hy
  exact localReplacementBase_of_not_mem r s B B' i j
    (fun hyB => disjoint_left.mp hCB hy hyB)

/-- The source and target protected inverse-image sets are preserved exactly. -/
theorem localReplacementBase_preimage_protected
    (hiB : i '' B = B') (C : Set Z) (hCB : Disjoint C B) :
    (localReplacementBase r s B B' i j) ⁻¹' C = s ⁻¹' C := by
  ext y
  change localReplacementBase r s B B' i j y ∈ C ↔ s y ∈ C
  constructor
  · intro hy
    have hnewnotB : localReplacementBase r s B B' i j y ∉ B :=
      fun hyB => disjoint_left.mp hCB hy hyB
    have hyB : s y ∉ B := by
      intro hyB
      exact hnewnotB (localReplacementBase_mem r s B B' i j hiB hyB)
    simpa only [localReplacementBase_of_not_mem r s B B' i j hyB] using hy
  · intro hy
    rw [localReplacementBase_eqOn_protected r s B B' i j C hCB hy]
    exact hy

/-- The relation restricted over an old protected base set is unchanged. -/
theorem localReplacementRelation_protected
    (U C : Set Z) (hUB : U ⊆ B) (hCB : Disjoint C B) (R : Relation X Y) :
    localReplacementRelation r s B B' U i j R ∩ ((r ⁻¹' C) ×ˢ (univ : Set Y)) =
      R ∩ ((r ⁻¹' C) ×ˢ (univ : Set Y)) := by
  ext p
  by_cases hpC : r p.1 ∈ C
  · have hpB : r p.1 ∉ B := fun hpB => disjoint_left.mp hCB hpC hpB
    simpa only [mem_inter_iff, mem_prod, mem_preimage, mem_univ, and_true,
      hpC, and_true] using
      localReplacementRelation_iff_outside r s B B' U i j hUB (R := R) hpB
  · simp only [mem_inter_iff, mem_prod, mem_preimage, mem_univ, and_true, hpC, and_false]

/-- Restrict the actual cell homeomorphism to an arbitrary inner base set.
This is the new homeomorphism on the added common-singularity region. -/
noncomputable def localReplacementCoreHomeomorph
    (U C : Set Z) (hCU : C ⊆ U) (hUB : U ⊆ B)
    (hiU : ∀ a ∈ U, i a = a) (hiB : i '' B = B') :
    (r ⁻¹' C) ≃ₜ ((localReplacementBase r s B B' i j) ⁻¹' C) where
  toFun x := by
    have hxU : r x.1 ∈ U := hCU x.2
    have hxB' : r x.1 ∈ B' := by
      rw [← hiB]
      exact ⟨r x.1, hUB hxU, hiU _ hxU⟩
    let z : {x : X // r x ∈ B'} := ⟨x.1, hxB'⟩
    refine ⟨(j z).1, ?_⟩
    change localReplacementBase r s B B' i j (j z).1 ∈ C
    rw [localReplacementBase_of_mem r s B B' i j (j z).2]
    simp only [j.symm_apply_apply]
    have hfix : i.symm (r z.1) = r z.1 := by
      calc
        i.symm (r z.1) = i.symm (i (r z.1)) := congrArg i.symm (hiU _ hxU).symm
        _ = r z.1 := i.symm_apply_apply _
    rw [hfix]
    exact x.2
  invFun y := by
    have hyU : localReplacementBase r s B B' i j y.1 ∈ U := hCU y.2
    have hyB : s y.1 ∈ B := (localReplacementBase_mem_iff r s B B' i j hiB y.1).mp
      (hUB hyU)
    let z := j.symm (⟨y.1, hyB⟩ : {y : Y // s y ∈ B})
    refine ⟨z.1, ?_⟩
    have heq : r z.1 = localReplacementBase r s B B' i j y.1 := by
      calc
        r z.1 = i (i.symm (r z.1)) := (i.apply_symm_apply _).symm
        _ = i (localReplacementBase r s B B' i j y.1) := by
          rw [localReplacementBase_of_mem r s B B' i j hyB]
        _ = localReplacementBase r s B B' i j y.1 := hiU _ hyU
    change r z.1 ∈ C
    rw [heq]
    exact y.2
  left_inv x := by
    apply Subtype.ext
    simp only [j.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    simp only [j.apply_symm_apply]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (j.continuous.comp
      (continuous_subtype_val.subtype_mk _))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (j.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

/-- On the inner source cell the explicitly constructed relation is exactly
the graph of `j`, including its boundary. -/
theorem localReplacementRelation_graph_core
    (U : Set Z) (hUB : U ⊆ interior B) (hiU : ∀ a ∈ U, i a = a)
    (hsingle : ∀ x x', r x ∈ U → r x ∉ interior U → r x = r x' → x = x')
    (R : Relation X Y) (z : {x : X // r x ∈ B'}) (hzU : r z.1 ∈ U) (y : Y) :
    (z.1, y) ∈ localReplacementRelation r s B B' U i j R ↔ (j z).1 = y := by
  constructor
  · rintro ((hout | hcore) | hann)
    · exact (hout.2 (hUB hzU)).elim
    · obtain ⟨z', _, heq⟩ := hcore
      have hzz : z' = z := Subtype.ext (congrArg Prod.fst heq)
      exact (congrArg (fun w => (j w).1) hzz).symm.trans (congrArg Prod.snd heq)
    · obtain ⟨⟨x, y'⟩, ⟨_, hxI, hrel⟩, heq⟩ := hann
      have hxz : x = z.1 := congrArg Prod.fst heq
      have hyy : y'.1 = y := congrArg Prod.snd heq
      have hxU : r x ∈ U := hxz.symm ▸ hzU
      have hrxz : r x = r (j.symm y').1 :=
        (hiU _ hxU).symm.trans hrel.symm
      have hxeq : x = (j.symm y').1 := hsingle x _ hxU hxI hrxz
      have hzeq : z = j.symm y' := Subtype.ext (hxz.symm.trans hxeq)
      rw [hzeq, j.apply_symm_apply]
      exact hyy
  · intro hzy
    exact Or.inl (Or.inr ⟨z, hzU, Prod.ext rfl hzy⟩)

/-- The actual inner homeomorphism has exactly the graph of `R'`. -/
theorem localReplacementCoreHomeomorph_graph
    (U C : Set Z) (hCU : C ⊆ U) (hUB : U ⊆ interior B)
    (hiU : ∀ a ∈ U, i a = a) (hiB : i '' B = B')
    (hsingle : ∀ x x', r x ∈ U → r x ∉ interior U → r x = r x' → x = x')
    (R : Relation X Y) :
    ∀ x : r ⁻¹' C, ∀ y : (localReplacementBase r s B B' i j) ⁻¹' C,
      (x.1, y.1) ∈ localReplacementRelation r s B B' U i j R ↔
        (localReplacementCoreHomeomorph r s B B' i j U C hCU
          (hUB.trans interior_subset) hiU hiB x).1 = y.1 := by
  intro x y
  have hxU : r x.1 ∈ U := hCU x.2
  have hxB' : r x.1 ∈ B' := by
    rw [← hiB]
    exact ⟨r x.1, interior_subset (hUB hxU), hiU _ hxU⟩
  exact localReplacementRelation_graph_core r s B B' i j U hUB hiU hsingle R
    ⟨x.1, hxB'⟩ hxU y.1

/-- An old homeomorphism over a protected region transports to exactly the new
protected inverse-image set, since this set is proved equal to the old one. -/
noncomputable def localReplacementProtectedHomeomorph
    (hiB : i '' B = B') (C : Set Z) (hCB : Disjoint C B)
    (k : (r ⁻¹' C) ≃ₜ (s ⁻¹' C)) :
    (r ⁻¹' C) ≃ₜ ((localReplacementBase r s B B' i j) ⁻¹' C) :=
  k.trans (Homeomorph.setCongr
    (localReplacementBase_preimage_protected r s B B' i j hiB C hCB).symm)

/-- The transported old protected homeomorphism still has exactly the graph of
`R'` on that region. -/
theorem localReplacementProtectedHomeomorph_graph
    (U C : Set Z) (hUB : U ⊆ B) (hiB : i '' B = B') (hCB : Disjoint C B)
    {R : Relation X Y} (k : (r ⁻¹' C) ≃ₜ (s ⁻¹' C))
    (hk : ∀ x : r ⁻¹' C, ∀ y : s ⁻¹' C, (x.1, y.1) ∈ R ↔ (k x).1 = y.1) :
    ∀ x : r ⁻¹' C, ∀ y : (localReplacementBase r s B B' i j) ⁻¹' C,
      (x.1, y.1) ∈ localReplacementRelation r s B B' U i j R ↔
        (localReplacementProtectedHomeomorph r s B B' i j hiB C hCB k x).1 = y.1 := by
  intro x y
  have hxB : r x.1 ∉ B := fun hxB => disjoint_left.mp hCB x.2 hxB
  rw [localReplacementRelation_iff_outside r s B B' U i j hUB hxB]
  have hyC : s y.1 ∈ C := by
    have hyeq := localReplacementBase_preimage_protected r s B B' i j hiB C hCB
    exact (Set.ext_iff.mp hyeq y.1).mp y.2
  exact hk x ⟨y.1, hyC⟩

end FiberTransport

end Poincare4D
