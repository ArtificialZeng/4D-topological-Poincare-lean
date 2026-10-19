import ClosedRegionPairPasting
import Mathlib.Topology.LocallyFinite

/-! The finite disjoint closed-region version of closed-region pair pasting.
The actual map uses the unique region's local pair homeomorphism, or identity
off all regions. Mathlib's existing locally finite closed-set pasting is used
only through its automatic finite-index instance. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology Classical

namespace Poincare4D.FiniteClosedRegionPairPasting

variable {X ι : Type*} [TopologicalSpace X]
  {S T : Set X} {K : ι → Set X}

omit [TopologicalSpace X] in
theorem region_index_unique
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    {x : X} {i j : ι} (hi : x ∈ K i) (hj : x ∈ K j) : i = j := by
  by_contra hij
  exact (Set.disjoint_left.mp (hd hij)) hi hj

/-- A boundary point of one region lies outside all region interiors. -/
theorem outside_interiors_of_region_seam
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    {x : X} {i : ι} (hi : x ∈ K i) (hx : x ∉ interior (K i)) :
    ∀ j, x ∉ interior (K j) := by
  intro j hj
  have hij := region_index_unique hd hi (interior_subset hj)
  exact hx (hij ▸ hj)

def finiteRegionMap (h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X))
    (houtside : ∀ x : X, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T))
    (x : S) : T :=
  if hx : ∃ i, (x : X) ∈ K i then
    let i := Classical.choose hx
    let z : (S ∩ K i : Set X) := ⟨x, x.property, Classical.choose_spec hx⟩
    ⟨(h i z : X), (h i z).property.1⟩
  else
    ⟨x, (houtside x (fun i hi => hx ⟨i, interior_subset hi⟩)).mp x.property⟩

theorem finiteRegionMap_on_region
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X))
    (houtside : ∀ x : X, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T))
    (i : ι) (x : S) (hx : (x : X) ∈ K i) :
    (finiteRegionMap h houtside x : X) = (h i ⟨x, x.property, hx⟩ : X) := by
  have he : ∃ j, (x : X) ∈ K j := ⟨i, hx⟩
  have hi : Classical.choose he = i :=
    region_index_unique hd (Classical.choose_spec he) hx
  simp only [finiteRegionMap, dite_eq_left he]
  have aux : ∀ (j : ι) (hj : (x : X) ∈ K j), j = i →
      (h j ⟨x, x.property, hj⟩ : X) = (h i ⟨x, x.property, hx⟩ : X) := by
    intro j hj hji
    subst j
    rfl
  exact aux _ (Classical.choose_spec he) hi

theorem finiteRegionMap_outside_regions
    (h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X))
    (houtside : ∀ x : X, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T))
    (x : S) (hx : ∀ i, (x : X) ∉ K i) :
    (finiteRegionMap h houtside x : X) = x := by
  have hn : ¬∃ i, (x : X) ∈ K i := by simpa only [not_exists] using hx
  simp only [finiteRegionMap, dite_eq_right hn]

theorem finiteRegionMap_outside_interiors
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X))
    (houtside : ∀ x : X, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ i (x : (S ∩ K i : Set X)), (x : X) ∉ interior (K i) → (h i x : X) = x)
    (x : S) (hx : ∀ i, (x : X) ∉ interior (K i)) :
    (finiteRegionMap h houtside x : X) = x := by
  by_cases hm : ∃ i, (x : X) ∈ K i
  · obtain ⟨i, hi⟩ := hm
    rw [finiteRegionMap_on_region hd h houtside i x hi]
    exact hfix i ⟨x, x.property, hi⟩ (hx i)
  · exact finiteRegionMap_outside_regions h houtside x (by simpa only [not_exists] using hm)

theorem symm_fixes_seams
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X))
    (houtside : ∀ x : X, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ i (x : (S ∩ K i : Set X)), (x : X) ∉ interior (K i) → (h i x : X) = x) :
    ∀ i (x : (T ∩ K i : Set X)), (x : X) ∉ interior (K i) → ((h i).symm x : X) = x := by
  intro i x hx
  have hnot := outside_interiors_of_region_seam hd x.property.2 hx
  let z : (S ∩ K i : Set X) := ⟨x, (houtside x hnot).mpr x.property.1, x.property.2⟩
  have hz : h i z = x := Subtype.ext (hfix i z hx)
  simpa only [Homeomorph.symm_apply_apply] using
    congrArg (fun y : (T ∩ K i : Set X) => ((h i).symm y : X)) hz.symm

theorem finiteRegionMap_leftInverse
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X))
    (houtside : ∀ x : X, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T)) :
    Function.LeftInverse (finiteRegionMap (fun i => (h i).symm)
      (fun x hx => (houtside x hx).symm)) (finiteRegionMap h houtside) := by
  intro x
  apply Subtype.ext
  by_cases hm : ∃ i, (x : X) ∈ K i
  · obtain ⟨i, hi⟩ := hm
    let z : (S ∩ K i : Set X) := ⟨x, x.property, hi⟩
    have heq : (finiteRegionMap h houtside x : X) = (h i z : X) :=
      finiteRegionMap_on_region hd h houtside i x hi
    have hy : (finiteRegionMap h houtside x : X) ∈ K i := by
      rw [heq]
      exact (h i z).property.2
    rw [finiteRegionMap_on_region hd (fun i => (h i).symm) _ i _ hy]
    have hz : (⟨(finiteRegionMap h houtside x : X),
        (finiteRegionMap h houtside x).property, hy⟩ : (T ∩ K i : Set X)) = h i z := Subtype.ext heq
    rw [hz, (h i).symm_apply_apply]
  · have hx : ∀ i, (x : X) ∉ K i := by simpa only [not_exists] using hm
    have hy : ∀ i, (finiteRegionMap h houtside x : X) ∉ K i := by
      rw [finiteRegionMap_outside_regions h houtside x hx]
      exact hx
    rw [finiteRegionMap_outside_regions _ _ _ hy, finiteRegionMap_outside_regions h houtside x hx]

variable [Fintype ι]

theorem continuous_finiteRegionMap (hK : ∀ i, IsClosed (K i))
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X))
    (houtside : ∀ x : X, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ i (x : (S ∩ K i : Set X)), (x : X) ∉ interior (K i) → (h i x : X) = x) :
    Continuous (finiteRegionMap h houtside) := by
  let A : ι → Set S := fun i => {x | (x : X) ∈ K i}
  let B : Set S := {x | ∀ i, (x : X) ∉ interior (K i)}
  have hA : ∀ i, IsClosed (A i) := fun i => (hK i).preimage continuous_subtype_val
  have hB : IsClosed B := by
    have hb := (isOpen_iUnion (fun i => isOpen_interior (s := K i))).isClosed_compl.preimage
      (continuous_subtype_val : Continuous (Subtype.val : S → X))
    convert hb using 1
    ext x
    simp [B]
  have hi : ∀ i, ContinuousOn (finiteRegionMap h houtside) (A i) := by
    intro i
    apply continuousOn_iff_continuous_domRestrict.mpr
    let lift : A i → (S ∩ K i : Set X) := fun x => ⟨(x.val : X), x.val.property, x.property⟩
    have hlift : Continuous lift :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hc : Continuous (fun x : A i =>
        (⟨(h i (lift x) : X), (h i (lift x)).property.1⟩ : T)) :=
      (((h i).continuous_toFun.comp hlift).subtype_val).subtype_mk _
    exact hc.congr (fun x => Subtype.ext
      (finiteRegionMap_on_region hd h houtside i x.val x.property).symm)
  have ho : ContinuousOn (finiteRegionMap h houtside) B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun x : B =>
        (⟨(x.val : X), (houtside x.val x.property).mp x.val.property⟩ : T)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact hc.congr (fun x => Subtype.ext
      (finiteRegionMap_outside_interiors hd h houtside hfix x.val x.property).symm)
  have hcover : (⋃ i, A i) ∪ B = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hm : ∃ i, (x : X) ∈ K i
    · exact Or.inl (mem_iUnion.mpr hm)
    · exact Or.inr (fun i hi => hm ⟨i, interior_subset hi⟩)
  have hU := (locallyFinite_of_finite A).continuousOn_iUnion hA hi
  simpa only [hcover, continuousOn_univ] using
    hU.union_of_isClosed ho (isClosed_iUnion_of_finite hA) hB

def finiteClosedRegionPairHomeomorph (hK : ∀ i, IsClosed (K i))
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X))
    (houtside : ∀ x : X, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ i (x : (S ∩ K i : Set X)), (x : X) ∉ interior (K i) → (h i x : X) = x) : S ≃ₜ T where
  toFun := finiteRegionMap h houtside
  invFun := finiteRegionMap (fun i => (h i).symm) (fun x hx => (houtside x hx).symm)
  left_inv := finiteRegionMap_leftInverse hd h houtside
  right_inv := finiteRegionMap_leftInverse hd (fun i => (h i).symm) (fun x hx => (houtside x hx).symm)
  continuous_toFun := continuous_finiteRegionMap hK hd h houtside hfix
  continuous_invFun := continuous_finiteRegionMap hK hd (fun i => (h i).symm)
    (fun x hx => (houtside x hx).symm) (symm_fixes_seams hd h houtside hfix)

theorem finiteClosedRegionPairHomeomorph_on_region (hK : ∀ i, IsClosed (K i))
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X))
    (houtside : ∀ x : X, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ i (x : (S ∩ K i : Set X)), (x : X) ∉ interior (K i) → (h i x : X) = x)
    (i : ι) (x : S) (hx : (x : X) ∈ K i) :
    (finiteClosedRegionPairHomeomorph hK hd h houtside hfix x : X) =
      (h i ⟨x, x.property, hx⟩ : X) :=
  finiteRegionMap_on_region hd h houtside i x hx

theorem finiteClosedRegionPairHomeomorph_outside_interiors (hK : ∀ i, IsClosed (K i))
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (h : ∀ i, (S ∩ K i : Set X) ≃ₜ (T ∩ K i : Set X))
    (houtside : ∀ x : X, (∀ i, x ∉ interior (K i)) → (x ∈ S ↔ x ∈ T))
    (hfix : ∀ i (x : (S ∩ K i : Set X)), (x : X) ∉ interior (K i) → (h i x : X) = x)
    (x : S) (hx : (x : X) ∉ ⋃ i, interior (K i)) :
    (finiteClosedRegionPairHomeomorph hK hd h houtside hfix x : X) = x :=
  finiteRegionMap_outside_interiors hd h houtside hfix x
    (fun i hi => hx (mem_iUnion.mpr ⟨i, hi⟩))

end Poincare4D.FiniteClosedRegionPairPasting

#print axioms Poincare4D.FiniteClosedRegionPairPasting.finiteClosedRegionPairHomeomorph
