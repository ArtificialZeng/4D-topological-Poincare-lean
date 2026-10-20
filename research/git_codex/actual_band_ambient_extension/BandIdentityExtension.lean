import ActualBandAmbientEnds

/-!
# Extension by the identity outside a closed support

This topological helper uses only a homeomorphism of an open subset.  A closed
set containing its support lies inside that subset, so the open subset and
the complement of the support give an open cover of the ambient space.
-/

noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Classical

namespace Poincare4D.ActualBandAmbientExtension

universe u

variable {X : Type u} [TopologicalSpace X] (O : Opens X)

/-- An open-subset map, extended by the identity on its complement. -/
def closedSupportExtension (q : O → O) (x : X) : X :=
  if hx : x ∈ O then (q ⟨x, hx⟩).val else x

@[simp] theorem closedSupportExtension_on (q : O → O) (x : O) :
    closedSupportExtension O q x.val = (q x).val := by
  classical
  simp [closedSupportExtension, x.property]

theorem closedSupportExtension_off (q : O → O) (K : Set X)
    (hfix : ∀ x : O, x.val ∉ K → q x = x) (x : X) (hx : x ∉ K) :
    closedSupportExtension O q x = x := by
  classical
  by_cases hO : x ∈ O
  · simpa only [closedSupportExtension, dite_eq_left hO] using
      congrArg Subtype.val (hfix ⟨x, hO⟩ hx)
  · simp only [closedSupportExtension, dite_eq_right hO]

/-- The inverse has the same support, using injectivity of the original map. -/
theorem homeomorph_symm_fixes_off (q : O ≃ₜ O) (K : Set X)
    (hfix : ∀ x : O, x.val ∉ K → q x = x) (x : O) (hx : x.val ∉ K) :
    q.symm x = x := by
  apply q.injective
  rw [q.apply_symm_apply, hfix x hx]

/-- Continuity follows from the open cover `O ∪ Kᶜ = univ`. -/
theorem continuous_closedSupportExtension (q : O ≃ₜ O) (K : Set X)
    (hK : IsClosed K) (hKO : K ⊆ O)
    (hfix : ∀ x : O, x.val ∉ K → q x = x) :
    Continuous (closedSupportExtension O q) := by
  have hO : ContinuousOn (closedSupportExtension O q) (O : Set X) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : O => closedSupportExtension O q x.val)
    simpa only [closedSupportExtension_on, Function.comp_def] using
      (continuous_subtype_val.comp q.continuous)
  have hC : ContinuousOn (closedSupportExtension O q) Kᶜ := by
    apply continuousOn_id.congr
    intro x hx
    exact closedSupportExtension_off O q K hfix x hx
  have hcover : (O : Set X) ∪ Kᶜ = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x ∈ K
    · exact Or.inl (hKO hx)
    · exact Or.inr hx
  have h := hO.union_of_isOpen hC O.isOpen hK.isOpen_compl
  rw [hcover] at h
  exact continuousOn_univ.mp h

/-- A homeomorphism supported on a closed set inside an open subset extends
to a homeomorphism of the same ambient topological space. -/
def extendClosedSupportHomeomorph (q : O ≃ₜ O) (K : Set X)
    (hK : IsClosed K) (hKO : K ⊆ O)
    (hfix : ∀ x : O, x.val ∉ K → q x = x) : X ≃ₜ X where
  toFun := closedSupportExtension O q
  invFun := closedSupportExtension O q.symm
  left_inv x := by
    classical
    by_cases hx : x ∈ O
    · simp only [closedSupportExtension, dite_eq_left hx]
      have hy : (q ⟨x, hx⟩).val ∈ O := (q ⟨x, hx⟩).property
      rw [dite_eq_left hy]
      exact congrArg Subtype.val (q.symm_apply_apply ⟨x, hx⟩)
    · simp only [closedSupportExtension, dite_eq_right hx]
  right_inv x := by
    classical
    by_cases hx : x ∈ O
    · simp only [closedSupportExtension, dite_eq_left hx]
      have hy : (q.symm ⟨x, hx⟩).val ∈ O := (q.symm ⟨x, hx⟩).property
      rw [dite_eq_left hy]
      exact congrArg Subtype.val (q.apply_symm_apply ⟨x, hx⟩)
    · simp only [closedSupportExtension, dite_eq_right hx]
  continuous_toFun := continuous_closedSupportExtension O q K hK hKO hfix
  continuous_invFun := continuous_closedSupportExtension O q.symm K hK hKO
    (homeomorph_symm_fixes_off O q K hfix)

@[simp] theorem extendClosedSupportHomeomorph_on (q : O ≃ₜ O) (K : Set X)
    (hK : IsClosed K) (hKO : K ⊆ O)
    (hfix : ∀ x : O, x.val ∉ K → q x = x) (x : O) :
    extendClosedSupportHomeomorph O q K hK hKO hfix x.val = (q x).val :=
  closedSupportExtension_on O q x

theorem extendClosedSupportHomeomorph_off (q : O ≃ₜ O) (K : Set X)
    (hK : IsClosed K) (hKO : K ⊆ O)
    (hfix : ∀ x : O, x.val ∉ K → q x = x) (x : X) (hx : x ∉ K) :
    extendClosedSupportHomeomorph O q K hK hKO hfix x = x :=
  closedSupportExtension_off O q K hfix x hx

@[simp] theorem extendClosedSupportHomeomorph_symm_on (q : O ≃ₜ O) (K : Set X)
    (hK : IsClosed K) (hKO : K ⊆ O)
    (hfix : ∀ x : O, x.val ∉ K → q x = x) (x : O) :
    (extendClosedSupportHomeomorph O q K hK hKO hfix).symm x.val = (q.symm x).val :=
  closedSupportExtension_on O q.symm x

theorem extendClosedSupportHomeomorph_symm_off (q : O ≃ₜ O) (K : Set X)
    (hK : IsClosed K) (hKO : K ⊆ O)
    (hfix : ∀ x : O, x.val ∉ K → q x = x) (x : X) (hx : x ∉ K) :
    (extendClosedSupportHomeomorph O q K hK hKO hfix).symm x = x :=
  closedSupportExtension_off O q.symm K (homeomorph_symm_fixes_off O q K hfix) x hx

end Poincare4D.ActualBandAmbientExtension
