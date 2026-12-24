import Submission.P4D.Port436
import Submission.P4D.HornFaceCoordinates

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Ordinary double cofaces parameterize the actual intersection of two horn
faces. The inverse deletes both zero barycentric coordinates. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped BigOperators ContinuousMap
open Convexity.StdSimplex LashofSimplexHornPair

namespace LashofHornFaceCoordinates

/-- A standard double face is the actual intersection of its two horn faces.
This includes the empty double face when `m = 0`. -/
def doubleFaceHomeomorph (m : ℕ) (i a : Fin (m+2)) (b : Fin (m+1))
    (ha : a ≠ i) (_hk : a.succAbove b ≠ i) :
    DoubleFace m ≃ₜ ↥(faceCarrier m i a ∩ faceCarrier m i (a.succAbove b)) where
  toFun u := ⟨faceInHorn a ha (coface b u), by
    constructor
    · exact coface_zero a (coface b u)
    · exact (coface_other a (coface b u) b).trans (coface_zero b u)⟩
  invFun z := ⟨fun l => z.val.val.val (a.succAbove (b.succAbove l)), by
    constructor
    · intro l
      exact z.val.val.property.1 _
    · have ha0 : z.val.val.val a = 0 := z.property.1
      have hk0 : z.val.val.val (a.succAbove b) = 0 := z.property.2
      have hs := z.val.val.property.2
      rw [Fin.sum_univ_succAbove (fun k => z.val.val.val k) a, ha0, zero_add] at hs
      rw [Fin.sum_univ_succAbove (fun k => z.val.val.val (a.succAbove k)) b,
        hk0, zero_add] at hs
      exact hs⟩
  left_inv u := by
    apply Subtype.ext
    funext l
    exact (coface_other a (coface b u) (b.succAbove l)).trans (coface_other b u l)
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change (coface a (coface b _)).val k = z.val.val.val k
    by_cases hka : k = a
    · subst k
      exact (coface_zero _ _).trans z.property.1.symm
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hka
      rw [coface_other]
      by_cases hjb : j = b
      · subst j
        exact (coface_zero _ _).trans z.property.2.symm
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hjb
        exact coface_other _ _ l
  continuous_toFun :=
    ((faceInHorn a ha).continuous.comp (continuous_coordinateMap b.succAbove)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro l
    have h1 : Continuous (fun z : ↥(faceCarrier m i a ∩ faceCarrier m i (a.succAbove b)) =>
        z.val) := continuous_subtype_val
    have h2 : Continuous (fun z : ↥(faceCarrier m i a ∩ faceCarrier m i (a.succAbove b)) =>
        z.val.val) := continuous_subtype_val.comp h1
    have h3 : Continuous (fun z : ↥(faceCarrier m i a ∩ faceCarrier m i (a.succAbove b)) =>
        z.val.val.val) := continuous_subtype_val.comp h2
    exact (continuous_apply (a.succAbove (b.succAbove l))).comp h3

@[simp] theorem doubleFaceHomeomorph_val (m : ℕ) (i a : Fin (m+2))
    (b : Fin (m+1)) (ha : a ≠ i) (hk : a.succAbove b ≠ i) (u : DoubleFace m) :
    (doubleFaceHomeomorph m i a b ha hk u).val = faceInHorn a ha (coface b u) := rfl

theorem doubleFaceHomeomorph_val_right (m : ℕ) (i a : Fin (m+2))
    (b : Fin (m+1)) (ha : a ≠ i) (hk : a.succAbove b ≠ i) (u : DoubleFace m) :
    (doubleFaceHomeomorph m i a b ha hk u).val =
      faceInHorn (a.succAbove b) hk (coface (b.predAbove a) u) := by
  apply Subtype.ext
  exact coface_double a b u

@[simp] theorem doubleFaceHomeomorph_left_parameter (m : ℕ) (i a : Fin (m+2))
    (b : Fin (m+1)) (ha : a ≠ i) (hk : a.succAbove b ≠ i) (u : DoubleFace m) :
    (faceHomeomorph m i a ha).symm
      ⟨(doubleFaceHomeomorph m i a b ha hk u).val,
        (doubleFaceHomeomorph m i a b ha hk u).property.1⟩ = coface b u := by
  apply (faceHomeomorph m i a ha).injective
  rw [Homeomorph.apply_symm_apply]
  rfl

@[simp] theorem doubleFaceHomeomorph_right_parameter (m : ℕ) (i a : Fin (m+2))
    (b : Fin (m+1)) (ha : a ≠ i) (hk : a.succAbove b ≠ i) (u : DoubleFace m) :
    (faceHomeomorph m i (a.succAbove b) hk).symm
      ⟨(doubleFaceHomeomorph m i a b ha hk u).val,
        (doubleFaceHomeomorph m i a b ha hk u).property.2⟩ =
      coface (b.predAbove a) u := by
  apply (faceHomeomorph m i (a.succAbove b) hk).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  exact doubleFaceHomeomorph_val_right m i a b ha hk u

/-- Deleting the first zero coordinate leaves the first ordinary coface. -/
theorem doubleFaceHomeomorph_symm_left_coface (m : ℕ) (i a : Fin (m+2))
    (b : Fin (m+1)) (ha : a ≠ i) (hk : a.succAbove b ≠ i)
    (z : ↥(faceCarrier m i a ∩ faceCarrier m i (a.succAbove b))) :
    coface b ((doubleFaceHomeomorph m i a b ha hk).symm z) =
      (faceHomeomorph m i a ha).symm ⟨z.val, z.property.1⟩ := by
  apply (faceHomeomorph m i a ha).injective
  apply Subtype.ext
  change (doubleFaceHomeomorph m i a b ha hk
      ((doubleFaceHomeomorph m i a b ha hk).symm z)).val =
    ((faceHomeomorph m i a ha)
      ((faceHomeomorph m i a ha).symm ⟨z.val, z.property.1⟩)).val
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- Deleting the other zero coordinate gives the other standard coface. -/
theorem doubleFaceHomeomorph_symm_right_coface (m : ℕ) (i a : Fin (m+2))
    (b : Fin (m+1)) (ha : a ≠ i) (hk : a.succAbove b ≠ i)
    (z : ↥(faceCarrier m i a ∩ faceCarrier m i (a.succAbove b))) :
    coface (b.predAbove a) ((doubleFaceHomeomorph m i a b ha hk).symm z) =
      (faceHomeomorph m i (a.succAbove b) hk).symm ⟨z.val, z.property.2⟩ := by
  apply (faceHomeomorph m i (a.succAbove b) hk).injective
  apply Subtype.ext
  change faceInHorn (a.succAbove b) hk
      (coface (b.predAbove a) ((doubleFaceHomeomorph m i a b ha hk).symm z)) =
    ((faceHomeomorph m i (a.succAbove b) hk)
      ((faceHomeomorph m i (a.succAbove b) hk).symm ⟨z.val, z.property.2⟩)).val
  rw [← doubleFaceHomeomorph_val_right m i a b ha hk, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]

end LashofHornFaceCoordinates
