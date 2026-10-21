import NativeNegativeDualTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualCoordinates
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeNegativeDualTargets

@[simp] theorem reverse_reverse (y : Fin 5→ℝ) : reverseCoords (reverseCoords y)=y := by
  ext i
  simp only [reverseCoords,Fin.rev_rev]

/-- Actual linear homeomorphism of the ORIGINAL five-dimensional coordinates. -/
def coordinateEquiv : (Fin 5→ℝ) ≃L[ℝ] (Fin 5→ℝ) :=
  (show (Fin 5→ℝ) ≃ₗ[ℝ] (Fin 5→ℝ) from {
    toFun := reverseCoords
    invFun := reverseCoords
    left_inv := reverse_reverse
    right_inv := reverse_reverse
    map_add' := fun _ _=>rfl
    map_smul' := fun _ _=>rfl }).toContinuousLinearEquiv

@[simp] theorem coordinateEquiv_apply (y : Fin 5→ℝ) : coordinateEquiv y=reverseCoords y := rfl
@[simp] theorem coordinateEquiv_symm_apply (y : Fin 5→ℝ) : coordinateEquiv.symm y=reverseCoords y := rfl

theorem pi_norm_reverse (y : Fin 5→ℝ) : ‖reverseCoords y‖=‖y‖ :=
  Fin.rev_surjective.pi_norm_comp y

theorem morseNorm_sq_sum (y : Fin 5→ℝ) : morseNorm 5 y^2=∑ i : Fin 5,y i^2 := by
  simpa only [morseNorm] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 5))

@[simp] theorem morseNorm_reverse (y : Fin 5→ℝ) : morseNorm 5 (reverseCoords y)=morseNorm 5 y := by
  have hs : morseNorm 5 (reverseCoords y)^2=morseNorm 5 y^2 := by
    rw [morseNorm_sq_sum,morseNorm_sq_sum]
    norm_num [Fin.sum_univ_succ,reverseCoords,Fin.rev] <;> ring
  nlinarith [ModelField.morseNorm_nonneg (reverseCoords y),ModelField.morseNorm_nonneg y]

theorem normalForm_reverse {k : ℕ} (hk : k≤5) (c : ℝ) (y : Fin 5→ℝ) :
    morseNormalForm hk c (reverseCoords y)= -morseNormalForm (Nat.sub_le 5 k) (-c) y := by
  interval_cases k <;>
    norm_num [morseNormalForm,negIdx,posIdx,reverseCoords,Fin.sum_univ_succ,Fin.rev] <;> ring

theorem theta_reverse (radius : ℝ) (y : Fin 5→ℝ) :
    ModelField.theta radius (reverseCoords y)=ModelField.theta radius y := by
  simp only [ModelField.theta,ModelField.thetaDen,ModelField.bump,morseNorm_reverse]

theorem modelDesc_reverse {k : ℕ} (hk : k≤5) (y : Fin 5→ℝ) :
    reverseCoords (-ModelField.modelDesc k (reverseCoords y))=ModelField.modelDesc (5-k) y := by
  ext i
  have hi := i.isLt
  have hidx : (i.rev).val=5-1-i.val := by simp only [Fin.val_rev];omega
  have hiff : (i.rev).val<k ↔ ¬i.val<5-k := by omega
  simp only [reverseCoords,Pi.neg_apply,ModelField.modelDesc,Fin.rev_rev,hiff]
  by_cases h : i.val<5-k <;> simp only [h,not_true_eq_false,not_false_eq_true,ite_true,ite_false,neg_neg]

theorem modelField_reverse {k : ℕ} (hk : k≤5) (radius : ℝ) (y : Fin 5→ℝ) :
    coordinateEquiv (-ModelField.modelField k radius (coordinateEquiv y))=ModelField.modelField (5-k) radius y := by
  rw [ModelField.modelField,map_neg,map_smul,coordinateEquiv_apply,theta_reverse,
    show coordinateEquiv (ModelField.modelDesc k (reverseCoords y))= -ModelField.modelDesc (5-k) y from by
      have h := modelDesc_reverse hk y
      change coordinateEquiv (-ModelField.modelDesc k (reverseCoords y))=_ at h
      rw [map_neg] at h
      exact neg_eq_iff_eq_neg.mp h]
  simp only [ModelField.modelField,smul_neg,neg_neg]

end Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualCoordinates
