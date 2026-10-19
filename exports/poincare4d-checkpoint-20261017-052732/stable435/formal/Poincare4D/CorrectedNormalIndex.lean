import Poincare4D.ComplexNormalCoordinates
import Poincare4D.ActualNormalFieldDerivative
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Basic.Sign.Defs

/-! The actual bounded cutoff normal field has exactly two nondegenerate
zeros in the source disk. Its index is computed from the actual derivatives,
not assigned by definition. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CorrectedNormalIndex
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingPushOff CorrectedPushOffGerms

theorem continuous_actualNormal (negative : Bool) (w : Plane) :
    Continuous (actualNormal negative w) :=
  continuous_const.mul ((KinkyPlumbing.planeTwist (!negative)).continuous.comp
    NormalSectionConstruction.continuous_field)

theorem actualNormal_eq_zero_iff (negative : Bool) (w : Plane) (hw : w≠0) (z : Plane) :
    actualNormal negative w z=0 ↔
      z=NormalSectionZeros.zeroPoint false ∨ z=NormalSectionZeros.zeroPoint true := by
  rw [actualNormal,mul_eq_zero,or_iff_right hw]
  have ht : KinkyPlumbing.planeTwist (!negative) (NormalSectionConstruction.field z)=0 ↔
      NormalSectionConstruction.field z=0 := by
    cases negative <;> simp [KinkyPlumbing.planeTwist]
  rw [ht]
  exact NormalSectionZeros.field_eq_zero_iff z

theorem actualZeroSet_eq_pair (negative : Bool) (w : Plane) (hw : w≠0) :
    {z : Plane | z∈closedBall (0:Plane) 3 ∧ actualNormal negative w z=0}=
      {NormalSectionZeros.zeroPoint false,NormalSectionZeros.zeroPoint true} := by
  ext z
  simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · exact fun h => (actualNormal_eq_zero_iff negative w hw z).mp h.2
  · intro h
    refine ⟨?_,(actualNormal_eq_zero_iff negative w hw z).mpr h⟩
    rcases h with rfl | rfl
    all_goals exact ball_subset_closedBall (NormalSectionZeros.zeroPoint_mem_sourceInterior _)

theorem finite_actualZeroSet (negative : Bool) (w : Plane) (hw : w≠0) :
    {z : Plane | z∈closedBall (0:Plane) 3 ∧ actualNormal negative w z=0}.Finite := by
  rw [actualZeroSet_eq_pair negative w hw]
  exact Set.toFinite _

theorem boundary_nonzero (negative : Bool) (w : Plane) (hw : w≠0)
    (z : Plane) (hz : z∈sphere (0:Plane) 3) : actualNormal negative w z≠0 := by
  intro he
  have hn:=mem_sphere_zero_iff_norm.mp hz
  rcases (actualNormal_eq_zero_iff negative w hw z).mp he with rfl | rfl
  all_goals rw [NormalSectionZeros.norm_zeroPoint] at hn; norm_num at hn

theorem actualNormal_differentiableAt_zero (negative b : Bool) (w : Plane) :
    DifferentiableAt ℝ (actualNormal negative w) (NormalSectionZeros.zeroPoint b) :=
  (hasFDerivAt_actualNormal_zero negative b w).differentiableAt

theorem det_actualNormal_zero (negative b : Bool) (w : Plane) :
    (fderiv ℝ (actualNormal negative w) (NormalSectionZeros.zeroPoint b)).toLinearMap.det=
      if negative then ‖w‖^2/9 else -(‖w‖^2/9) := by
  rw [fderiv_actualNormal_zero]
  have hp : NormalSectionZeros.zeroPoint b=NormalSectionLocalIndices.zeroPoint b := by
    cases b <;> rfl
  rw [hp]
  exact NormalSectionLocalIndices.det_normalDerivative_zero negative b w

theorem det_actualNormal_zero_ne (negative b : Bool) (w : Plane) (hw : w≠0) :
    (fderiv ℝ (actualNormal negative w) (NormalSectionZeros.zeroPoint b)).toLinearMap.det≠0 := by
  rw [det_actualNormal_zero]
  have hp : 0<‖w‖^2/9 := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hw)) (by norm_num)
  cases negative <;> simp [ne_of_gt hp]

theorem actualNormal_differentiableAt_zeros (negative : Bool) (w : Plane) (hw : w≠0)
    (z : Plane) (hz : z∈closedBall (0:Plane) 3 ∧ actualNormal negative w z=0) :
    DifferentiableAt ℝ (actualNormal negative w) z := by
  rcases (actualNormal_eq_zero_iff negative w hw z).mp hz.2 with rfl | rfl
  all_goals exact actualNormal_differentiableAt_zero negative _ w

theorem det_actualNormal_zeros_ne (negative : Bool) (w : Plane) (hw : w≠0)
    (z : Plane) (hz : z∈closedBall (0:Plane) 3 ∧ actualNormal negative w z=0) :
    (fderiv ℝ (actualNormal negative w) z).toLinearMap.det≠0 := by
  rcases (actualNormal_eq_zero_iff negative w hw z).mp hz.2 with rfl | rfl
  all_goals exact det_actualNormal_zero_ne negative _ w hw

theorem sign_det_actualNormal_zero (negative b : Bool) (w : Plane) (hw : w≠0) :
    (SignType.sign (fderiv ℝ (actualNormal negative w) (NormalSectionZeros.zeroPoint b)).toLinearMap.det:ℤ)=
      if negative then (1:ℤ) else -1 := by
  rw [det_actualNormal_zero]
  have hp : 0<‖w‖^2/9 := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hw)) (by norm_num)
  cases negative
  · simp [sign_neg (neg_lt_zero.mpr hp)]
  · simp [sign_pos hp]

/-- The sum is over the actual zero-set subtype, and each summand is the
sign of the actual derivative determinant. -/
theorem actual_normal_sign_sum (negative : Bool) (w : Plane) (hw : w≠0) :
    (∑ᶠ z : ↥{z : Plane | z∈closedBall (0:Plane) 3 ∧ actualNormal negative w z=0},
      (SignType.sign (fderiv ℝ (actualNormal negative w) (z:Plane)).toLinearMap.det:ℤ))=
        if negative then (2:ℤ) else -2 := by
  rw [finsum_set_coe_eq_finsum_mem
    (f:=fun z : Plane => (SignType.sign (fderiv ℝ (actualNormal negative w) z).toLinearMap.det:ℤ))
    {z : Plane | z∈closedBall (0:Plane) 3 ∧ actualNormal negative w z=0},
    actualZeroSet_eq_pair negative w hw]
  have hn : NormalSectionZeros.zeroPoint false≠NormalSectionZeros.zeroPoint true :=
    NormalSectionZeros.zeroPoint_injective.ne Bool.false_ne_true
  rw [finsum_mem_pair hn,sign_det_actualNormal_zero negative false w hw,
    sign_det_actualNormal_zero negative true w hw]
  cases negative <;> norm_num

theorem zeroSet_eq_pair (negative : Bool) (w : Plane) (hw : w≠0) :
    ComplexNormalIndex.zeroSet 3 (actualNormal negative w)=
      {NormalSectionZeros.zeroPoint false,NormalSectionZeros.zeroPoint true} :=
  actualZeroSet_eq_pair negative w hw

theorem finite_zeroSet (negative : Bool) (w : Plane) (hw : w≠0) :
    (ComplexNormalIndex.zeroSet 3 (actualNormal negative w)).Finite :=
  finite_actualZeroSet negative w hw

/-- Computation of the genuine finite zero-sign sum defined by the general
normal-index API. No value is stipulated in the definition of that index. -/
theorem normalIndex_actualNormal (negative : Bool) (w : Plane) (hw : w≠0) :
    ComplexNormalIndex.normalIndex 3 (actualNormal negative w)=
      if negative then (2:ℤ) else -2 :=
  actual_normal_sign_sum negative w hw

theorem normalIndex_normalDisk (negative : Bool) (w : NormalDisk) (hw : (w:Plane)≠0) :
    ComplexNormalIndex.normalIndex 3 (actualNormal negative (w:Plane))=
      if negative then (2:ℤ) else -2 :=
  normalIndex_actualNormal negative (w:Plane) hw

end Poincare4D.CorrectedNormalIndex
