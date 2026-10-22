import ZeroCornerDeterminantTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualZeroCornerLowerDeterminant
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative

theorem det_sub_right (x y z : E2) :
    normalDet x (y-z) = normalDet x y - normalDet x z := by
  simp only [normalDet, PiLp.sub_apply]
  ring

theorem det_smul_right (x y : E2) (c : ℝ) :
    normalDet x (c • y) = c * normalDet x y := by
  simp only [normalDet, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det_self (x : E2) : normalDet x x = 0 := by
  simp only [normalDet]
  ring

/-- A genuine quotient-class comparison determines its scalar through a
linear reading which kills the actual disk tangent direction. -/
theorem coefficient_determinant_identity
    (x u v : E2) (c k : ℝ) (h : k • x = u-c • v) :
    normalDet x u = c * normalDet x v := by
  have he := congrArg (normalDet x) h
  rw [det_smul_right,det_self,mul_zero,det_sub_right,det_smul_right] at he
  linarith
end Poincare4D.ActualZeroCornerLowerDeterminant
