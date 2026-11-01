import NativeOrientationTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeEndpointOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
open ActualOrientedPlumbingSigns ActualIntersectionSign ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualNativeOrientationNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

theorem nativeOrientationCorrection_sq (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (x : X) : nativeOrientationCorrection oX x * nativeOrientationCorrection oX x=1 := by
  unfold nativeOrientationCorrection
  split_ifs <;> norm_num

/-- Actual pointwise corrected endpoint algebra; no comparison between the two endpoints is assumed. -/
theorem corrected_endpoint_factor_sq (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) :
    correctedEndpointFactor oX E t * correctedEndpointFactor oX E t=1 := by
  have ha := nativeOrientationCorrection_sq oX (A.arcs.leftExtension t)
  have hk := endpointOrientationFactor_sq E t ht
  unfold correctedEndpointFactor
  calc
    _ = (nativeOrientationCorrection oX (A.arcs.leftExtension t)*
      nativeOrientationCorrection oX (A.arcs.leftExtension t))*
      (endpointOrientationFactor E t*endpointOrientationFactor E t) := by ring
    _ = 1 := by rw [ha,hk,mul_one]

theorem corrected_endpoint_factor_sign (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) :
    correctedEndpointFactor oX E t=1 ∨ correctedEndpointFactor oX E t= -1 := by
  have h := corrected_endpoint_factor_sq oX E t ht
  have hp : (correctedEndpointFactor oX E t-1)*(correctedEndpointFactor oX E t+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with h0|h0
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Genuine conversion at each original meeting, retaining its OWN computed factor. -/
theorem corrected_endpoint_coefficient_conversion
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) :
    correctedEndpointFactor oX E t * orientedEndpointCoefficient oX E t=
      integerSign (endpointDelta E t) := by
  have ha := nativeOrientationCorrection_sq oX (A.arcs.leftExtension t)
  have hk := actual_endpoint_coefficient_conversion E t ht
  unfold correctedEndpointFactor orientedEndpointCoefficient
  calc
    _ = (nativeOrientationCorrection oX (A.arcs.leftExtension t)*
      nativeOrientationCorrection oX (A.arcs.leftExtension t))*
      (originalLocalCoefficient E t*endpointOrientationFactor E t) := by ring
    _ = _ := by rw [ha,hk,one_mul]

end Poincare4D.ActualNativeEndpointOrientation
#print axioms Poincare4D.ActualNativeEndpointOrientation.corrected_endpoint_coefficient_conversion
