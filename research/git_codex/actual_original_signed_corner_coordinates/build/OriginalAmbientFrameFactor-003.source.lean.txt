import OriginalAmbientFrameOrientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualNativeStartData ManifoldRelativeImmersion CleanArcRealization
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
open ActualNativeEndpointOrientation ActualNativeOrientationNextSpec ActualIntersectionSign
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Fixed coordinate conversion only; its sign is never prescribed. -/
def nativeFourCoordinates : NativeFour ≃L[ℝ] FourSpace :=
  euclideanCoordinates4.trans fourBasis.equivFunL.symm

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- The literal determinant of the original right tube frame, transported
through the actual Phi and compared against fixed linear coordinates. -/
def chartRightFrameFactor (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hΦ : wholeTube Q S (b,γR t) ∈ Φ.target) : ℝ :=
  LinearMap.det ((chartRightFrame E Φ t ht hΦ).trans nativeFourCoordinates.symm).toLinearMap

omit [T2Space X] in
theorem chartRightFrameFactor_ne_zero
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hΦ : wholeTube Q S (b,γR t) ∈ Φ.target) :
    chartRightFrameFactor E Φ t ht hΦ ≠ 0 := by
  simpa only [chartRightFrameFactor, LinearEquiv.coe_det] using
    (LinearEquiv.det ((chartRightFrame E Φ t ht hΦ).trans
      nativeFourCoordinates.symm).toLinearEquiv).ne_zero

theorem chartRightFrameFactor_continuous
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (hΦ : ∀ t ∈ Icc (0:ℝ) 1, wholeTube Q S (b,γR t) ∈ Φ.target) :
    Continuous (fun t : Icc (0:ℝ) 1 => chartRightFrameFactor E Φ t t.property (hΦ t t.property)) := by
  have hcomp : Continuous (fun t : Icc (0:ℝ) 1 =>
      nativeFourCoordinates.symm.toContinuousLinearMap.comp
        (chartRightFrame E Φ t t.property (hΦ t t.property)).toContinuousLinearMap) :=
    (continuous_const (y := nativeFourCoordinates.symm.toContinuousLinearMap)).clm_comp
      (chartRightFrame_continuous E Φ hΦ)
  exact ContinuousLinearMap.continuous_det.comp hcomp

/-- The actual ambient/right-tube comparison has the same sign at both
endpoints. This uses neither a global orientation on X nor an assumed
continuous family of untransported native matrices. -/
theorem chartRightFrameFactor_endpoint_product_pos
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (hΦ : ∀ t ∈ Icc (0:ℝ) 1, wholeTube Q S (b,γR t) ∈ Φ.target) :
    0 < chartRightFrameFactor E Φ 0 (by simp) (hΦ 0 (by simp)) *
      chartRightFrameFactor E Φ 1 (by simp) (hΦ 1 (by simp)) := by
  exact continuous_nonzero_product_pos
    (fun t : Icc (0:ℝ) 1 => chartRightFrameFactor E Φ t t.property (hΦ t t.property))
    (chartRightFrameFactor_continuous E Φ hΦ)
    (fun t => chartRightFrameFactor_ne_zero E Φ t t.property (hΦ t t.property))
    ⟨0,by simp⟩ ⟨1,by simp⟩

#print axioms chartRightFrameFactor_endpoint_product_pos
end Poincare4D.ActualOriginalSignedCornerCoordinates
