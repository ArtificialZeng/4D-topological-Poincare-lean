import NativeChartGlobalSignBridgeTarget
import NativeChartMixedNonsingularCoordinates
import NativeFrameOrientationAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeChartGlobalSignBridge
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion (JFour IPlane ICoord)
open ActualNativeChartMixedCoefficient ActualNativeOrientationNextSpec
open ActualIntersectionSign ActualNativeChartMixedNonsingular
open ActualSphereCoorientationIndex TransverseSphereIntersections

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual derivative expressed in the two fixed real coordinate conventions. -/
def chartCoordinates (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (x : X) : R4 →L[ℝ] R4 :=
  complexPairContinuousEquiv.toContinuousLinearMap.comp
    ((mfderiv JFour ICoord c x).comp euclideanCoordinates4.symm.toContinuousLinearMap)

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem chartCoordinates_matrix
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : X) :
    derivativeMatrix (chartCoordinates c x)=actualChartMatrix c x := by
  ext i j
  rw [derivativeMatrix,LinearMap.toMatrix'_apply]
  rfl

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Invertibility is supplied by the real partial chart at its actual source. -/
theorem chartCoordinates_isInvertible
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (x : X) (hx : x∈c.source) : (chartCoordinates c x).IsInvertible := by
  obtain ⟨C,hC⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    c (by simp) hx
  refine ⟨euclideanCoordinates4.symm.trans (C.trans complexPairContinuousEquiv),?_⟩
  apply ContinuousLinearMap.ext
  intro z
  change complexPairCoordinates (C (euclideanCoordinates4.symm z))=
    complexPairCoordinates (mfderiv JFour ICoord c x (euclideanCoordinates4.symm z))
  exact congrArg complexPairCoordinates (DFunLike.congr_fun hC (euclideanCoordinates4.symm z))

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem actualChartMatrix_det_ne_zero
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (x : X) (hx : x∈c.source) : (actualChartMatrix c x).det≠0 := by
  have h := derivativeMatrix_det_ne_zero (chartCoordinates c x) (chartCoordinates_isInvertible c x hx)
  rwa [chartCoordinates_matrix] at h

omit [T2Space X] in
theorem nativeOrientationCorrection_unit
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) (x : X) :
    nativeOrientationCorrection oX x=1 ∨ nativeOrientationCorrection oX x= -1 := by
  unfold nativeOrientationCorrection
  split_ifs <;> simp

omit [T2Space X] in
theorem actualChartOrientationGauge_unit
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (x : X) (hx : x∈c.source) :
    actualChartOrientationGauge oX c x=1 ∨ actualChartOrientationGauge oX c x= -1 := by
  have hd := actualChartMatrix_det_ne_zero c x hx
  rcases nativeOrientationCorrection_unit oX x with h|h <;>
    rcases hd.lt_or_gt with hn|hp
  · simp [actualChartOrientationGauge,h,sign_neg hn]
  · simp [actualChartOrientationGauge,h,sign_pos hp]
  · simp [actualChartOrientationGauge,h,sign_neg hn]
  · simp [actualChartOrientationGauge,h,sign_pos hp]

end Poincare4D.ActualNativeChartGlobalSignBridge
#print axioms Poincare4D.ActualNativeChartGlobalSignBridge.actualChartMatrix_det_ne_zero
#print axioms Poincare4D.ActualNativeChartGlobalSignBridge.actualChartOrientationGauge_unit
