import OriginalAmbientFrameFactor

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

/-- Literal finite coordinate expression of a native ambient linear map. -/
def ambientEndomorphismCoordinates (D : NativeFour →L[ℝ] NativeFour) : R4 →L[ℝ] R4 :=
  euclideanCoordinates4.toContinuousLinearMap.comp
    (D.comp euclideanCoordinates4.symm.toContinuousLinearMap)

theorem jointCoordinates_ambient_comp (D : NativeFour →L[ℝ] NativeFour)
    (L R : ActualSmoothMorseNormalProducts.E2 →L[ℝ] NativeFour) :
    jointCoordinates (D.comp L) (D.comp R) =
      (ambientEndomorphismCoordinates D).comp (jointCoordinates L R) := by
  ext v
  simp [jointCoordinates,coordinateDerivative,ambientEndomorphismCoordinates]

theorem ambientEndomorphismCoordinates_det (D : NativeFour →L[ℝ] NativeFour) :
    (derivativeMatrix (ambientEndomorphismCoordinates D)).det = LinearMap.det D.toLinearMap := by
  rw [derivativeMatrix,LinearMap.det_toMatrix']
  exact LinearMap.det_conj D.toLinearMap euclideanCoordinates4.toLinearEquiv

/-- Determinant transport uses the actual derivative, allowing either ambient
orientation. No positive ambient determinant is assumed. -/
theorem jointDet_ambient_comp (D : NativeFour →L[ℝ] NativeFour)
    (L R : ActualSmoothMorseNormalProducts.E2 →L[ℝ] NativeFour) :
    (jointMatrix (sheetMatrix (D.comp L)) (sheetMatrix (D.comp R))).det =
      LinearMap.det D.toLinearMap * (jointMatrix (sheetMatrix L) (sheetMatrix R)).det := by
  rw [←jointCoordinates_matrix, jointCoordinates_ambient_comp]
  have hm : derivativeMatrix ((ambientEndomorphismCoordinates D).comp (jointCoordinates L R)) =
      derivativeMatrix (ambientEndomorphismCoordinates D) * derivativeMatrix (jointCoordinates L R) :=
    LinearMap.toMatrix'_comp _ _
  rw [hm,Matrix.det_mul,ambientEndomorphismCoordinates_det,jointCoordinates_matrix]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Cancellation of the nonzero paired normal determinant exposes the genuine
right frame factor in the original two-sheet intersection determinant. -/
theorem original_joint_eq_frame_mul_delta
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ)
    (hend : t=0 ∨ t=1) (ht : t∈Icc (0:ℝ) 1) :
    originalJointDet E t = rightFrameDet E t ht * endpointDelta E t := by
  obtain ⟨_,hP,_,_,_,hprod,_⟩ := originalEndpointIntersectionTarget_holds A γL γR E t hend
  apply mul_left_cancel₀ hP
  rw [hprod,←mul_assoc,endpoint_frame_determinant E t hend ht]

/-- The same actual ambient derivative, expressed in a fixed native model
solely to apply the already proved native intersection determinant algebra. -/
def nativeAmbientDerivative
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (x : X) (hx : x ∈ Φ.target) : NativeFour ≃L[ℝ] NativeFour :=
  ((Φ.symm.isLocalDiffeomorphAt JFour (IPlane.prod IPlane) ∞ hx).mfderivToContinuousLinearEquiv (by simp)).trans nativeFourCoordinates.symm

/-- Factorization of the real same-chart frame determinant, with its actual
ambient derivative and original right frame both retained. -/
theorem chartRightFrameFactor_eq_native
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1)
    (hx : wholeTube Q S (b,γR t) ∈ Φ.target) :
    chartRightFrameFactor E Φ t ht hx =
      LinearMap.det (nativeAmbientDerivative Φ (wholeTube Q S (b,γR t)) hx).toLinearMap *
        rightFrameDet E t ht := by
  change LinearMap.det ((nativeAmbientDerivative Φ (wholeTube Q S (b,γR t)) hx).toLinearMap.comp
    (rightNativeFrame E t ht).toLinearMap) = _
  rw [LinearMap.det_comp,rightNativeFrame_det]

/-- Exact endpoint comparison of the two original canonical sheet derivatives
in the SAME ambient chart. The source transition to c/cM is a separate step. -/
theorem original_transported_joint_eq_frame_mul_delta
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (t : ℝ) (hend : t=0 ∨ t=1) (ht : t∈Icc (0:ℝ) 1)
    (hx : wholeTube Q S (b,γR t) ∈ Φ.target) :
    let D := (nativeAmbientDerivative Φ (wholeTube Q S (b,γR t)) hx).toContinuousLinearMap
    (jointMatrix (sheetMatrix (D.comp (originalLeftDerivative E t)))
      (sheetMatrix (D.comp (originalRightDerivative E t)))).det =
        chartRightFrameFactor E Φ t ht hx * endpointDelta E t := by
  dsimp only
  rw [jointDet_ambient_comp]
  change _ * originalJointDet E t = _
  rw [original_joint_eq_frame_mul_delta E t hend ht,chartRightFrameFactor_eq_native,mul_assoc]
  rfl

#print axioms original_transported_joint_eq_frame_mul_delta
end Poincare4D.ActualOriginalSignedCornerCoordinates
