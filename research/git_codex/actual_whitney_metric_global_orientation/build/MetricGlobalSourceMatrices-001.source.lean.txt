import MetricGlobalOrientationTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualWhitneyMetricGlobalOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ManifoldRelativeImmersion TransverseSphereIntersections ActualIntersectionSign ActualSheetCoefficients
open ActualWhitneyMeetingEndpointSignComparison
open ActualEndpointIntersectionCoefficients (originalLeftDerivative originalRightDerivative sheetMatrix sourcePair)
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

def rightNativeColumns (_E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    E2 →L[ℝ] TangentSpace 𝓘(ℝ,E2) (γR t) :=
  (((ContinuousLinearMap.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γR t 1))+
    ((ContinuousLinearMap.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
      (CanonicalSphereArcNormal.canonicalNativeNormal γR t))).comp
    (euclideanCoordinates2 : E2 →L[ℝ] R2)

omit [T2Space X] in
/-- The SECOND actual canonical metric-source derivative retains its exact native chart. -/
theorem rightSourceFrame_eq_native (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    rightSourceFrame E t=(chartTangentEquiv 𝓘(ℝ,E2) (γR t)).toContinuousLinearMap.comp
      (rightNativeColumns E t) := by
  apply ContinuousLinearMap.ext
  intro z
  have h := DFunLike.congr_fun (cell_source_chart_derivative (γR t))
    ((chartTangentEquiv 𝓘(ℝ,E2) (γR t)) (rightNativeColumns E t z))
  change (chartTangentEquiv 𝓘(ℝ,E2) (sourceSphere (γR t)))
    (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) cellSphereDiffeomorph (γR t)
      ((chartTangentEquiv 𝓘(ℝ,E2) (γR t)).symm
        ((chartTangentEquiv 𝓘(ℝ,E2) (γR t)) (rightNativeColumns E t z)))) =
      (chartTangentEquiv 𝓘(ℝ,E2) (γR t)) (rightNativeColumns E t z) at h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

omit [T2Space X] in
/-- Exact old first native derivative, recovered through the true metric source frame. -/
theorem left_framed_matrix_eq_native (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    sheetDerivativeMatrix (coordinateDerivative
      ((firstSheetDerivative (sliceMap O T a) (sourceSphere (γL t))).comp (sourceArcFrame E t)))=
      sheetMatrix (originalLeftDerivative E t) := by
  rw [metric_slice_represented_derivative,sourceArcFrame_eq_native]
  ext i j
  change euclideanCoordinates4
    ((chartTangentEquiv JFour (normalSlice O T a (γL t)))
      (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) (γL t)
        ((chartTangentEquiv 𝓘(ℝ,E2) (γL t)).symm
          ((chartTangentEquiv 𝓘(ℝ,E2) (γL t))
            (nativeArcColumns E t (euclideanCoordinates2.symm (Pi.single j 1))))))) i = _
  rw [ContinuousLinearEquiv.symm_apply_apply,chartTangentEquiv_eq_model]
  rfl

/-- Exact old second native derivative at the SAME physical endpoint meeting. -/
theorem right_framed_matrix_eq_native (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t=0 ∨ t=1) :
    sheetDerivativeMatrix (coordinateDerivative
      ((secondSheetDerivative (sliceMap O T a) (sliceMap Q S b) (sourceSphere (γL t))
        (sourceSphere (γR t)) (sourceMeeting (γL t) (γR t) (endpointMeeting E t ht))).comp
          (rightSourceFrame E t)))=sheetMatrix (originalRightDerivative E t) := by
  rw [secondSheetDerivative_eq_first,metric_slice_represented_derivative,rightSourceFrame_eq_native]
  ext i j
  change euclideanCoordinates4
    ((chartTangentEquiv JFour (normalSlice Q S b (γR t)))
      (mfderiv 𝓘(ℝ,E2) JFour (normalSlice Q S b) (γR t)
        ((chartTangentEquiv 𝓘(ℝ,E2) (γR t)).symm
          ((chartTangentEquiv 𝓘(ℝ,E2) (γR t))
            (rightNativeColumns E t (euclideanCoordinates2.symm (Pi.single j 1))))))) i = _
  rw [ContinuousLinearEquiv.symm_apply_apply,chartTangentEquiv_eq_model]
  rfl

/-- Reuse the actual ambient/source chain rule for a pure source frame change. -/
theorem framed_sheet_matrix (D : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4)) (P : E2 →L[ℝ] E2) :
    sheetDerivativeMatrix (coordinateDerivative (D.comp P))=
      sheetDerivativeMatrix (coordinateDerivative D)*sourceJacobianMatrix P := by
  have hi : ambientJacobianMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))=(1 : AmbientMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := sheetMatrix_chain D (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) P
  simpa only [ContinuousLinearMap.id_comp,hi,Matrix.one_mul] using h

end Poincare4D.ActualWhitneyMetricGlobalOrientation
#print axioms Poincare4D.ActualWhitneyMetricGlobalOrientation.left_framed_matrix_eq_native
#print axioms Poincare4D.ActualWhitneyMetricGlobalOrientation.right_framed_matrix_eq_native
