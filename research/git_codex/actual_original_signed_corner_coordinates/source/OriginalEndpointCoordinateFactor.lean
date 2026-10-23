import OriginalCanonicalSheetMatrix
import OriginalCoordinateFactorsMain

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
open ActualOriginalMovingSourceChart SameRichCollarGenericDisk ActualCollarImmersionBridge
open ActualIntersectionSign WhitneyBoundaryRealization ActualNativeRoundPositionProducer
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Exact native-to-coordinate determinant equality at an original matched
endpoint. Every factor is computed from the actual fixed charts and sheets. -/
theorem original_endpoint_coordinate_factor
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (c cM : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (cleared : C(CellBoundary 3,X))
    (hc : ∀ u ∈ Icc (-1:ℝ) 1, (u:ℂ) ∈ c.target ∧ c.symm (u:ℂ)=γL ((u+1)/2))
    (hcM : ∀ u ∈ Icc (-1:ℝ) 1, (u:ℂ) ∈ cM.target ∧ cM.symm (u:ℂ)=γR ((u+1)/2))
    (hgerm : ∀ u ∈ Icc (-1:ℝ) 1,
      cleared =ᶠ[𝓝 (c.symm (u:ℂ))] originalSphereMap O T a)
    (t : ℝ) (hend : t=0 ∨ t=1) (ht : t∈Icc (0:ℝ) 1)
    (hx : wholeTube Q S (b,γR t) ∈ Φ.target) :
    intersectionDet
      (fderiv ℝ (Φ.symm ∘ cleared ∘ c.symm) ((2*t-1:ℝ):ℂ))
      (fderiv ℝ (Φ.symm ∘ originalSphereMap Q S b ∘ cM.symm) ((2*t-1:ℝ):ℂ)) *
      (4*sourceOrientationScalar γL (nativeSourceChart c) t*
        sourceOrientationScalar γR (nativeSourceChart cM) t) =
      chartRightFrameFactor E Φ t ht hx * endpointDelta E t := by
  have he : 2*t-1 ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hg := coordinate_sheet_germ_of_source_germ (originalSphereMap O T a) cleared c Φ
    ((2*t-1:ℝ):ℂ) (hc _ he).1 (hgerm _ he)
  rw [hg.fderiv_eq]
  have hγL := local_ribbon_curve_smooth E.edges.F.P
  have hγR := local_ribbon_curve_smooth E.edges.F.V
  obtain ⟨hsL,hcL⟩ := original_source_axis_data γL c hc
  obtain ⟨hsR,hcR⟩ := original_source_axis_data γR cM hcM
  have hTL := sourceTransition_first_column γL hγL (nativeSourceChart c) hsL hcL t ht
  have hTR := sourceTransition_first_column γR hγR (nativeSourceChart cM) hsR hcR t ht
  change intersectionDet
    (fderiv ℝ (Φ.symm ∘ normalSlice O T a ∘ c.symm) ((2*t-1:ℝ):ℂ))
    (fderiv ℝ (Φ.symm ∘ normalSlice Q S b ∘ cM.symm) ((2*t-1:ℝ):ℂ)) *
    (4*(fderiv ℝ (sourceTransition γL (nativeSourceChart c)) (t,0) (0,1)).im*
      (fderiv ℝ (sourceTransition γR (nativeSourceChart cM)) (t,0) (0,1)).im) = _
  rw [←transported_complex_joint_det _ _ _ _ hTL hTR]
  have heq := (originalEndpointIntersectionTarget_holds A γL γR E t hend).1
  have hxL : normalSlice O T a (γL t) ∈ Φ.target := by rw [heq]; exact hx
  rw [canonical_sheet_matrix_transport (normalSlice O T a) (normalSlice_smooth O T a)
    γL hγL c Φ hc t ht hxL]
  rw [canonical_sheet_matrix_transport (normalSlice Q S b) (normalSlice_smooth Q S b)
    γR hγR cM Φ hcM t ht hx]
  change (jointMatrix
    (sheetMatrix ((nativeAmbientDerivative Φ (normalSlice O T a (γL t)) hxL).toContinuousLinearMap.comp
      (originalLeftDerivative E t)))
    (sheetMatrix ((nativeAmbientDerivative Φ (normalSlice Q S b (γR t)) hx).toContinuousLinearMap.comp
      (originalRightDerivative E t)))).det = _
  have heq' : wholeTube O T (a,γL t) = wholeTube Q S (b,γR t) := heq
  simpa only [normalSlice,heq'] using original_transported_joint_eq_frame_mul_delta E Φ t hend ht hx

#print axioms original_endpoint_coordinate_factor
end Poincare4D.ActualOriginalSignedCornerCoordinates
