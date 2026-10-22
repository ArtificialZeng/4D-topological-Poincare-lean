import ActualSecondTubeFrame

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

/-- Literal native coordinate matrix of the produced 2+2 frame. -/
def frameCoordinates (D : (ActualSmoothMorseNormalProducts.E2×ActualSmoothMorseNormalProducts.E2) →L[ℝ] NativeFour) : R4 →L[ℝ] R4 :=
  euclideanCoordinates4.toContinuousLinearMap.comp (D.comp splitEuclideanEquiv.toContinuousLinearMap)

def normalSphereBlocks (A B : SourceMatrix) : AmbientMatrix :=
  !![A 0 0,A 0 1,B 0 0,B 0 1;
     A 1 0,A 1 1,B 1 0,B 1 1;
     1,0,0,0;
     0,1,0,0]

theorem normalSphereBlocks_det (A B : SourceMatrix) : (normalSphereBlocks A B).det=B.det := by
  rw [Matrix.det_fin_two B]
  simp [normalSphereBlocks,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove]
  ring

/-- The actual lower block is identity after normalization; the block swap is even. -/
theorem paired_normalized_frame_matrix (D : (ActualSmoothMorseNormalProducts.E2×ActualSmoothMorseNormalProducts.E2) →L[ℝ] NativeFour)
    (NT NS : NativeFour →L[ℝ] ActualSmoothMorseNormalProducts.E2) (R : ActualSmoothMorseNormalProducts.E2 →L[ℝ] NativeFour)
    (hNS : ∀ v, NS (D v)=v.1) (hR : ∀ v, D (0,v)=R v) :
    derivativeMatrix ((pairedCoordinates NT NS).comp (frameCoordinates D))=
      normalSphereBlocks (readingMatrix NT (D.comp (ContinuousLinearMap.inl ℝ ActualSmoothMorseNormalProducts.E2 ActualSmoothMorseNormalProducts.E2)))
        (readingMatrix NT R) := by
  have hSR : ∀ v, NS (R v)=0 := by
    intro v
    rw [←hR v,hNS]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [derivativeMatrix,LinearMap.toMatrix'_apply,pairedCoordinates,frameCoordinates,
      readingMatrix,normalSphereBlocks,splitEuclideanEquiv,splitLinearEquiv,
      ContinuousLinearEquiv.prodCongr_apply,Fin.append,Fin.addCases,hNS,hR,hSR]

theorem paired_normalized_frame_det (D : (ActualSmoothMorseNormalProducts.E2×ActualSmoothMorseNormalProducts.E2) →L[ℝ] NativeFour)
    (NT NS : NativeFour →L[ℝ] ActualSmoothMorseNormalProducts.E2) (R : ActualSmoothMorseNormalProducts.E2 →L[ℝ] NativeFour)
    (hNS : ∀ v, NS (D v)=v.1) (hR : ∀ v, D (0,v)=R v) :
    (derivativeMatrix (pairedCoordinates NT NS)).det * (derivativeMatrix (frameCoordinates D)).det=
      (readingMatrix NT R).det := by
  have h := congrArg (fun M : AmbientMatrix => M.det)
    (paired_normalized_frame_matrix D NT NS R hNS hR)
  rw [show derivativeMatrix ((pairedCoordinates NT NS).comp (frameCoordinates D))=
    derivativeMatrix (pairedCoordinates NT NS)*derivativeMatrix (frameCoordinates D) from
      LinearMap.toMatrix'_comp _ _,Matrix.det_mul,normalSphereBlocks_det] at h
  exact h

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

def rightFrameDet (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ℝ :=
  (derivativeMatrix (frameCoordinates (rightTubeFrame E t ht).toContinuousLinearMap)).det

/-- Native determinant comparison is asserted only at the two actual original meetings. -/
theorem endpoint_frame_determinant (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (hend : t=0 ∨ t=1) (ht : t∈Icc (0:ℝ) 1) :
    originalPairOrientation E t * rightFrameDet E t ht=originalRightNormalDet E t :=
  paired_normalized_frame_det (rightTubeFrame E t ht).toContinuousLinearMap
    (originalFirstNormal E t) (originalSecondNormal E t) (originalRightDerivative E t)
    (endpoint_frame_reading E t hend ht) (rightTubeFrame_sphere_columns E t ht)

/-- The actual endpoint kappa equals the sign of the produced SECOND-tube frame. -/
theorem endpoint_kappa_eq_frame_sign (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (hend : t=0 ∨ t=1) (ht : t∈Icc (0:ℝ) 1) :
    endpointOrientationFactor E t=integerSign (rightFrameDet E t ht) := by
  have hf := congrArg integerSign (endpoint_frame_determinant E t hend ht)
  rw [integerSign_mul] at hf
  have hs := integerSign_sq_of_ne_zero (originalEndpointIntersectionTarget_holds A γL γR E t hend).2.1
  unfold endpointOrientationFactor
  calc
    _ = integerSign (originalPairOrientation E t)*
      (integerSign (originalPairOrientation E t)*integerSign (rightFrameDet E t ht)) := by rw [hf]
    _ = (integerSign (originalPairOrientation E t)*integerSign (originalPairOrientation E t))*
      integerSign (rightFrameDet E t ht) := by ring
    _ = _ := by rw [hs,one_mul]

end Poincare4D.ActualNativeEndpointOrientation
#print axioms Poincare4D.ActualNativeEndpointOrientation.endpoint_kappa_eq_frame_sign
