import EndpointFrameBlock
import EndpointPointwiseConversion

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

/-- Pure orientation comparison against the exact native standard orientation. -/
theorem native_orientation_comparison
    (o : Orientation ℝ NativeFour (Fin (Module.finrank ℝ NativeFour)))
    (D : NativeFour ≃L[ℝ] NativeFour) :
    (if o=standardNativeOrientation then (1:ℤ) else -1)*
      integerSign (LinearMap.det D.toLinearMap)=
      (if o=Orientation.map _ D.toLinearEquiv standardNativeOrientation then 1 else -1) := by
  have hn : LinearMap.det D.toLinearMap≠0 := by
    simpa only [LinearEquiv.coe_det] using (LinearEquiv.det D.toLinearEquiv).ne_zero
  have hne : standardNativeOrientation≠ -standardNativeOrientation :=
    Module.Ray.ne_neg_self _
  rcases hn.lt_or_gt with hneg|hpos
  · have hm : Orientation.map _ D.toLinearEquiv standardNativeOrientation= -standardNativeOrientation :=
      (Orientation.map_eq_neg_iff_det_neg standardNativeOrientation D.toLinearEquiv (by simp)).mpr hneg
    rw [hm]
    rcases Orientation.eq_or_eq_neg o standardNativeOrientation (by simp) with ho|ho
    · simp [ho,integerSign,sign_neg hneg,hne]
    · simp [ho,integerSign,sign_neg hneg,Ne.symm hne]
  · have hm : Orientation.map _ D.toLinearEquiv standardNativeOrientation=standardNativeOrientation :=
      (Orientation.map_eq_iff_det_pos standardNativeOrientation D.toLinearEquiv (by simp)).mpr hpos
    rw [hm]
    simp [integerSign,sign_pos hpos]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

def rightNativeFrame (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : NativeFour ≃L[ℝ] NativeFour :=
  euclideanCoordinates4.trans (splitEuclideanEquiv.trans (rightTubeFrame E t ht))

theorem rightNativeFrame_det (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    LinearMap.det (rightNativeFrame E t ht).toLinearMap=rightFrameDet E t ht := by
  have hc := LinearMap.det_conj (rightNativeFrame E t ht).toLinearMap euclideanCoordinates4.toLinearEquiv
  have he : (euclideanCoordinates4.toLinearEquiv : NativeFour →ₗ[ℝ] R4).comp
      ((rightNativeFrame E t ht).toLinearMap.comp
        (euclideanCoordinates4.toLinearEquiv.symm : R4 →ₗ[ℝ] NativeFour))=
      (frameCoordinates (rightTubeFrame E t ht).toContinuousLinearMap).toLinearMap := by
    apply LinearMap.ext
    intro v
    change euclideanCoordinates4 (rightTubeFrame E t ht
      (splitEuclideanEquiv (euclideanCoordinates4 (euclideanCoordinates4.symm v))))=
      euclideanCoordinates4 (rightTubeFrame E t ht (splitEuclideanEquiv v))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [he] at hc
  exact hc.symm.trans (LinearMap.det_toMatrix' _).symm

theorem rightFrameDet_ne_zero (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : rightFrameDet E t ht≠0 := by
  rw [←rightNativeFrame_det E t ht]
  simpa only [LinearEquiv.coe_det] using (LinearEquiv.det (rightNativeFrame E t ht).toLinearEquiv).ne_zero

/-- Computed genuine ambient/frame comparison along the SECOND tube only.
No native-coordinate continuity or constancy is built into this definition. -/
def auxiliaryOrientationSign (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ℤ :=
  if (ambientSmoothOrientation oX).val (wholeTube Q S (b,γR t))=
    Orientation.map _ (rightNativeFrame E t ht).toLinearEquiv standardNativeOrientation then 1 else -1

theorem auxiliary_orientation_comparison
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    nativeOrientationCorrection oX (wholeTube Q S (b,γR t))*integerSign (rightFrameDet E t ht)=
      auxiliaryOrientationSign oX E t ht := by
  have h := native_orientation_comparison
    ((ambientSmoothOrientation oX).val (wholeTube Q S (b,γR t))) (rightNativeFrame E t ht)
  rw [rightNativeFrame_det] at h
  exact h

/-- Endpoint-only identification with the actual auxiliary right-tube frame sign. -/
theorem corrected_endpoint_eq_auxiliary_sign
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ)
    (hend : t=0 ∨ t=1) (ht : t∈Icc (0:ℝ) 1) :
    correctedEndpointFactor oX E t=auxiliaryOrientationSign oX E t ht := by
  have hp : A.arcs.leftExtension t=wholeTube Q S (b,γR t) :=
    (E.edges.F.left_arc t).symm.trans (original_endpoint_meeting E t hend)
  unfold correctedEndpointFactor
  rw [endpoint_kappa_eq_frame_sign E t hend ht,hp]
  exact auxiliary_orientation_comparison oX E t ht

end Poincare4D.ActualNativeEndpointOrientation
#print axioms Poincare4D.ActualNativeEndpointOrientation.corrected_endpoint_eq_auxiliary_sign
