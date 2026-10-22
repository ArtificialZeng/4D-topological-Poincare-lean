import NativeOrientationTarget
import CanonicalSphereNormalSmooth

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

open CanonicalSphereArcNormal
open ActualMorseSphereNormalFraming (openInclusionDerivative)

/-- The actual inclusion derivative, retained as a CLE rather than silently set to Id. -/
def ballInclusion {s : ℝ} (b : NormalBall s) : ActualSmoothMorseNormalProducts.E2 ≃L[ℝ] ActualSmoothMorseNormalProducts.E2 :=
  openInclusionDerivative (I := 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2)) (M := ActualSmoothMorseNormalProducts.E2) (normalBallOpen s) b

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Genuine derivative of the literal normal projection through the SAME second tube. -/
theorem second_tube_normal_derivative (w : NormalSphereProduct s) (v : ActualSmoothMorseNormalProducts.E2×ActualSmoothMorseNormalProducts.E2) :
    mfderiv JFour 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (ActualTransverseSphereCornerChart.ambientNormal Q S)
      (wholeTube Q S w) (wholeTubeDerivativeAt Q S w v)=ballInclusion w.1 v.1 := by
  have hn := (ActualTransverseSphereCornerChart.ambientNormal_smoothAt Q S (S w).property).mdifferentiableAt (by simp)
  have hc := mfderiv_comp w hn ((wholeTube_smooth Q S).mdifferentiableAt (by simp))
  have he : ActualTransverseSphereCornerChart.ambientNormal Q S ∘ wholeTube Q S=
      (fun p : NormalSphereProduct s => p.1.val) :=
    funext (ActualTransverseSphereCornerChart.ambientNormal_wholeTube Q S)
  rw [he,←wholeTubeDerivativeAt_eq Q S w] at hc
  have hf := mfderiv_comp w ((normalBall_val_smooth s).mdifferentiableAt (by simp))
    ((contMDiff_fst : ContMDiff NormalProductModel 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) ∞
      (Prod.fst : NormalSphereProduct s → NormalBall s)).mdifferentiableAt (by simp))
  rw [mfderiv_fst] at hf
  have hp := (DFunLike.congr_fun hc v).symm.trans (DFunLike.congr_fun hf v)
  change _=ballInclusion w.1 v.1 at hp
  exact hp

/-- The SAME canonical right sphere pair, invertible only using real regularity on Icc. -/
def rightSpherePair (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ActualSmoothMorseNormalProducts.E2 ≃L[ℝ] ActualSmoothMorseNormalProducts.E2 := by
  let P := sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γR t 1) (canonicalNativeNormal γR t)
  have hi : Injective P := sourcePair_injective (canonicalNativeNormal_independent γR
    (local_ribbon_curve_smooth E.edges.F.V) (same_original_right_gamma_regular E t ht))
  exact (LinearEquiv.ofBijective P.toLinearMap
    ⟨hi,(LinearMap.injective_iff_surjective (f:=P.toLinearMap)).mp hi⟩).toContinuousLinearEquiv

theorem rightSpherePair_apply (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (v : ActualSmoothMorseNormalProducts.E2) :
    rightSpherePair E t ht v=sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γR t 1)
      (canonicalNativeNormal γR t) v := rfl

/-- Actual four-frame on the SECOND tube. Its normal columns use the true inverse inclusion derivative. -/
def rightTubeFrame (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (ActualSmoothMorseNormalProducts.E2×ActualSmoothMorseNormalProducts.E2) ≃L[ℝ] NativeFour :=
  (((ballInclusion b).symm).prodCongr (rightSpherePair E t ht)).trans
    (wholeTubeDerivativeAt Q S (b,γR t))

theorem rightTubeFrame_normal_reading (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (v : ActualSmoothMorseNormalProducts.E2×ActualSmoothMorseNormalProducts.E2) :
    mfderiv JFour 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (ActualTransverseSphereCornerChart.ambientNormal Q S)
      (wholeTube Q S (b,γR t)) (rightTubeFrame E t ht v)=v.1 := by
  change mfderiv JFour 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2)
    (ActualTransverseSphereCornerChart.ambientNormal Q S) (wholeTube Q S (b,γR t))
    (wholeTubeDerivativeAt Q S (b,γR t)
    ((ballInclusion b).symm v.1,rightSpherePair E t ht v.2))=_
  rw [second_tube_normal_derivative]
  exact (ballInclusion b).apply_symm_apply v.1

theorem rightTubeFrame_sphere_columns (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (v : ActualSmoothMorseNormalProducts.E2) :
    rightTubeFrame E t ht (0,v)=originalRightDerivative E t v := by
  unfold originalRightDerivative
  rw [normalSlice_derivative]
  change wholeTubeDerivativeAt Q S (b,γR t)
    ((ballInclusion b).symm 0,rightSpherePair E t ht v)=_
  rw [map_zero,rightSpherePair_apply]
  rfl

/-- Only at the actual meetings is the same right-tube reading the endpoint NS. -/
theorem endpoint_frame_reading (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (hend : t=0 ∨ t=1) (ht : t∈Icc (0:ℝ) 1) (v : ActualSmoothMorseNormalProducts.E2×ActualSmoothMorseNormalProducts.E2) :
    originalSecondNormal E t (rightTubeFrame E t ht v)=v.1 := by
  have hp : A.arcs.leftExtension t=wholeTube Q S (b,γR t) :=
    (E.edges.F.left_arc t).symm.trans (original_endpoint_meeting E t hend)
  unfold originalSecondNormal
  rw [hp]
  exact rightTubeFrame_normal_reading E t ht v

end Poincare4D.ActualNativeEndpointOrientation
#print axioms Poincare4D.ActualNativeEndpointOrientation.rightTubeFrame
#print axioms Poincare4D.ActualNativeEndpointOrientation.endpoint_frame_reading
