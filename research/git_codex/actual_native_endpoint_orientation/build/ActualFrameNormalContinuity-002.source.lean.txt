import ActualFrameSphereContinuity
import NativeFrameOrientationAlgebra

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


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- The actual normal columns are continuous in the native TOTAL tangent bundle.
The source vector keeps the inverse of the true normal-ball inclusion derivative. -/
theorem right_normal_column_total_continuous
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (v : ActualSmoothMorseNormalProducts.E2) :
    Continuous (fun t : ℝ => (⟨wholeTube Q S (b,γR t),
      wholeTubeDerivativeAt Q S (b,γR t) ((ballInclusion b).symm v,0)⟩ :
        TangentBundle JFour X)) := by
  have hz : Continuous (fun t : ℝ => (⟨γR t,0⟩ :
      TangentBundle 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (CellBoundary 3))) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ).comp
      (local_ribbon_curve_smooth E.edges.F.V).continuous
  have hp : Continuous (fun t : ℝ => (⟨(b,γR t),((ballInclusion b).symm v,0)⟩ :
      TangentBundle NormalProductModel (NormalSphereProduct s))) :=
    (contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2))
      (I' := 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2))
      (M := NormalBall s) (M' := CellBoundary 3) (n := 0)).continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ => (⟨b,(ballInclusion b).symm v⟩ :
        TangentBundle 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) (NormalBall s)))).prodMk hz)
  have h := ((wholeTube_smooth Q S).continuous_tangentMap (by simp)).comp hp
  change Continuous (fun t : ℝ => (⟨wholeTube Q S (b,γR t),
      mfderiv NormalProductModel JFour (wholeTube Q S) (b,γR t)
        ((ballInclusion b).symm v,0)⟩ : TangentBundle JFour X)) at h
  convert h using 1
  funext t
  congr 1
  exact DFunLike.congr_fun (wholeTubeDerivativeAt_eq Q S (b,γR t)) _

end Poincare4D.ActualNativeEndpointOrientation
#print axioms Poincare4D.ActualNativeEndpointOrientation.right_normal_column_total_continuous
