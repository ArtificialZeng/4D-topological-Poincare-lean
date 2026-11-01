import NativeOrientationCheckpoint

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

/-- Fully expanded ORIGINAL telescope for the proved checkpoint, not the unproved full Target. -/
theorem exact_raw_original_endpoint_orientation_checkpoint :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR),
    (correctedEndpointFactor oX E 0=1 ∨ correctedEndpointFactor oX E 0= -1) ∧
    (∀ (t : ℝ) (ht : t∈Icc (0:ℝ) 1), rightFrameDet E t ht≠0) ∧
    (∀ (t : ℝ) (_hend : t=0 ∨ t=1) (ht : t∈Icc (0:ℝ) 1),
      correctedEndpointFactor oX E t=auxiliaryOrientationSign oX E t ht) ∧
    ∀ t : ℝ, t=0 ∨ t=1 →
      correctedEndpointFactor oX E t * orientedEndpointCoefficient oX E t=
        integerSign (endpointDelta E t) :=
  actual_original_endpoint_orientation_checkpoint

end Poincare4D.ActualNativeEndpointOrientation
