import NativeSheetProducerTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualNativeSheetProducerSpec
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualRoundLensSource ActualRoundLensImageTransport ActualOriginalCollarSheetIsolation
open ManifoldArcRealization.FiniteFamilyDiskClearing
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Specification only: no proof is claimed. The first sphere's real source
arc must be straightened on its own original CellBoundary 3 source. This is
not furnished by an arbitrary ambient WholeBoundaryChart. -/
def originalStationarySourceChartTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (_E : OpenTwoMatchedEdges O T Q S a b A γL γR),
    ∃ c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞,
      ∀ t : unitInterval, γL t ∈ c.source ∧ c (γL t) = ((2*(t:ℝ)-1 : ℝ) : ℂ)

end Poincare4D.ActualNativeSheetProducerSpec
