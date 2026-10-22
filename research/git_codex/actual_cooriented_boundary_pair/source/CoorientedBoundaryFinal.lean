import CoorientedBoundaryTargetV2
import CoorientedBoundaryConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCoorientedBoundaryPair
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
/-- Exact proof of the explicitly frozen original Hausdorff native contract.
This is not a discharge of the accidentally stronger no-T2 V1 closure. -/
theorem actualBoundaryCoorientedPairTargetV2_holds : actualBoundaryCoorientedPairTargetV2 := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W
  exact actualBoundaryCoorientedPairTarget_holds W

/-- Fully expanded faithful raw consumer; no extra premise beyond V2. -/
theorem exact_raw_cooriented_boundary_consumer_v2 :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (_W : OpenWholeCollar O T Q S a b E),
    (EndpointCompatibility E ↔ endpointDelta E 0 * endpointDelta E 1 < 0) ∧
    (EndpointCompatibility E ↔
      actualCoorientedArcIndex O T Q S a γL 0 +
        actualCoorientedArcIndex O T Q S a γL 1 = 0) := actualBoundaryCoorientedPairTargetV2_holds

end Poincare4D.ActualCoorientedBoundaryPair
#print axioms Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTargetV2_holds
#print axioms Poincare4D.ActualCoorientedBoundaryPair.exact_raw_cooriented_boundary_consumer_v2
