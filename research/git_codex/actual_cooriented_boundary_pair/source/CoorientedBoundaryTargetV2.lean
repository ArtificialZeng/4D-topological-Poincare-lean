import CoorientedBoundaryTarget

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
/-- Explicit faithful raw contract V2. V1 inferred away T2Space X;
V2 retains the originally declared Hausdorff native-manifold setting.
No cooriented cancellation, desired sign, boundary section or zero winding is assumed. -/
def actualBoundaryCoorientedPairTargetV2 : Prop :=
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
        actualCoorientedArcIndex O T Q S a γL 1 = 0)

end Poincare4D.ActualCoorientedBoundaryPair
#print axioms Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTargetV2
