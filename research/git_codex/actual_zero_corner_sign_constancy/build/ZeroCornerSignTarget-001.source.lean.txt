import ZeroCornerDeterminantTarget
import CanonicalSphereNormalSmooth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualZeroCornerSignConstancy
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The SAME raw original corner geometry gives actual continuity, a genuine
positive room with its specified midpoint, nonvanishing, and one uniform sign.
The sign orientation is an OUTPUT disjunction, never an input. -/
def zeroCornerSignConstancyTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E),
    let η := min (1 : ℝ) (E.edges.F.width / 8)
    let D := actualLowerDeterminant O T Q S a b A E
    0 < η ∧ η / 2 ∈ Ioo (0 : ℝ) η ∧
    ContinuousOn D (Ioo (0 : ℝ) η) ∧
    (∀ t ∈ Ioo (0 : ℝ) η, D t ≠ 0) ∧
    ((∀ t ∈ Ioo (0 : ℝ) η, 0 < D t) ∨
     (∀ t ∈ Ioo (0 : ℝ) η, D t < 0))

end Poincare4D.ActualZeroCornerSignConstancy
#print axioms Poincare4D.ActualZeroCornerSignConstancy.zeroCornerSignConstancyTarget
