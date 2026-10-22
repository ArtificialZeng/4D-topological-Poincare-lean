import LowerZeroCornerCoefficient

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualZeroCornerLowerDeterminant
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The actual signed second-normal reading, not a chosen sign certificate. -/
def actualLowerDeterminant
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℝ :=
  normalDet
    (firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t)
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
      (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t))

/-- Actual original geometry supplies the unique coefficient and its literal
positive-denominator determinant formula. No sign is assumed or erased. -/
def zeroCornerDeterminantTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (t : ℝ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : t < E.edges.F.width/8),
    let av := firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t
    0 < normalDet av (normalQuarterTurn av) ∧
    ∃! c : ℝ, c ≠ 0 ∧
      canonicalLowerClass W t ht = c • zeroCornerLowerClass W t ht hsmall ∧
      c = actualLowerDeterminant O T Q S a b A E t /
        normalDet av (normalQuarterTurn av) ∧
      (0 < c ↔ 0 < actualLowerDeterminant O T Q S a b A E t)

end Poincare4D.ActualZeroCornerLowerDeterminant
#print axioms Poincare4D.ActualZeroCornerLowerDeterminant.zeroCornerDeterminantTarget
