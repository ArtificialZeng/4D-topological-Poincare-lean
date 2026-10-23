import ClosedStationaryLineConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualClosedStationarySheetLine
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar SameRichCollarGenericDisk ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Expanded original consumer for the root's closed-boundary clean3.
There is no endpoint-intersection, rank-three, or framing input. -/
theorem actual_closed_stationary_sheet_line
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (gammaL gammaR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR)
    (W : OpenWholeCollar O T Q S a b E)
    (hRich : RichBoundaryGeometry W) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range ⊓
        originalSheetTangent O T a (gammaL t) =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) :=
  closedStationarySheetLineTarget_holds X r s O T Q S a b A gammaL gammaR E W hRich t ht

end Poincare4D.ActualClosedStationarySheetLine
#print axioms Poincare4D.ActualClosedStationarySheetLine.actual_closed_stationary_sheet_line
