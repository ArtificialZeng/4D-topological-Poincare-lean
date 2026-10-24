import ChildBoundaryPieceCoverCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualChildBoundaryPieceCover
open Set Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map)

theorem childBoundaryPieceCover_raw :
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ η : ℝ, 0 < η ∧ η < FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ∧
      ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
        ∀ z : FiniteKinkCore.SourceDisk (T.kinkCount 2 w),
          FiniteKinkPorts.outerRadius (T.kinkCount 2 w) - η ≤ ‖(z : ℂ)‖ →
          ∃ i, truncC3Map T w (Sum.inl z) ∈ e i '' K i := childBoundaryPieceCoverTarget_holds

end Poincare4D.ActualChildBoundaryPieceCover
#print axioms Poincare4D.ActualChildBoundaryPieceCover.childBoundaryPieceCoverTarget_holds
#print axioms Poincare4D.ActualChildBoundaryPieceCover.childBoundaryPieceCover_raw
