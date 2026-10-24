import C3OutsideTimeZeroReadout
import C3NegPieceCover

/-! Frozen original child OUTER COLLAR finite plane-image cover.
All values are the literal original truncC3Map child summand, including the whole
boundary circle. The positive width is produced, not supplied. The native
ieFamily and original parent are fixed. No parent-track coverage or whole-disk
immersion is asserted. -/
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

def childBoundaryPieceCoverTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ η : ℝ, 0 < η ∧ η < FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ∧
      ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
        ∀ z : FiniteKinkCore.SourceDisk (T.kinkCount 2 w),
          FiniteKinkPorts.outerRadius (T.kinkCount 2 w) - η ≤ ‖(z : ℂ)‖ →
          ∃ i, truncC3Map T w (Sum.inl z) ∈ e i '' K i

theorem childBoundaryPieceCoverExactRaw (h : childBoundaryPieceCoverTarget) :
    childBoundaryPieceCoverTarget := h
end Poincare4D.ActualChildBoundaryPieceCover
#print axioms Poincare4D.ActualChildBoundaryPieceCover.childBoundaryPieceCoverExactRaw
