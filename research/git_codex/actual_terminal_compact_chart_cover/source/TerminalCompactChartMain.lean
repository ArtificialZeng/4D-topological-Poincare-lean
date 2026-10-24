import TerminalCompactChartCore
import TerminalCompactChartRaw
import InteriorPhysicalReadout
import TerminalRayBlockInterior

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalCompactChartCover
open Set Topology unitInterval GlobalSelfPlumbing
open DifferentialGeometry.Topology FiniteOrientationTransitions
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers

theorem nativeBand_interior {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (r s : I) (hrs : r ≤ s) (hs : (s:ℝ) < 1) (p : Parameters) :
    nativeBand sign k r s p ∉ FiniteKinkBoundary.boundarySet sign := by
  apply ActualTerminalRayBlockInteriorProof.ray_not_mem
  exact (show (Icc.convexComb r s p.2:ℝ) ≤ s from Icc.convexComb_le hrs p.2).trans_lt hs

theorem terminalCompactChartTarget_holds : terminalCompactChartTarget := by
  refine ⟨finite_chartIndex,?_⟩
  intro n sign k r s _ hrs hs
  exact compact_chart_cover sign (nativeBand sign k r s) (nativeBand_continuous sign k r s)
    (nativeBand_interior sign k r s hrs.le hs)

theorem exact_consumer : terminalCompactChartTarget :=
  raw_terminalCompactChartTarget terminalCompactChartTarget_holds

/-- Whole original annular shadow, in the SAME Stage, with compact canonical-chart
parameter sets and full pointwise marking. Coordinate differentiability is a
separate finite physical-readout refinement, not an assumption here. -/
theorem original_shadow_compact_chart_cover (T : LevelTree) (N : ℕ)
    (i : TerminalPort T N) (r s : I) (hr : 0 < (r:ℝ)) (hrs : r < s) (hs : (s:ℝ) < 1) :
    ∃ (D : ChartIndex (T.kinkCount N i.1) → Set Parameters)
      (b : ∀ j, D j → sourceSet j),
      (⋃ j, D j) = univ ∧
      (∀ j, IsCompact (D j) ∧ Continuous (b j) ∧
        ∀ p : D j, stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) j (b j p)) =
          shadow T N (originalCircle T N i) r s p) := by
  obtain ⟨D,b,hcover,hb⟩ := terminalCompactChartTarget_holds.2
    _ (T.sign N i.1) i.2 r s hr hrs hs
  refine ⟨D,b,hcover,fun j => ⟨(hb j).1,(hb j).2.1,?_⟩⟩
  intro p
  rw [(hb j).2.2 p]
  exact (ActualTerminalShadowSmoothPieces.original_stage_ray T N i p.val.1
    (Icc.convexComb r s p.val.2)).symm

end Poincare4D.ActualTerminalCompactChartCover
#print axioms Poincare4D.ActualTerminalCompactChartCover.exact_consumer
#print axioms Poincare4D.ActualTerminalCompactChartCover.original_shadow_compact_chart_cover
