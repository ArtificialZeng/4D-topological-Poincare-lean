import R10FSourceControlR42
import RGCFlatDiskHelpers

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3
open ActualBetaDesignR4 (e4ToCC)

theorem host_interior_chart {Q : LevelTree} {m : ℕ} (G : SmoothStage Q m)
    {y : Stage Q m} (hy : y ∉ physicalBoundary Q m) :
    ∃ p : OpenPartialHomeomorph (ℂ × ℂ) (Stage Q m), y ∈ p.target := by
  letI := G.charts
  let J := 𝓡∂ 4
  let d := extChartAt J y
  have hi : J.IsInteriorPoint y := (J.isInteriorPoint_iff_not_isBoundaryPoint y).mpr
    (fun hb => hy (G.boundary_eq ▸ hb))
  let e : OpenPartialHomeomorph (Stage Q m) (EuclideanSpace ℝ (Fin 4)) := {
    toPartialEquiv := d.restr (d ⁻¹' interior (range J))
    open_source := by
      change IsOpen ((extChartAt J y).restr ((extChartAt J y) ⁻¹' interior (range J))).source
      rw [PartialEquiv.restr_source, extChartAt_source]
      exact isOpen_extChartAt_preimage _ isOpen_interior
    open_target := by
      change IsOpen ((extChartAt J y).restr ((extChartAt J y) ⁻¹' interior (range J))).target
      rw [PartialEquiv.restr_target, PartialEquiv.target_inter_inv_preimage_preimage,
        extChartAt_target, inter_assoc, inter_comm (range J) _, inter_eq_left.mpr interior_subset]
      exact ((chartAt (EuclideanHalfSpace 4) y).open_target.preimage J.continuous_invFun).inter
        isOpen_interior
    continuousOn_toFun := (continuousOn_extChartAt (I := J) y).mono inter_subset_left
    continuousOn_invFun := (continuousOn_extChartAt_symm (I := J) y).mono inter_subset_left }
  have he : y ∈ e.source := by
    refine ⟨mem_extChartAt_source y,?_⟩
    have h := ModelWithCorners.isInteriorPoint_iff.mp hi
    change d y ∈ interior (range J)
    exact (interior_mono (extChartAt_target_subset_range y)) h
  let p := e4ToCC.symm.toOpenPartialHomeomorph.trans e.symm
  refine ⟨p,?_⟩
  exact ⟨he,mem_univ _⟩

end Poincare4D.R10F.R42
