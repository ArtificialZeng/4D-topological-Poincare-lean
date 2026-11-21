import R10FUpperNeighborhoodsR42
import R10FHostInteriorR42

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualMitosis
open R41 R42

local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-- The placement's own chart at an interior point is smoothly compatible
with the full Euclidean model on the interior-coordinate restriction. -/
theorem host_interior_partial_diffeomorph {Q : LevelTree} {m : ℕ} (G : SmoothStage Q m)
    {x : Stage Q m} (hx : x ∉ physicalBoundary Q m) :
    letI := G.charts
    ∃ p : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,E₄) (Stage Q m) E₄ ∞, x ∈ p.source := by
  letI := G.charts
  letI := G.manifold
  let J := 𝓡∂ 4
  let d := extChartAt J x
  have hi : J.IsInteriorPoint x := (J.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    (fun hb => hx (G.boundary_eq ▸ hb))
  let e : PartialDiffeomorph J 𝓘(ℝ,E₄) (Stage Q m) E₄ ∞ := {
    toPartialEquiv := d.restr (d ⁻¹' interior (range J))
    open_source := by
      change IsOpen ((extChartAt J x).restr ((extChartAt J x) ⁻¹' interior (range J))).source
      rw [PartialEquiv.restr_source, extChartAt_source]
      exact isOpen_extChartAt_preimage _ isOpen_interior
    open_target := by
      change IsOpen ((extChartAt J x).restr ((extChartAt J x) ⁻¹' interior (range J))).target
      rw [PartialEquiv.restr_target, PartialEquiv.target_inter_inv_preimage_preimage,
        extChartAt_target, inter_assoc, inter_comm (range J) _, inter_eq_left.mpr interior_subset]
      exact ((chartAt (EuclideanHalfSpace 4) x).open_target.preimage J.continuous_invFun).inter isOpen_interior
    contMDiffOn_toFun := (contMDiffOn_extChartAt (I := J) (n := ∞)).mono (by
      rw [show d = extChartAt J x from rfl, PartialEquiv.restr_source, extChartAt_source]
      exact inter_subset_left)
    contMDiffOn_invFun := (contMDiffOn_extChartAt_symm (I := J) (n := ∞) x).mono inter_subset_left }
  refine ⟨e,mem_extChartAt_source x,?_⟩
  exact interior_mono (extChartAt_target_subset_range x) (ModelWithCorners.isInteriorPoint_iff.mp hi)

theorem placedUpper_point_smooth_chart {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) (v : Vertex P.tree 6) (x : placedUpperSix P.into v) :
    letI := G.smoothStage.charts
    ∃ p : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,E₄) (Stage Q 5) E₄ ∞, x.val ∈ p.source := by
  have h := placed_upper_avoids_protected P v x.2
  exact host_interior_partial_diffeomorph G.smoothStage (fun hb => h (Or.inl hb))

end Poincare4D.R10F.R43
