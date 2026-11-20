import R3CStatements
import A9XNativeChart
import A9XAnnulusWindow
import A9AUnfoldChartRank
import VAXRimChart
import VAXPinned

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Thm51Rows34
open Thm51Rows34.R2 (FourSpace)
open A9X

export VAX (pinnedTower pinnedTower_pin pinnedTower_nonempty unary_low)
export A9A (nativeChart_unfolded_smooth_and_rank_two nativeChart_cutoff_rank_two
  row3UnfoldedRounded_from_compression)
export A9X (collarWindow_native_regular)

def witnessedRadius : ℝ := 3 / 4

theorem witnessedRadius_mem : witnessedRadius ∈ Ioo (2 / 3 : ℝ) 1 := by
  norm_num [witnessedRadius]

theorem witnessedRadius_bounds : 0 < witnessedRadius ∧ witnessedRadius < 1 := by
  norm_num [witnessedRadius]

private def pushedCoordinates (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) :
    strictStrip := by
  have hu := mem_sphere_zero_iff_norm.mp p.1.property
  have hw := mem_sphere_zero_iff_norm.mp p.2.property
  refine ⟨(r • (p.1 : ℂ), (p.2 : ℂ)), ?_⟩
  change ‖r • (p.1 : ℂ)‖ < 1 ∧ ‖(p.2 : ℂ)‖ < 4 / 3 ∧
    r • (p.1 : ℂ) ≠ 0 ∧ (p.2 : ℂ) ≠ 0
  rw [norm_smul, Real.norm_of_nonneg hr.1.le, hu, mul_one, hw]
  exact ⟨hr.2, by norm_num, smul_ne_zero hr.1.ne'
    (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)),
    norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)⟩

/-- The actual inward copy has an open native chart at every parameter. -/
theorem inwardTorus_in_nativeChart (Q : LevelTree) (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) :
    (inwardTorus Q r hr a p).val.val ∈ (strictNativeChart a).target := by
  let x := pushedCoordinates r hr p
  have hx : x.val ∈ (strictNativeChart a).source := by
    rw [strictNativeChart_source]
    exact x.property
  have htarget := (strictNativeChart a).map_source hx
  rw [strictNativeChart_apply a x] at htarget
  exact htarget

/-- At the very parameter obstructing the original torus, its prescribed push
lies in an open chart of the same handle. This checks the precise failed premise. -/
theorem row3_old_rim_and_inward_chart (Q : LevelTree) (a : PortIndex Q 1) :
    ∃ p : S1 × S1,
      (∀ c : OpenPartialHomeomorph FourSpace (Handle Q),
        (distinguishedTorus Q 2 1 one_le_two a.1 a.2 p).val ∉ c.target) ∧
      (inwardTorus Q witnessedRadius witnessedRadius_bounds a p).val.val ∈
        (strictNativeChart a).target := by
  obtain ⟨p, h⟩ := VAX.torus_has_no_chart_at_rim Q 1 a
  exact ⟨p, h, inwardTorus_in_nativeChart Q a _ witnessedRadius_bounds p⟩

theorem actual_inwardTorus_homotopic {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1) :
    (inwardTorus Q witnessedRadius witnessedRadius_bounds a).Homotopic (R.torus a.1 a.2) :=
  A9A.inwardTorus_homotopic_torus R _ witnessedRadius_bounds a

end Poincare4D.Row34R3
