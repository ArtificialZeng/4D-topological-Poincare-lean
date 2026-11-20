import GPLRow3InwardRounding

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem cap_outer_read {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (z : UnitDisk) (hz : (3 : ℝ) / 4 ≤ ‖(z : ℂ)‖) :
    (row3CollaredCompression R a).cap z = row3InwardCapRead R a
      ⟨max ‖(z : ℂ)‖ (7 / 4 - ‖(z : ℂ)‖) • (‖(z : ℂ)‖⁻¹ • (z : ℂ)), by
        have hn : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
        have hp : 0 < ‖(z : ℂ)‖ := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hz
        have hm : 0 < max ‖(z : ℂ)‖ (7 / 4 - ‖(z : ℂ)‖) := hp.trans_le (le_max_left _ _)
        change 0 < ‖max ‖(z : ℂ)‖ (7 / 4 - ‖(z : ℂ)‖) • (‖(z : ℂ)‖⁻¹ • (z : ℂ))‖ ∧ _
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hm.le,
          Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', mul_one]
        exact ⟨hm, max_le hn (by linarith)⟩⟩ := by
  unfold row3CollaredCompression row3CapCollarTrack capInwardCollarTrack
  simp only [ContinuousMap.comp_apply]
  refine (ContinuousMap.liftClosedCover_coe (i := true) ⟨(1,z), ?_⟩).trans ?_
  · change 1 - (1 : ℝ) / 4 ≤ ‖(z : ℂ)‖
    linarith
  · change row3InwardCapRead R a _ = row3InwardCapRead R a _
    congr 1
    apply Subtype.ext
    change (1 - min (‖(z : ℂ)‖ - (1 - 1 / 4)) (1 - ‖(z : ℂ)‖)) •
      (‖(z : ℂ)‖⁻¹ • (z : ℂ)) = _
    congr 1
    rcases le_total (7 / 8 : ℝ) ‖(z : ℂ)‖ with h | h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
end Poincare4D.A9X
