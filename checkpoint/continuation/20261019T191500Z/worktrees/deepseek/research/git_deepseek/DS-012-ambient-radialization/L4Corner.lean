import ChainFull
import PushoffBridge
import Split
import WholeOriginalHolesPushOff

/-! L4 corner: the coordinate bound and the scaled split chart used by the push-off bridge. -/

open Set

namespace DSCenterChain

/-- The scaled, translated split chart `x ↦ (1/4) • split x + (1,0)`. -/
noncomputable def bridgeChart : DSTubeModel.E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  (splitHomeomorph.trans (Homeomorph.smul (Units.mk0 ((1 : ℝ) / 4) (by norm_num)))).trans
    (Homeomorph.addRight ((1 : ℝ), 0))

theorem bridgeChart_zero : bridgeChart 0 = ((1 : ℝ), 0) := by
  simp [bridgeChart, splitHomeomorph_zero]

/-- The coordinate bound in the Euclidean norm: each coordinate is dominated by the norm. -/
theorem coord_bound (x : DSTubeModel.E4) : |x 3| ≤ ‖x‖ := by
  have hsq : ‖x 3‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ 3)
  rw [Real.norm_eq_abs] at hsq
  nlinarith [abs_nonneg (x 3), norm_nonneg x]

end DSCenterChain
