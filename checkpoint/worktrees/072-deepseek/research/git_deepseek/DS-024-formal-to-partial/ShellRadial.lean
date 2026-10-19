import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
open Set Metric

namespace DSShellGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The moved set of a homeomorphism supported in `{‖x‖ < b}` has closure inside `closedBall 0 b`. -/
theorem moved_closure_subset_closedBall (h : E ≃ₜ E) {b : ℝ}
    (hfix_out : ∀ x, b ≤ ‖x‖ → h x = x) :
    closure {x | h x ≠ x} ⊆ Metric.closedBall (0 : E) b := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  by_contra h
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
  exact hx (hfix_out x (le_of_lt h))

/-- A homeomorphism supported in `{‖x‖ < b}` with `b < 1` has compact moved closure. -/
theorem isCompact_moved_closure (h : E ≃ₜ E) {b : ℝ} (_hb : b < 1)
    (hfix_out : ∀ x, b ≤ ‖x‖ → h x = x) :
    IsCompact (closure {x | h x ≠ x}) :=
  (isCompact_closedBall (0 : E) b).of_isClosed_subset isClosed_closure
    (moved_closure_subset_closedBall h hfix_out)

end DSShellGeometry
