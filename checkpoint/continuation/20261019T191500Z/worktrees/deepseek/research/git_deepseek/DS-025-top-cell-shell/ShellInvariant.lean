import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology

namespace DSTopCellShell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse of a homeomorphism that fixes the outside of the `b`-ball (`b < 1`) preserves the
open unit ball. -/
theorem symm_preserves_ball {e : E ≃ₜ E} {b : ℝ} (hb : b < 1)
    (hfix : ∀ x : E, b ≤ ‖x‖ → e x = x) :
    ∀ x : E, ‖x‖ < 1 → ‖e.symm x‖ < 1 := by
  intro x hx
  by_contra h
  push_neg at h
  have hb' : b ≤ ‖e.symm x‖ := le_trans hb.le h
  have hfix' := hfix (e.symm x) hb'
  rw [e.apply_symm_apply] at hfix'
  rw [← hfix'] at h
  linarith

end DSTopCellShell
