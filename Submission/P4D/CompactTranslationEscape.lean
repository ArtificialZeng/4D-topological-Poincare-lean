import Submission.P4D.Port436
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set

namespace LashofVerticalDisplacement

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A compact set can be translated beyond another compact set along any
nonzero direction. No finite-dimensionality or completeness is needed. -/
theorem exists_positive_translation_avoiding
    (C D : Set F) (hC : IsCompact C) (hD : IsCompact D)
    (v : F) (hv : v ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ C, y + d • v ∉ D := by
  obtain ⟨R,hR,hRC⟩ := hC.isBounded.exists_pos_norm_le
  obtain ⟨S,hS,hSD⟩ := hD.isBounded.exists_pos_norm_le
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let d : ℝ := (R + S + 1) / ‖v‖
  have hd : 0 < d := div_pos (by linarith) hn
  have hdn : ‖d • v‖ = R + S + 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    exact div_mul_cancel₀ _ (ne_of_gt hn)
  refine ⟨d,hd,?_⟩
  intro y hy hmem
  have hb := norm_sub_le (y + d • v) y
  have he : (y + d • v) - y = d • v := by abel
  rw [he,hdn] at hb
  have hyb := hRC y hy
  have hdb := hSD (y + d • v) hmem
  linarith

end LashofVerticalDisplacement
