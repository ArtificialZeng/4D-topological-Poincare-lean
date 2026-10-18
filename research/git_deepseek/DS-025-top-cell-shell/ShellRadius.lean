import DerivedChartNormBridge
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
open Set Metric Classical

namespace DSTopCellShell

abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compactness of the trace inside the open `V` gives a shell radius: the closed model shell
`{a ≤ ‖·‖ ≤ 1}` is mapped into `V`. -/
theorem exists_shell_radius {c : E4 → E} (hc : Continuous c) {V : Set E} (hV : IsOpen V)
    (hsphere : c '' sphere (0 : E4) 1 ⊆ V) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ a : ℝ, ρ < a ∧ a < 1 ∧ ∀ x : E4, a ≤ ‖x‖ → ‖x‖ ≤ 1 → c x ∈ V := by
  have hK : IsOpen (c ⁻¹' V) := hV.preimage hc
  have hsub : sphere (0 : E4) 1 ⊆ c ⁻¹' V := fun y hy => hsphere ⟨y, hy, rfl⟩
  obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := (isCompact_sphere (0 : E4) 1).exists_cthickening_subset_open hK hsub
  set δ := min δ₀ (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδle : δ ≤ δ₀ := min_le_left _ _
  have hδ12 : δ ≤ 1 / 2 := min_le_right _ _
  have hsub' : cthickening δ (sphere (0 : E4) 1) ⊆ c ⁻¹' V :=
    subset_trans (cthickening_mono hδle _) hδ₀sub
  refine ⟨max (1 - δ / 2) ((ρ + 1) / 2), ?_, ?_, ?_⟩
  · have : ρ < (ρ + 1) / 2 := by linarith
    exact lt_of_lt_of_le this (le_max_right _ _)
  · have h1 : 1 - δ / 2 < 1 := by linarith
    have h2 : (ρ + 1) / 2 < 1 := by linarith
    exact max_lt h1 h2
  · intro x hax hx1
    have ha : 1 - δ / 2 ≤ ‖x‖ := le_trans (le_max_left _ _) hax
    have hnorm : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_pos_iff.mp hnorm
    have hsphere_mem : (‖x‖⁻¹ : ℝ) • x ∈ sphere (0 : E4) 1 := by
      rw [mem_sphere_iff_norm, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    have hdist : dist x ((‖x‖⁻¹ : ℝ) • x) ≤ δ := by
      have hsub : x - (‖x‖⁻¹ : ℝ) • x = (1 - ‖x‖⁻¹) • x := by
        nth_rewrite 1 [← one_smul ℝ x]
        rw [← sub_smul]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (by
          have h1 : 1 ≤ ‖x‖⁻¹ := by
            rw [← one_div]
            simpa using one_div_le_one_div_of_le hnorm hx1
          linarith)]
      have haa : ‖x‖ * ‖x‖⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hnorm)
      nlinarith [haa, hnorm, hx1]
    have : x ∈ cthickening δ (sphere (0 : E4) 1) := by
      rw [mem_cthickening_iff]
      refine le_trans (infEDist_le_edist_of_mem hsphere_mem) ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hdist
    exact hsub' this

end DSTopCellShell
