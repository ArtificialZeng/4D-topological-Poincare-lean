import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace Poincare4D.ActualFiniteCriticalValueSeparation

/-- A genuine sufficiently-small positive perturbation can avoid any finite
set of forbidden output values. The actual neighborhood is an input fact,
not a preselected successful epsilon. -/
theorem exists_small_shift_avoiding {Q : ℝ → Prop} (hQ : ∀ᶠ ε in 𝓝 (0 : ℝ), Q ε)
    (v : ℝ) {B : Set ℝ} (hB : B.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ Q ε ∧ v + ε ∉ B := by
  classical
  obtain ⟨δ, hδ, hδQ⟩ := Metric.mem_nhds_iff.mp hQ
  let bad : Set ℝ := (fun y : ℝ => y - v) '' B
  have hbad : bad.Finite := hB.image _
  obtain ⟨ε, hε, hεbad⟩ : ∃ ε ∈ Ioo (0 : ℝ) δ, ε ∉ bad := by
    by_contra! hn
    exact (Set.Ioo_infinite hδ).not_finite (hbad.subset hn)
  refine ⟨ε, hε.1, hδQ ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε.1]
    exact hε.2
  · intro hmem
    exact hεbad ⟨v + ε, hmem, by ring⟩

end Poincare4D.ActualFiniteCriticalValueSeparation
