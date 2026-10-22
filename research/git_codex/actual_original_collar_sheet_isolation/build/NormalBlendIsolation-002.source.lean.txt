import CollarIsolationTarget
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
namespace Poincare4D.ActualOriginalCollarSheetIsolation

/-- A genuine uniform neighborhood zero-set theorem for the nonlinear normal
join. The convex coefficient may vary arbitrarily throughout [0,1]. -/
theorem normal_blend_zero_iff_eventually
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {nu : V} (hf : HasDerivAt f nu 0) (hf0 : f 0 = 0) (hn : nu ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ theta ∈ Icc (0:ℝ) 1,
      (1-theta) • f s + theta • (s • nu) = 0 ↔ s = 0 := by
  have hp : 0 < ‖nu‖ := norm_pos_iff.mpr hn
  have hs : ∀ᶠ s : ℝ in 𝓝[≠] 0, slope f 0 s ∈ ball nu ‖nu‖ :=
    hf.tendsto_slope (isOpen_ball.mem_nhds (mem_ball_self hp))
  have hs' : ∀ᶠ s : ℝ in 𝓝 0, s ≠ 0 → slope f 0 s ∈ ball nu ‖nu‖ := by
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (eventually_nhdsWithin_iff.mp hs)
  filter_upwards [hs'] with s hs theta ht
  constructor
  · intro hzero
    by_contra hne
    have hc : (1-theta) • slope f 0 s + theta • nu ∈ ball nu ‖nu‖ :=
      (convex_ball nu ‖nu‖) (hs hne) (mem_ball_self hp)
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have he : s⁻¹ • ((1-theta) • f s + theta • (s • nu)) =
        (1-theta) • slope f 0 s + theta • nu := by
      simp only [slope_def_module, hf0, sub_zero, smul_add, smul_smul]
      congr 1 <;> congr 1 <;> field_simp <;> ring
    rw [hzero, smul_zero] at he
    rw [←he] at hc
    simpa only [mem_ball, dist_zero_left, lt_self_iff_false] using hc
  · rintro rfl
    simp [hf0]

theorem normal_curve_zero_iff_eventually
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {nu : V} (hf : HasDerivAt f nu 0) (hf0 : f 0 = 0) (hn : nu ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, f s = 0 ↔ s = 0 := by
  filter_upwards [normal_blend_zero_iff_eventually hf hf0 hn] with s hs
  simpa using hs 0 (by norm_num)

end Poincare4D.ActualOriginalCollarSheetIsolation
