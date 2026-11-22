import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Filter Topology
open scoped ContDiff

namespace Poincare4D.B2S

/-- Compact support disjoint from an open fixed set can meet its closure.
Even smooth agreement off the compact set does not force a germ on that closure. -/
theorem compact_fixed_open_germ_counterexample :
    ∃ (K N : Set ℝ) (g : ℝ → ℝ), IsCompact K ∧ IsOpen N ∧ N ⊆ Kᶜ ∧
      (0 : ℝ) ∈ K ∩ closure N ∧ ContDiff ℝ ∞ g ∧
      EqOn g (fun _ => 0) Kᶜ ∧ ¬ g =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
  let g : ℝ → ℝ := fun x => expNegInvGlue x * expNegInvGlue (1 - x)
  refine ⟨Icc 0 1, Iio 0, g, isCompact_Icc, isOpen_Iio,
    fun x hx hk => (not_lt_of_ge hk.1) hx, ?_, ?_, ?_, ?_⟩
  · rw [closure_Iio]
    exact ⟨⟨le_rfl, zero_le_one⟩, mem_Iic.mpr le_rfl⟩
  · exact expNegInvGlue.contDiff.mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  · intro x hx
    by_cases hx0 : x ≤ 0
    · simp [g, expNegInvGlue.zero_of_nonpos hx0]
    · have hx1 : 1 < x := lt_of_not_ge fun h => hx ⟨(le_of_not_ge hx0), h⟩
      simp [g, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx1.le)]
  · intro he
    have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hq : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    obtain ⟨t, ht, ht', hz⟩ := (hp.and (hq.and (he.filter_mono nhdsWithin_le_nhds))).exists
    exact (mul_pos (expNegInvGlue.pos_of_pos ht)
      (expNegInvGlue.pos_of_pos (sub_pos.mpr ht'))).ne' hz

end Poincare4D.B2S
