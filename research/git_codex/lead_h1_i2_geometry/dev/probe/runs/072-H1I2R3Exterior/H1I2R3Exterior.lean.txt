import Mathlib.Analysis.Normed.Module.Connected
noncomputable section
open Set Function Topology Metric
namespace Poincare4D.H1.Handle.H1I2
universe u
/-- A closed exterior is a continuous radial image of the punctured space. -/
theorem pathConnected_exterior {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : 1 < Module.rank ℝ E) {r : ℝ} (hr : 0 < r) :
    IsPathConnected {x : E | r ≤ ‖x‖} := by
  let f : E → E := fun x => (max r ‖x‖ * ‖x‖⁻¹) • x
  have hf : ContinuousOn f ({0}ᶜ : Set E) := by
    intro x hx
    have hn : ‖x‖ ≠ 0 := by simpa using hx
    have hcx : ContinuousAt f x :=
      ((continuousAt_const.max continuousAt_id.norm).mul
        (continuousAt_id.norm.inv₀ hn)).smul continuousAt_id
    exact hcx.continuousWithinAt
  have hnorm (x : E) (hx : x ≠ 0) : ‖f x‖ = max r ‖x‖ := by
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hnon : 0 ≤ max r ‖x‖ * ‖x‖⁻¹ :=
      mul_nonneg (le_trans (norm_nonneg x) (le_max_right r ‖x‖)) (inv_nonneg.mpr (norm_nonneg x))
    dsimp [f]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hnon,mul_assoc,inv_mul_cancel₀ hn,mul_one]
  have he : f '' ({0}ᶜ : Set E) = {x : E | r ≤ ‖x‖} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change r ≤ ‖f y‖
      rw [hnorm y (by simpa using hy)]
      exact le_max_left _ _
    · intro hx
      have hn : ‖x‖ ≠ 0 := ne_of_gt (hr.trans_le hx)
      refine ⟨x, by simpa using norm_ne_zero_iff.mp hn, ?_⟩
      dsimp [f]
      rw [max_eq_right hx,mul_inv_cancel₀ hn,one_smul]
  rw [← he]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hd 0).image' hf
end Poincare4D.H1.Handle.H1I2
