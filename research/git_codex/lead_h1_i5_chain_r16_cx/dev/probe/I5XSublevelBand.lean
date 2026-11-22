import I5XRegularSublevel

noncomputable section
set_option autoImplicit false

open Set Metric Function Filter Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.I5X

/-- Compactness of an upper sublevel prevents critical values from tending to
zero from above. -/
theorem exists_regular_upper_band (f : Disk 2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hK : IsCompact {x | f x ≤ 1 / 2})
    (hr : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧ IsCompact {x | f x ≤ d} ∧
      ∀ x, f x ∈ Icc 0 d → fderiv ℝ f x ≠ 0 := by
  let bad : Set (Disk 2) := {x | fderiv ℝ f x = 0} ∩ {x | f x ≤ 1 / 2}
  have hb : IsClosed bad := (isClosed_singleton.preimage (hf.continuous_fderiv (by simp))).inter
    (isClosed_le hf.continuous continuous_const)
  have hbC : IsCompact bad := hK.of_isClosed_subset hb inter_subset_right
  have hzero : (0 : ℝ) ∈ (f '' bad)ᶜ := by
    rintro ⟨x, hx, h⟩
    exact hr x h hx.1
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp
    ((hbC.image hf.continuous).isClosed.isOpen_compl.mem_nhds hzero)
  let d : ℝ := min (ε / 2) (1 / 2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdK : d ≤ 1 / 2 := min_le_right _ _
  refine ⟨d, hd, hdK, hK.of_isClosed_subset (isClosed_le hf.continuous continuous_const)
    (fun x hx => (show f x ≤ d from hx).trans hdK), ?_⟩
  intro x hx hcrit
  have hball : f x ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hx.1]
    exact hx.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  exact hεsub hball ⟨x, ⟨hcrit, hx.2.trans hdK⟩, rfl⟩

/-- The Riesz dual of the derivative is smooth and pairs positively with it
wherever the scalar derivative is nonzero. -/
theorem exists_smooth_field_positive_derivative (f : Disk 2 → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ∃ Y : Disk 2 → Disk 2, ContDiff ℝ ∞ Y ∧
      ∀ x, fderiv ℝ f x ≠ 0 → 0 < fderiv ℝ f x (Y x) := by
  let L : StrongDual ℝ (Disk 2) ≃ₗᵢ[ℝ] Disk 2 :=
    (InnerProductSpace.toDual ℝ (Disk 2)).symm
  let Y : Disk 2 → Disk 2 := fun x => L (fderiv ℝ f x)
  have hY : ContDiff ℝ ∞ Y :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hf.fderiv_right (by simp))
  refine ⟨Y, hY, ?_⟩
  intro x hx
  have hg : Y x ≠ 0 := by
    intro h
    exact hx (L.injective (h.trans L.map_zero.symm))
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
  exact real_inner_self_pos.mpr hg

end Poincare4D.H1.Handle.I5X
