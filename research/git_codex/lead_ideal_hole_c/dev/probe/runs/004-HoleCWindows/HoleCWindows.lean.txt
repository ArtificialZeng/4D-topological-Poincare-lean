import HoleCharts

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set

variable {a₀ a₁ a₂ a₃ : ℝ}

@[simp] theorem plFun_neg_one : plFun a₀ a₁ a₂ a₃ (-1) = a₀ := by
  rw [plFun_of_low (by norm_num)]
  ring

@[simp] theorem plFun_neg_half : plFun a₀ a₁ a₂ a₃ (-(1 / 2)) = a₁ := by
  rw [plFun_of_mid le_rfl (by norm_num)]
  ring

@[simp] theorem plFun_half : plFun a₀ a₁ a₂ a₃ (1 / 2) = a₂ := by
  rw [plFun_of_mid (by norm_num) le_rfl]
  ring

@[simp] theorem plFun_one : plFun a₀ a₁ a₂ a₃ 1 = a₃ := by
  rw [plFun_of_high (by norm_num)]
  ring

/-- Any closed interval is transported exactly by the increasing level map. -/
theorem plFun_mem_Icc_iff (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (u v t : ℝ) :
    plFun a₀ a₁ a₂ a₃ t ∈ Icc (plFun a₀ a₁ a₂ a₃ u) (plFun a₀ a₁ a₂ a₃ v) ↔ t ∈ Icc u v := by
  exact and_congr (plFun_strictMono h01 h12 h23).le_iff_le (plFun_strictMono h01 h12 h23).le_iff_le

theorem plFun_mem_low_iff (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (t : ℝ) :
    plFun a₀ a₁ a₂ a₃ t ∈ Icc a₀ a₁ ↔ t ∈ Icc (-1) (-(1 / 2)) := by
  simpa only [plFun_neg_one, plFun_neg_half] using plFun_mem_Icc_iff h01 h12 h23 (-1) (-(1 / 2)) t

theorem plFun_mem_mid_iff (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (t : ℝ) :
    plFun a₀ a₁ a₂ a₃ t ∈ Icc a₁ a₂ ↔ |t| ≤ 1 / 2 := by
  simpa only [plFun_neg_half, plFun_half, mem_Icc, ← abs_le] using
    plFun_mem_Icc_iff h01 h12 h23 (-(1 / 2)) (1 / 2) t

theorem plFun_mem_high_iff (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (t : ℝ) :
    plFun a₀ a₁ a₂ a₃ t ∈ Icc a₂ a₃ ↔ t ∈ Icc (1 / 2) 1 := by
  simpa only [plFun_half, plFun_one] using plFun_mem_Icc_iff h01 h12 h23 (1 / 2) 1 t

theorem plFun_mem_full_iff (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (t : ℝ) :
    plFun a₀ a₁ a₂ a₃ t ∈ Icc a₀ a₃ ↔ |t| ≤ 1 := by
  simpa only [plFun_neg_one, plFun_one, mem_Icc, ← abs_le] using
    plFun_mem_Icc_iff h01 h12 h23 (-1) 1 t

/-- Every ratio in the full window has a unique model level in the unit interval. -/
theorem exists_plFun_level (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    {lam : ℝ} (hlam : lam ∈ Icc a₀ a₃) :
    ∃ t : ℝ, |t| ≤ 1 ∧ plFun a₀ a₁ a₂ a₃ t = lam ∧ (|t| ≤ 1 / 2 ↔ lam ∈ Icc a₁ a₂) := by
  obtain ⟨t, ht⟩ := plFun_surjective h01 h12 h23 lam
  refine ⟨t, (plFun_mem_full_iff h01 h12 h23 t).1 (ht.symm ▸ hlam), ht, ?_⟩
  rw [← ht]
  exact (plFun_mem_mid_iff h01 h12 h23 t).symm

/-- The bound on the three slopes controls every pair of levels. -/
theorem plFun_abs_sub_le (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    {L : ℝ} (h1 : a₂ - a₁ ≤ L) (h0 : 2 * (a₁ - a₀) ≤ L)
    (h2 : 2 * (a₃ - a₂) ≤ L) (t t' : ℝ) :
    |plFun a₀ a₁ a₂ a₃ t - plFun a₀ a₁ a₂ a₃ t'| ≤ L * |t - t'| := by
  have hm := (plFun_strictMono h01 h12 h23).monotone
  rcases le_total t t' with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 (hm h)), abs_of_nonpos (sub_nonpos.2 h)]
    have hh := plFun_sub_le h1 h0 h2 h
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.2 (hm h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact plFun_sub_le h1 h0 h2 h

end Poincare4D.IdealDesign
