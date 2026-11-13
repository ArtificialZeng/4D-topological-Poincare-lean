import PCollStatementsR2
import RevPCProfile

/-! Positive profile scaling and simultaneous numerical bounds for A2. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2

/-- Increasing only the permitted Lipschitz constant preserves a profile. -/
theorem profile_mono {lam : ℝ → ℝ} {δ L L' κ : ℝ}
    (hp : IsProfile lam δ L κ) (hL : L ≤ L') : IsProfile lam δ L' κ := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2⟩
  intro s t
  exact (hp.2.2.2.1 s t).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))

/-- Positive multiplication rescales both quantitative bounds. -/
theorem profile_scale {lam : ℝ → ℝ} {δ L κ a : ℝ}
    (hp : IsProfile lam δ L κ) (ha : 0 < a) :
    IsProfile (fun s => a * lam s) δ (a * L) (a * κ) := by
  refine ⟨contDiff_const.mul hp.1, ?_, ?_, ?_, ?_⟩
  · intro s hs
    change a * lam s = 0
    rw [hp.2.1 s hs, mul_zero]
  · intro s hs
    exact mul_pos ha (hp.2.2.1 s hs)
  · intro s t
    calc
      |a * lam s - a * lam t| = a * |lam s - lam t| := by
        rw [← mul_sub, abs_mul, abs_of_pos ha]
      _ ≤ a * (L * |s - t|) := mul_le_mul_of_nonneg_left (hp.2.2.2.1 s t) ha.le
      _ = (a * L) * |s - t| := by ring
  · intro s
    exact mul_le_mul_of_nonneg_left (hp.2.2.2.2 s) ha.le

/-- The accepted profile supplier can meet any positive Lipschitz bound. -/
theorem exists_profile_small (δ L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ lam : ℝ → ℝ, IsProfile lam δ L κ := by
  obtain ⟨f, hf⟩ := RevPC.exists_profile δ κ hκ
  let a : ℝ := min 1 (4 * L)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haL : a ≤ 4 * L := min_le_right _ _
  have hs := profile_scale hf ha
  refine ⟨fun s => a * f s, hs.1, hs.2.1, hs.2.2.1, ?_, ?_⟩
  · intro s t
    have hm : a * (1 / 4) ≤ L := by linarith
    exact (hs.2.2.2.1 s t).trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
  · intro s
    exact (hs.2.2.2.2 s).trans (by nlinarith)

/-- Scalar data with room for both cone containment and the reviewer's strict ratio. -/
theorem exists_small_data (δ η c ε₀ : ℝ) (hδ : 0 < δ) (hδ16 : δ < 1 / 16)
    (hη : 0 < η) (hc : 0 < c) (hε₀ : 0 < ε₀) :
    ∃ (ε κ L : ℝ) (lam : ℝ → ℝ),
      0 < ε ∧ ε ≤ ε₀ ∧ ε < δ ∧ δ + ε ≤ 1 / 16 ∧
      0 < κ ∧ 0 < L ∧ L ≤ 1 / 4 ∧ L ≤ c ∧ κ ≤ c * η ∧
      κ / η < 1 / 8 ∧ ε + κ ≤ η ∧ IsProfile lam δ L κ := by
  let κ : ℝ := min (c * η / 2) (η / 32)
  let L : ℝ := min (1 / 4) (c / 2)
  let b : ℝ := min ε₀ (min δ (min (1 / 16 - δ) (η / 2)))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hL : 0 < L := lt_min (by norm_num) (by positivity)
  have hb : 0 < b := lt_min hε₀ (lt_min hδ (lt_min (by linarith) (by positivity)))
  have hb0 : b ≤ ε₀ := min_le_left _ _
  have hbδ : b ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hb16 : b ≤ 1 / 16 - δ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbη : b ≤ η / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκc : κ ≤ c * η / 2 := min_le_left _ _
  have hκη : κ ≤ η / 32 := min_le_right _ _
  have hL4 : L ≤ 1 / 4 := min_le_left _ _
  have hLc : L ≤ c / 2 := min_le_right _ _
  obtain ⟨lam, hlam⟩ := exists_profile_small δ L κ hL hκ
  refine ⟨b / 2, κ, L, lam, by positivity, by linarith, by linarith,
    by linarith, hκ, hL, hL4, by linarith, by nlinarith, ?_, by linarith, hlam⟩
  rw [div_lt_iff₀ hη]
  linarith

end PCA2
end Poincare4D.ParentCollarLead
