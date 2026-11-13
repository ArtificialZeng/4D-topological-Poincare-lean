import PCA2Profile
import PCollR2Sanity

/-! Exact cone formulas needed at the piecewise collar interfaces. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas

/-- A profile is nonnegative on the whole real line. -/
theorem profile_nonneg {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hp : IsProfile lam δ L κ) (s : ℝ) : 0 ≤ lam s := by
  by_cases h : s ≤ δ
  · rw [hp.2.1 s h]
  · exact (hp.2.2.1 s (lt_of_not_ge h)).le

/-- The regularized depth is bounded by true depth plus the profile bound. -/
theorem regDepth_le_add {lam : ℝ → ℝ} {δ L κ D : ℝ}
    (hp : IsProfile lam δ L κ) (hD : 0 ≤ D) (ζ : ℂ) :
    regDepth lam D ζ ≤ D + κ := by
  have hn := profile_nonneg hp ‖ζ‖
  have hb := hp.2.2.2.2 ‖ζ‖
  have hk : 0 ≤ κ := hn.trans hb
  unfold regDepth
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · nlinarith

/-- The cutoff is identically one in the central half-box. -/
theorem jCut_inner {η X : ℝ} (hη : 0 < η) (hX : |X| ≤ η / 2) :
    jCut η X = 1 := by
  unfold jCut
  apply Real.smoothTransition.one_of_one_le
  have hq : 2 * |X| / η ≤ 1 := by
    rw [div_le_iff₀ hη]
    linarith
  linarith

/-- Two cutoff scales give the same local map in their common half-box. -/
theorem jLocalR2_same_inner (negative j : Bool) (lam : ℝ → ℝ) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') (q : ℂ × ℂ)
    (hX : |q.1.re - jTau j| ≤ η / 2) (hX' : |q.1.re - jTau j| ≤ η' / 2) :
    jLocalR2 negative j lam η q = jLocalR2 negative j lam η' q := by
  unfold jLocalR2
  rw [jCut_inner hη hX, jCut_inner hη' hX']

/-- This transports the pinned cone, with its actual eta parameter, on the common half-box only. -/
theorem jPolarR2_same_inner (negative j : Bool) (lam : ℝ → ℝ) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') (q : ℂ × ℂ)
    (hX : |q.1.re - jTau j| ≤ η / 2) (hX' : |q.1.re - jTau j| ≤ η' / 2) :
    jPolarR2 negative j lam η q = jPolarR2 negative j lam η' q := by
  unfold jPolarR2
  rw [jLocalR2_same_inner negative j lam hη hη' q hX hX']

/-- The cone is exactly the outside polar formula on the nonlocal side. -/
theorem jPolarR2_outside (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ)
    (hX : jSide j * (q.1.re - jTau j) ≤ 0) :
    jPolarR2 negative j lam η q = jOut negative j q := by
  have hw : jWeightR j lam q = 1 := by
    by_cases hd : 0 < regDepth lam (-q.1.im) q.2
    · simp only [jWeightR, if_pos hd]
      rw [Real.smoothTransition.zero_of_nonpos (by
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
      norm_num
    · simp only [jWeightR, if_neg hd, if_pos hX]
  unfold jPolarR2
  rw [hw, one_smul]
  abel

/-- On the local far side both regularized cone modifications have switched off. -/
theorem jPolarR2_local (negative j : Bool) (lam : ℝ → ℝ) {η : ℝ}
    (hη : 0 < η) (q : ℂ × ℂ)
    (hd : regDepth lam (-q.1.im) q.2 ≤ η)
    (hX : η ≤ jSide j * (q.1.re - jTau j)) :
    jPolarR2 negative j lam η q = jLocalR negative j lam q := by
  have ha : η ≤ |q.1.re - jTau j| := by
    cases j with
    | false =>
      simp only [jSide, Bool.false_eq_true, ↓reduceIte, one_mul] at hX
      exact hX.trans (le_abs_self _)
    | true =>
      simp only [jSide, ↓reduceIte, neg_one_mul] at hX
      exact hX.trans (neg_le_abs _)
  have hw : jWeightR j lam q = 0 := by
    by_cases hp : 0 < regDepth lam (-q.1.im) q.2
    · simp only [jWeightR, if_pos hp]
      have ht : 1 ≤ 2 * jSide j * (q.1.re - jTau j) / regDepth lam (-q.1.im) q.2 := by
        rw [le_div_iff₀ hp]
        nlinarith
      rw [Real.smoothTransition.one_of_one_le ht]
      norm_num
    · have hn : ¬ jSide j * (q.1.re - jTau j) ≤ 0 := by linarith
      simp only [jWeightR, if_neg hp, if_neg hn]
  unfold jPolarR2
  rw [hw, zero_smul, add_zero, jLocalR2_far negative j lam hη q ha]

end PCA2
end Poincare4D.ParentCollarLead
