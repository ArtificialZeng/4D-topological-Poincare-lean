import PCJIntegration2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

def pcjConeY2 (j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) : ℝ :=
  2 * jSide j * (q.1.re - jTau j) / regDepth lam (-q.1.im) q.2

def pcjDepthT2 (lam : ℝ → ℝ) (q : ℂ × ℂ) : ℝ :=
  (-q.1.im) / regDepth lam (-q.1.im) q.2

def pcjCutoffT2 (j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) : ℝ :=
  1 - jCut η (q.1.re - jTau j) * (1 - pcjDepthT2 lam q)

/-- Active cutoff/cone overlap forces W>=eta; no lower bound on D is assumed. -/
theorem pcj_active_width2 {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}
    (hp : IsProfile lam δ L κ) (hη : 0 < η) {q : ℂ × ℂ}
    (hq : q ∈ jBoxR2 j δ ρ η) (hd : stD (pcjConeY2 j lam q) ≠ 0)
    (hφ : jCut η (q.1.re - jTau j) ≠ 1) : η ≤ regDepth lam (-q.1.im) q.2 := by
  have hW := pcj_regDepth_pos hp hq
  have hy := stD_support hd
  have hx : η / 2 < |q.1.re - jTau j| := by
    by_contra h
    exact hφ (pcj_jCut_core hη (not_lt.mp h))
  have hsX : 0 ≤ jSide j * (q.1.re - jTau j) := by
    have h := (le_div_iff₀ hW).mp hy.1
    nlinarith
  have habs : |q.1.re - jTau j| = jSide j * (q.1.re - jTau j) := by
    have he : |q.1.re - jTau j| = |jSide j * (q.1.re - jTau j)| := by
      rw [abs_mul, abs_jSide, one_mul]
    rw [he, abs_of_nonneg hsX]
  have hupper : 2 * jSide j * (q.1.re - jTau j) ≤ regDepth lam (-q.1.im) q.2 :=
    (div_le_one hW).mp hy.2
  rw [habs] at hx
  nlinarith

/-- Uniform ratio gap in the active overlap. -/
theorem pcj_active_ratio_gap2 {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}
    (hp : IsProfile lam δ L κ) (hη : 0 < η) {q : ℂ × ℂ}
    (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)
    (hd : stD (pcjConeY2 j lam q) ≠ 0) (hφ : jCut η (q.1.re - jTau j) ≠ 1) :
    0 ≤ pcjCutoffT2 j lam η q - pcjDepthT2 lam q ∧
      pcjCutoffT2 j lam η q - pcjDepthT2 lam q ≤ κ / η := by
  have hW := pcj_regDepth_pos hp hq
  have hηW := pcj_active_width2 hp hη hq hd hφ
  have ht := pcj_depth_ratio hp hq hi
  have hφ0 : 0 ≤ jCut η (q.1.re - jTau j) := Real.smoothTransition.nonneg _
  have hφ1 : jCut η (q.1.re - jTau j) ≤ 1 := Real.smoothTransition.le_one _
  have hU := pcj_regDepth_le hp (-q.1.im) q.2
  rw [abs_of_nonneg (neg_nonneg.mpr hi)] at hU
  have hk := pcj_kappa_nonneg hp
  have hgap : 1 - pcjDepthT2 lam q ≤ κ / η := by
    have he : 1 - pcjDepthT2 lam q =
        (regDepth lam (-q.1.im) q.2 - -q.1.im) / regDepth lam (-q.1.im) q.2 := by
      dsimp [pcjDepthT2]
      field_simp
    rw [he]
    apply (div_le_div_iff₀ hW hη).2
    calc
      _ ≤ κ * η := mul_le_mul_of_nonneg_right (by linarith : regDepth lam (-q.1.im) q.2 - -q.1.im ≤ κ) hη.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hηW hk
  have he : pcjCutoffT2 j lam η q - pcjDepthT2 lam q =
      (1 - jCut η (q.1.re - jTau j)) * (1 - pcjDepthT2 lam q) := by
    unfold pcjCutoffT2
    ring
  rw [he]
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hφ1) (sub_nonneg.mpr ht.2)
  · exact (mul_le_of_le_one_left (sub_nonneg.mpr ht.2) (by linarith)).trans hgap

/-- The cutoff/depth mismatch is small uniformly on the WHOLE parent box. -/
theorem pcj_strip_mismatch2 {a A : ℝ} (ha : 1 / 2 ≤ a) (hA : a ≤ A)
    {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} (hp : IsProfile lam δ L κ)
    (hη : 0 < η) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0) :
    |(pcjCutoffT2 j lam η q - pcjDepthT2 lam q) * pcjConeY2 j lam q *
      (1 + (a - 3 / 2) * pcjConeY2 j lam q / 2) * stD (pcjConeY2 j lam q)| ≤
      (κ / η) * (A + 2) * jB := by
  have hk := pcj_kappa_nonneg hp
  have hAB : 0 < A + 2 := by linarith
  have hBn := jB_nonneg
  by_cases hd : stD (pcjConeY2 j lam q) = 0
  · simp only [hd, mul_zero, abs_zero]
    positivity
  by_cases hφ : jCut η (q.1.re - jTau j) = 1
  · have he : pcjCutoffT2 j lam η q - pcjDepthT2 lam q = 0 := by
      unfold pcjCutoffT2
      rw [hφ]
      ring
    rw [he]
    simp only [zero_mul, abs_zero]
    positivity
  have hg := pcj_active_ratio_gap2 hp hη hq hi hd hφ
  have hgap := hg.2
  have hy := stD_support hd
  have hy0 := hy.1
  have hy1 := hy.2
  have hs := stD_nonneg (pcjConeY2 j lam q)
  have hsB := stD_le_jB (pcjConeY2 j lam q)
  have hk0 : 0 ≤ 1 + (a - 3 / 2) * pcjConeY2 j lam q / 2 := by nlinarith
  have hk1 : 1 + (a - 3 / 2) * pcjConeY2 j lam q / 2 ≤ A + 2 := by
    rcases le_total a (3 / 2) with h | h <;> nlinarith
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hg.1 hy0) hk0) hs)]
  calc
    _ ≤ ((κ / η) * 1) * (A + 2) * jB := by gcongr
    _ = _ := by ring

end Poincare4D.ParentCollarLead
