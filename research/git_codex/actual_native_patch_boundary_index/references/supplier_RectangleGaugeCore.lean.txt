import RectangleGaugeTarget
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical
namespace Poincare4D.RectangleRadialExcision

theorem rectangleGaugeTarget_holds : rectangleGaugeTarget := by
  intro τ hτ0 hτ1
  have h1τ : (0 : ℝ) < 1 - τ := by linarith
  have hpos : ∀ z : Circle, 0 < gauge τ z := by
    intro z
    by_contra h
    have hle : gauge τ z ≤ 0 := not_lt.mp h
    have hA : (z : ℂ).re / (1 - τ) ≤ gauge τ z :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hB : -((z : ℂ).re) / τ ≤ gauge τ z :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hC : (4 / 7 : ℝ) * (z : ℂ).im ≤ gauge τ z :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hD : -4 * (z : ℂ).im ≤ gauge τ z :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hxle : (z : ℂ).re ≤ 0 := by
      have := (div_le_iff₀ h1τ).mp (le_trans hA hle)
      simpa using this
    have hxge : 0 ≤ (z : ℂ).re := by
      have := (div_le_iff₀ hτ0).mp (le_trans hB hle)
      nlinarith
    have hyle : (z : ℂ).im ≤ 0 := by
      nlinarith [le_trans hC hle]
    have hyge : 0 ≤ (z : ℂ).im := by
      nlinarith [le_trans hD hle]
    have hx : (z : ℂ).re = 0 := le_antisymm hxle hxge
    have hy : (z : ℂ).im = 0 := le_antisymm hyle hyge
    have hz : (z : ℂ) = 0 := by
      apply Complex.ext
      · simpa using hx
      · simpa using hy
    exact (Circle.coe_ne_zero z) hz
  have hcont : Continuous (fun z : Circle => gauge τ z) := by
    have hx : Continuous (fun z : Circle => (z : ℂ).re) :=
      Complex.continuous_re.comp continuous_subtype_val
    have hy : Continuous (fun z : Circle => (z : ℂ).im) :=
      Complex.continuous_im.comp continuous_subtype_val
    have hA : Continuous (fun z : Circle => (z : ℂ).re / (1 - τ)) :=
      hx.div_const (1 - τ)
    have hB : Continuous (fun z : Circle => -((z : ℂ).re) / τ) :=
      hx.neg.div_const τ
    have hC : Continuous (fun z : Circle => (4 / 7 : ℝ) * (z : ℂ).im) :=
      hy.const_mul (4 / 7)
    have hD : Continuous (fun z : Circle => -4 * (z : ℂ).im) :=
      hy.const_mul (-4)
    simpa [gauge] using (hA.max hB).max (hC.max hD)
  have hrad : Continuous (radius τ) := by
    change Continuous (fun z : Circle => (gauge τ z)⁻¹)
    exact hcont.inv₀ (fun z => ne_of_gt (hpos z))
  refine ⟨hpos, hrad, ?_⟩
  intro z s
  by_cases hs : 0 ≤ s
  · have hprem : (0 ≤ s → center τ + (s : ℂ) * (z : ℂ) ∈ rectangle) ↔
        center τ + (s : ℂ) * (z : ℂ) ∈ rectangle :=
      ⟨fun h => h hs, fun h _ => h⟩
    rw [hprem]
    have hgeom : center τ + (s : ℂ) * (z : ℂ) ∈ rectangle ↔
        0 ≤ τ + s * (z : ℂ).re ∧ τ + s * (z : ℂ).re ≤ 1 ∧
        0 ≤ 1 / 4 + s * (z : ℂ).im ∧ 1 / 4 + s * (z : ℂ).im ≤ 2 := by
      simp [rectangle, center, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
    rw [hgeom]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · simp only [zero_mul, add_zero]
      constructor
      · intro _; norm_num
      · intro _
        exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
    · constructor
      · intro hmem
        have hsx : s * (z : ℂ).re ≤ 1 - τ := by linarith [hmem.2.1]
        have hnegx : -s * (z : ℂ).re ≤ τ := by linarith [hmem.1]
        have hsy : s * (z : ℂ).im ≤ 7 / 4 := by linarith [hmem.2.2.2]
        have hnegy : -s * (z : ℂ).im ≤ 1 / 4 := by linarith [hmem.2.2.1]
        have hA : (z : ℂ).re / (1 - τ) ≤ 1 / s := by
          rw [le_div_iff₀ hs']
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ h1τ).mpr (by nlinarith)
        have hB : -((z : ℂ).re) / τ ≤ 1 / s := by
          rw [le_div_iff₀ hs']
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ hτ0).mpr (by nlinarith)
        have hC : (4 / 7 : ℝ) * (z : ℂ).im ≤ 1 / s := by
          rw [le_div_iff₀ hs']
          nlinarith
        have hD : -4 * (z : ℂ).im ≤ 1 / s := by
          rw [le_div_iff₀ hs']
          nlinarith
        have hg : gauge τ z ≤ 1 / s := by
          simp only [gauge]
          rw [max_le_iff]
          constructor
          · rw [max_le_iff]
            exact ⟨hA, hB⟩
          · rw [max_le_iff]
            exact ⟨hC, hD⟩
        have := (le_div_iff₀ hs').mp hg
        nlinarith
      · intro hsg
        have h1g : (z : ℂ).re / (1 - τ) ≤ gauge τ z :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        have h2g : -((z : ℂ).re) / τ ≤ gauge τ z :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        have h3g : (4 / 7 : ℝ) * (z : ℂ).im ≤ gauge τ z :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have h4g : -4 * (z : ℂ).im ≤ gauge τ z :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have hA : s * ((z : ℂ).re / (1 - τ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left h1g (le_of_lt hs')
          linarith
        have hB : s * (-((z : ℂ).re) / τ) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left h2g (le_of_lt hs')
          linarith
        have hC : s * ((4 / 7 : ℝ) * (z : ℂ).im) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left h3g (le_of_lt hs')
          linarith
        have hD : s * (-4 * (z : ℂ).im) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left h4g (le_of_lt hs')
          linarith
        have hsx : s * (z : ℂ).re ≤ 1 - τ := by
          have h' : (s * (z : ℂ).re) / (1 - τ) ≤ 1 := by
            rw [← mul_div_assoc']
            exact hA
          have := (div_le_iff₀ h1τ).mp h'
          simpa using this
        have hnegx : -s * (z : ℂ).re ≤ τ := by
          have h' : (s * (-((z : ℂ).re))) / τ ≤ 1 := by
            rw [← mul_div_assoc']
            exact hB
          have := (div_le_iff₀ hτ0).mp h'
          nlinarith
        have hsy : s * (z : ℂ).im ≤ 7 / 4 := by nlinarith
        have hnegy : -s * (z : ℂ).im ≤ 1 / 4 := by nlinarith
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hlt : s < 0 := not_le.mp hs
    constructor
    · intro _
      have hmul : s * gauge τ z < 0 := mul_neg_of_neg_of_pos hlt (hpos z)
      linarith
    · intro _ hnonneg
      exfalso
      linarith

end Poincare4D.RectangleRadialExcision
