import A9XOrdinaryProfile5
import A9XClosedPort5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Metric
namespace Poincare4D.A9X
open Thm51Rows34.R2 (FourSpace)
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkPorts (Label center)

theorem joinLongitudinal_bounds (b : Bool) (u : unitInterval) {s P : ℝ}
    (hs : |s| ≤ joinBandWidth b) (hP₀ : 0 ≤ P) (hP₁ : P ≤ joinBandWidth b) :
    (7/32 : ℝ) ≤ joinLongitudinal (joinGeneratorWidth b) u.val s P ∧
      joinLongitudinal (joinGeneratorWidth b) u.val s P ≤ 1/3 := by
  have hw := joinGeneratorWidth_pos b
  have hb := joinBandWidth_bounds b
  have hu := u.property.1
  have hu' := u.property.2
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  have hlin : |s-P| ≤ 2*joinBandWidth b := abs_le.mpr ⟨by linarith,by linarith⟩
  have ha : 0 ≤ (2-u.val)*(2*joinGeneratorWidth b) :=
    mul_nonneg (by linarith) (by positivity)
  have hwa : (2-u.val)*(2*joinGeneratorWidth b) ≤ 4*joinGeneratorWidth b := by
    nlinarith [mul_nonneg hu hw.le]
  have hB : ((2-u.val)*(2*joinGeneratorWidth b))*(2*joinBandWidth b) ≤ 1/32 := by
    have he := mul_le_mul_of_nonneg_right hwa (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb.1.le)
    nlinarith [hb.2.2]
  have e₁ := mul_le_mul_of_nonneg_left (abs_le.mp hlin).1 ha
  have e₂ := mul_le_mul_of_nonneg_left (abs_le.mp hlin).2 ha
  have hpos : 0 ≤ 6*portRadius*P - 12*portRadius*P^2 := by
    have h : 0 ≤ P*(1-2*P) := mul_nonneg hP₀ (by linarith [hb.2.1])
    norm_num [portRadius] at *
    nlinarith
  have hterms : 6*portRadius*P ≤ 6*portRadius*(1/256) := by
    have h := hP₁.trans hb.2.1
    norm_num [portRadius] at *
    linarith
  unfold joinLongitudinal
  norm_num [portRadius] at *
  constructor <;> nlinarith [sq_nonneg P]

theorem joinHorizontal_bound {P : ℝ} (h₀ : 0 ≤ P) (h₁ : P ≤ 1/256) :
    |joinHorizontal P| ≤ 1/128 := by
  have hnon : 0 ≤ P^2*(24-32*P) := mul_nonneg (sq_nonneg P) (by linarith)
  have hs : P^2 ≤ (1/256 : ℝ)^2 := by
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  have hp : 0 ≤ P^3 := pow_nonneg h₀ _
  unfold joinHorizontal
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

theorem ordinaryJoinRaw_normal {n : ℕ} (a : Label n) (b : Bool) (m t s : ℝ) :
    (ordinaryJoinRaw a b m t s).2 = (t*normalRadius) • Complex.I := rfl

theorem ordinaryJoinRaw_im {n : ℕ} (a : Label n) (b : Bool) (m t s : ℝ) :
    (ordinaryJoinRaw a b m t s).1.im =
      joinLongitudinal (joinGeneratorWidth b) t s (joinHingeMove b m t s) := by
  simp [ordinaryJoinRaw,FiniteKinkPorts.center,Complex.add_im]

theorem ordinaryJoinRaw_closedPort {n : ℕ} (a : Label n) (b : Bool) (m u : unitInterval)
    {s : ℝ} (hs : |s| ≤ joinBandWidth b) :
    ordinaryJoinRaw a b m.val u.val s ∈ closedPortSource a := by
  let P := joinHingeMove b m.val u.val s
  let Y := joinLongitudinal (joinGeneratorWidth b) u.val s P
  let X : ℝ := if a.2 then joinHorizontal P else -joinHorizontal P
  have hP := joinHingeMove_bounds b m u hs
  have hY : 7/32 ≤ Y ∧ Y ≤ 1/3 := joinLongitudinal_bounds b u hs hP.1 hP.2
  have hX : |X| ≤ 1/128 := by
    have h := joinHorizontal_bound hP.1 (hP.2.trans (joinBandWidth_bounds b).2.1)
    dsimp [X]
    split <;> simpa only [abs_neg] using h
  change dist (center a + (X : ℂ) + Y • Complex.I) (center a) ≤ 3/8 ∧
    ‖(u.val*normalRadius) • Complex.I‖ ≤ normalRadius
  constructor
  · rw [dist_eq_norm,add_assoc,add_sub_cancel_left]
    have h := norm_add_le (X : ℂ) (Y • Complex.I)
    rw [Complex.norm_real,Real.norm_eq_abs,norm_smul,Complex.norm_I,mul_one,
      Real.norm_of_nonneg (by linarith [hY.1])] at h
    linarith [hY.2]
  · rw [norm_smul,Complex.norm_I,mul_one,Real.norm_of_nonneg
      (mul_nonneg u.property.1 (by norm_num [normalRadius]))]
    exact mul_le_of_le_one_left (by norm_num [normalRadius]) u.property.2

theorem ordinaryJoinRaw_base_dist {n : ℕ} (a : Label n) (b : Bool) (m u : unitInterval)
    {s : ℝ} (hs : |s| ≤ joinBandWidth b) :
    (7/32 : ℝ) ≤ dist (ordinaryJoinRaw a b m.val u.val s).1 (center a) := by
  have hP := joinHingeMove_bounds b m u hs
  have hY := (joinLongitudinal_bounds b u hs hP.1 hP.2).1
  let z := (ordinaryJoinRaw a b m.val u.val s).1
  have h := Complex.abs_im_le_norm (z-center a)
  have hc : (center a).im = 0 := by simp [FiniteKinkPorts.center]
  rw [Complex.sub_im,hc,sub_zero,ordinaryJoinRaw_im] at h
  rw [dist_eq_norm]
  exact hY.trans ((le_abs_self _).trans h)

end Poincare4D.A9X
