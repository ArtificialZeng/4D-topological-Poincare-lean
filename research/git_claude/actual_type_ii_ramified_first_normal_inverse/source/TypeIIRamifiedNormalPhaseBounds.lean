import TypeIIRamifiedFirstNormalTarget
import TypeIIRamifiedComponents
import TypeIISecondPortFirst
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE: the actual phase estimates on the signed first disk

For `ℓ ≠ k`, write `c_ℓ = 7 / (32 (k − ℓ))` and `B_ℓ = 238 / (2048 |k − ℓ| − 119)`.

* `|c_ℓ| ≤ 2 B_ℓ` (`14336 d − 833 ≤ 15232 d`).
* **The quotient.** On `‖v‖ ≤ 17/64`, `Re d_ℓ ≥ 15/16` and `|Im d_ℓ′| < 1/16`, so `Im d / Re d` is `2|c_ℓ|`-Lipschitz.
  `arctan` is 1-Lipschitz (`lipschitzWith_of_nnnorm_deriv_le`, `deriv_arctan`), and `|e_ℓ| = 2`. Hence `phaseLift`
  is `8 phaseBudget`-Lipschitz.
* **The signed disk.** `v = C_m (±lq + wtr ξ)` has `‖v‖ ≤ 33/128` and `|Im v| ≤ 1/128`, since `lq` is real. So
  `|phaseLift| ≤ phaseBudget / 30` by `|arctan t| ≤ |t|`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedFirstNormal

open Set Metric Topology
open Poincare4D.CassonDesignRealization.ArbitraryFinite (phaseExponent)
open Poincare4D.BingShrinking.Whitehead (wtr wtr_pos lq)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf norm_conjIf)
open Poincare4D.ActualTypeIIRamifiedHatch (phaseLift phaseBudget dFac dFac_re dFac_im abs_coef abs_coef_le
  one_le_abs_sub budget_den_pos abs_arctan_le norm_W)
open Poincare4D.ActualTypeIIComponentDescendant (compW)

variable {n : ℕ}

theorem coef_le_two_budget {k ℓ : Fin n} (hℓ : ℓ ≠ k) :
    |7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ)))| ≤ 2 * (238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119)) := by
  rw [abs_coef hℓ]
  have h1 := one_le_abs_sub hℓ
  have hd := budget_den_pos hℓ
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hd]
  nlinarith

/-- `arctan` is 1-Lipschitz. -/
theorem arctan_lip (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have hL : LipschitzWith 1 Real.arctan := lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan (fun t => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.deriv_arctan, NNReal.coe_one, Real.norm_eq_abs]
    show |1 / (1 + t ^ 2)| ≤ 1
    have hp : 0 < 1 + t ^ 2 := by positivity
    rw [abs_of_pos (by positivity), div_le_one hp]
    nlinarith [sq_nonneg t])
  have := hL.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
  exact this

/-- The quotient `c Im v / (1 + c Re v)` is `2|c|`-Lipschitz on `‖v‖ ≤ 17/64`, for `|c| ≤ 7/32`. -/
theorem ratio_lip {c : ℝ} (hc : |c| ≤ 7 / 32) {v v' : ℂ} (hv : ‖v‖ ≤ 17 / 64) (hv' : ‖v'‖ ≤ 17 / 64) :
    |c * v.im / (1 + c * v.re) - c * v'.im / (1 + c * v'.re)| ≤ 2 * |c| * ‖v - v'‖ := by
  have hre : ∀ x : ℂ, ‖x‖ ≤ 17 / 64 → 15 / 16 ≤ 1 + c * x.re := by
    intro x hx
    have h1 : |c * x.re| ≤ 7 / 32 * (17 / 64) := by
      rw [abs_mul]; exact mul_le_mul hc ((Complex.abs_re_le_norm x).trans hx) (abs_nonneg _) (by norm_num)
    have := (abs_le.1 h1).1
    linarith
  have hr := hre v hv
  have hr' := hre v' hv'
  have hr0 : 0 < 1 + c * v.re := by linarith
  have hr0' : 0 < 1 + c * v'.re := by linarith
  have hi' : |c * v'.im| ≤ 1 / 16 := by
    rw [abs_mul]
    calc |c| * |v'.im| ≤ 7 / 32 * (17 / 64) :=
          mul_le_mul hc ((Complex.abs_im_le_norm v').trans hv') (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 16 := by norm_num
  set δ := |c| * ‖v - v'‖ with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hdi : |c * v.im - c * v'.im| ≤ δ := by
    rw [← mul_sub, abs_mul, ← Complex.sub_im]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)
  have hdr : |(1 + c * v'.re) - (1 + c * v.re)| ≤ δ := by
    rw [show (1 + c * v'.re) - (1 + c * v.re) = -(c * (v - v').re) by rw [Complex.sub_re]; ring, abs_neg,
      abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have e : c * v.im / (1 + c * v.re) - c * v'.im / (1 + c * v'.re) =
      (c * v.im - c * v'.im) / (1 + c * v.re) +
        c * v'.im * ((1 + c * v'.re) - (1 + c * v.re)) / ((1 + c * v.re) * (1 + c * v'.re)) := by
    field_simp
    ring
  rw [e]
  have t1 : |(c * v.im - c * v'.im) / (1 + c * v.re)| ≤ δ * (16 / 15) := by
    rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
    nlinarith
  have hnum : |c * v'.im| * |(1 + c * v'.re) - (1 + c * v.re)| ≤ 1 / 16 * δ :=
    mul_le_mul hi' hdr (abs_nonneg _) (by norm_num)
  have hden : (15 / 16 : ℝ) ^ 2 ≤ (1 + c * v.re) * (1 + c * v'.re) := by nlinarith
  have t2 : |c * v'.im * ((1 + c * v'.re) - (1 + c * v.re)) / ((1 + c * v.re) * (1 + c * v'.re))| ≤
      1 / 16 * δ * (16 / 15) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hr0 hr0'), div_le_iff₀ (mul_pos hr0 hr0')]
    nlinarith
  have hsum := (abs_add_le _ _).trans (add_le_add t1 t2)
  have hfin : δ * (16 / 15) + 1 / 16 * δ * (16 / 15) ^ 2 ≤ 2 * |c| * ‖v - v'‖ := by
    rw [mul_assoc 2, ← hδdef]; nlinarith
  exact hsum.trans hfin

/-- One phase term is `8 B_ℓ`-Lipschitz on `‖v‖ ≤ 17/64`. -/
theorem term_lip {k ℓ : Fin n} (hℓ : ℓ ≠ k) (b : Bool) {v v' : ℂ} (hv : ‖v‖ ≤ 17 / 64) (hv' : ‖v'‖ ≤ 17 / 64) :
    |((phaseExponent b : ℤ) : ℝ) * Real.arctan ((dFac k ℓ v).im / (dFac k ℓ v).re) -
      ((phaseExponent b : ℤ) : ℝ) * Real.arctan ((dFac k ℓ v').im / (dFac k ℓ v').re)| ≤
      8 * (238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119)) * ‖v - v'‖ := by
  have hexp : |((phaseExponent b : ℤ) : ℝ)| = 2 := by cases b <;> simp [phaseExponent]
  have hc := abs_coef_le hℓ
  have h2B := coef_le_two_budget hℓ
  rw [← mul_sub, abs_mul, hexp, dFac_re, dFac_im, dFac_re, dFac_im]
  set c := 7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ))) with hcdef
  have h1 := arctan_lip (c * v.im / (1 + c * v.re)) (c * v'.im / (1 + c * v'.re))
  have h2 := ratio_lip hc hv hv'
  have h3 : 2 * |c| * ‖v - v'‖ ≤ 2 * (2 * (238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119))) * ‖v - v'‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

/-- One phase term is at most `B_ℓ / 30` on the signed disk. -/
theorem term_small {k ℓ : Fin n} (hℓ : ℓ ≠ k) (b : Bool) {v : ℂ} (hv : ‖v‖ ≤ 17 / 64) (hi : |v.im| ≤ 1 / 128) :
    |((phaseExponent b : ℤ) : ℝ) * Real.arctan ((dFac k ℓ v).im / (dFac k ℓ v).re)| ≤
      (238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119)) / 30 := by
  have hexp : |((phaseExponent b : ℤ) : ℝ)| = 2 := by cases b <;> simp [phaseExponent]
  have hc := abs_coef_le hℓ
  have h2B := coef_le_two_budget hℓ
  rw [abs_mul, hexp, dFac_re, dFac_im]
  set c := 7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ))) with hcdef
  have hre : 15 / 16 ≤ 1 + c * v.re := by
    have h1 : |c * v.re| ≤ 7 / 32 * (17 / 64) := by
      rw [abs_mul]; exact mul_le_mul hc ((Complex.abs_re_le_norm v).trans hv) (abs_nonneg _) (by norm_num)
    have := (abs_le.1 h1).1
    linarith
  have hr0 : 0 < 1 + c * v.re := by linarith
  have hq : |c * v.im / (1 + c * v.re)| ≤ |c| / 120 := by
    rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0, abs_mul]
    nlinarith [abs_nonneg c, abs_nonneg v.im]
  have h1 := abs_arctan_le (c * v.im / (1 + c * v.re))
  linarith

/-- **The actual phase is at most `phaseBudget / 30`** on the signed disk. -/
theorem phaseLift_small (sign : Fin n → Bool) (k : Fin n) {v : ℂ} (hv : ‖v‖ ≤ 17 / 64) (hi : |v.im| ≤ 1 / 128) :
    |phaseLift sign k v| ≤ phaseBudget k / 30 := by
  unfold phaseLift phaseBudget
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  by_cases hℓ : ℓ = k
  · simp [hℓ]
  · simp only [hℓ, ↓reduceIte]
    exact term_small hℓ (sign ℓ) hv hi

/-- **The actual phase is `8 phaseBudget`-Lipschitz** on `‖v‖ ≤ 17/64`. -/
theorem phaseLift_lip (sign : Fin n → Bool) (k : Fin n) {v v' : ℂ} (hv : ‖v‖ ≤ 17 / 64) (hv' : ‖v'‖ ≤ 17 / 64) :
    |phaseLift sign k v - phaseLift sign k v'| ≤ 8 * phaseBudget k * ‖v - v'‖ := by
  unfold phaseLift phaseBudget
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  by_cases hℓ : ℓ = k
  · simp [hℓ]
  · simp only [hℓ, ↓reduceIte]
    exact term_lip hℓ (sign ℓ) hv hv'

/-- **The signed affine disk** `v = C_m (±lq + wtr ξ)`: `‖v‖ ≤ 33/128` and `|Im v| ≤ 1/128`. -/
theorem signed_disk (m b : Bool) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 2) :
    ‖conjIf m (compW b ξ)‖ ≤ 33 / 128 ∧ |(conjIf m (compW b ξ)).im| ≤ 1 / 128 := by
  refine ⟨by rw [norm_conjIf]; exact norm_W b hξ, ?_⟩
  have him : (compW b ξ).im = wtr * ξ.im := by
    unfold compW
    cases b <;> simp [lq, Complex.mul_im]
  have hc : |(conjIf m (compW b ξ)).im| = |(compW b ξ).im| := by
    cases m <;> simp [conjIf]
  rw [hc, him, abs_mul, abs_of_pos wtr_pos]
  have := (Complex.abs_im_le_norm ξ).trans hξ
  unfold wtr
  linarith

end Poincare4D.ActualTypeIIRamifiedFirstNormal
