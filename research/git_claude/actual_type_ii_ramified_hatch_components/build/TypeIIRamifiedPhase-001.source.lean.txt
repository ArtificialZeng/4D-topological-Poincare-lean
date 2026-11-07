import TypeIIRamifiedHatchTarget
import TypeIIHatchMeridian

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS: the full actual phase, its lift and budget

`ramifiedPhase_holds : originalRamifiedPhaseTarget`.

* **The product.** The unclamped `childPhase` is `innerPhaseExtension` at `u = 4 v` (`phase_unclamped`). Its other-port
  factor is literally the private `unitMap`, `‖D‖⁻¹ • D`, with `D = innerBase k u − blockCenter ℓ =
  4 (k − ℓ) + (7/8) v = 4 (k − ℓ) · d_ℓ`. The real unit `4 (k − ℓ) / |4 (k − ℓ)|` disappears under the even exponent.
* **The lift.** On `Re d_ℓ > 0`, `arctan (Im d_ℓ / Re d_ℓ) = arg d_ℓ` (`Complex.tan_arg`,
  `Complex.abs_arg_lt_pi_div_two_iff`, `Real.arctan_tan`), and `‖d‖⁻¹ • d = exp (i arg d)`.
* **The budget.** `|arctan t| ≤ |t|`, `|Im d_ℓ| ≤ λ b` and `Re d_ℓ ≥ 1 − λ b`, with `λ = 7 / (32 |k − ℓ|)` and
  `b = 17/64`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedHatch

open Set Metric Topology Complex
open Poincare4D.CassonDesignRealization.ArbitraryFinite (phaseExponent innerPhaseExtension)
open Poincare4D.ActualDesignOpenCharts (angleH childPhase)

variable {n : ℕ}

theorem one_le_abs_sub {k ℓ : Fin n} (hℓ : ℓ ≠ k) : 1 ≤ |(k.val : ℝ) - (ℓ.val : ℝ)| := by
  have hne : (k.val : ℤ) ≠ (ℓ.val : ℤ) := fun h => hℓ (Fin.ext (by exact_mod_cast h.symm))
  have h1 : (1 : ℤ) ≤ |(k.val : ℤ) - (ℓ.val : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne)
  have h2 : |(k.val : ℝ) - (ℓ.val : ℝ)| = ((|(k.val : ℤ) - (ℓ.val : ℤ)| : ℤ) : ℝ) := by
    push_cast; rfl
  rw [h2]
  exact_mod_cast h1

theorem dFac_re {k ℓ : Fin n} (v : ℂ) :
    (dFac k ℓ v).re = 1 + 7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ))) * v.re := by
  unfold dFac
  rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]

theorem dFac_im {k ℓ : Fin n} (v : ℂ) :
    (dFac k ℓ v).im = 7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ))) * v.im := by
  unfold dFac
  rw [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add]

theorem abs_coef {k ℓ : Fin n} (_hℓ : ℓ ≠ k) :
    |7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ)))| = 7 / (32 * |(k.val : ℝ) - (ℓ.val : ℝ)|) := by
  rw [abs_div, abs_mul]
  norm_num

theorem abs_coef_le {k ℓ : Fin n} (hℓ : ℓ ≠ k) : |7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ)))| ≤ 7 / 32 := by
  rw [abs_coef hℓ]
  have h1 := one_le_abs_sub hℓ
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `|coef · x| ≤ coef_abs · ‖v‖` for a real part or imaginary part `x`. -/
theorem abs_coef_mul_le {k ℓ : Fin n} {x : ℝ} {v : ℂ} (hx : |x| ≤ ‖v‖) :
    |7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ))) * x| ≤ |7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ)))| * ‖v‖ := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem factor_bounds {k ℓ : Fin n} (hℓ : ℓ ≠ k) {v : ℂ} (hv : ‖v‖ ≤ 2) :
    9 / 4 ≤ ‖((4 * ((k.val : ℝ) - (ℓ.val : ℝ)) : ℝ) : ℂ) + (7 / 8 : ℝ) • v‖ ∧ 9 / 16 ≤ (dFac k ℓ v).re := by
  have h1 := one_le_abs_sub hℓ
  constructor
  · have hle := norm_sub_le (((4 * ((k.val : ℝ) - (ℓ.val : ℝ)) : ℝ) : ℂ) + (7 / 8 : ℝ) • v) ((7 / 8 : ℝ) • v)
    rw [add_sub_cancel_right] at hle
    have e1 : ‖(((4 * ((k.val : ℝ) - (ℓ.val : ℝ)) : ℝ) : ℂ))‖ = 4 * |(k.val : ℝ) - (ℓ.val : ℝ)| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]; norm_num
    have e2 : ‖(7 / 8 : ℝ) • v‖ = 7 / 8 * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8)]
    rw [e1, e2] at hle
    nlinarith
  · rw [dFac_re]
    have hc := abs_coef_le hℓ
    have hre := abs_coef_mul_le (k := k) (ℓ := ℓ) (Complex.abs_re_le_norm v)
    have := (abs_le.1 hre).1
    nlinarith [abs_nonneg (7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ))))]

theorem dFac_re_pos {k ℓ : Fin n} (hℓ : ℓ ≠ k) {v : ℂ} (hv : ‖v‖ ≤ 2) : 0 < (dFac k ℓ v).re := by
  have := (factor_bounds hℓ hv).2
  linarith

/-! ### The product -/

theorem unit_eq {k ℓ : Fin n} (hℓ : ℓ ≠ k) (v : ℂ) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧
      ((‖((4 * ((k.val : ℝ) - (ℓ.val : ℝ)) : ℝ) : ℂ) + (7 / 8 : ℝ) • v‖⁻¹ : ℝ) •
          (((4 * ((k.val : ℝ) - (ℓ.val : ℝ)) : ℝ) : ℂ) + (7 / 8 : ℝ) • v)) =
        (ε : ℂ) * ((‖dFac k ℓ v‖⁻¹ : ℝ) • dFac k ℓ v) := by
  have hk : ((k.val : ℝ) - (ℓ.val : ℝ)) ≠ 0 := by
    intro h0
    have := one_le_abs_sub hℓ
    rw [h0, abs_zero] at this
    linarith
  set r : ℝ := 4 * ((k.val : ℝ) - (ℓ.val : ℝ)) with hr
  have hr0 : r ≠ 0 := mul_ne_zero four_ne_zero hk
  have hrc : r * (7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ)))) = 7 / 8 := by
    rw [hr]; field_simp; ring
  have hD : ((r : ℝ) : ℂ) + (7 / 8 : ℝ) • v = (r : ℂ) * dFac k ℓ v := by
    unfold dFac
    rw [mul_add, mul_one, ← mul_assoc, ← Complex.ofReal_mul, hrc, Complex.real_smul]
  refine ⟨r / |r|, ?_, ?_⟩
  · rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hr0)]
  · rw [hD, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_inv, Complex.real_smul, Complex.real_smul]
    push_cast
    field_simp

theorem even_zpow (b : Bool) {ε : ℝ} (hε : ε ^ 2 = 1) (w : ℂ) :
    ((ε : ℂ) * w) ^ phaseExponent b = w ^ phaseExponent b := by
  have hε' : ((ε : ℂ)) ^ 2 = 1 := by exact_mod_cast hε
  cases b
  · show ((ε : ℂ) * w) ^ (2 : ℤ) = w ^ (2 : ℤ)
    rw [zpow_ofNat, zpow_ofNat, mul_pow, hε', one_mul]
  · show ((ε : ℂ) * w) ^ (-2 : ℤ) = w ^ (-2 : ℤ)
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, mul_pow, hε', one_mul]

theorem phase_product (sign : Fin n → Bool) (k : Fin n) {v : ℂ} (hv : ‖v‖ ≤ 2) :
    ((childPhase sign k v : Circle) : ℂ) =
      ∏ ℓ : Fin n, if ℓ = k then (1 : ℂ) else ((‖dFac k ℓ v‖⁻¹ : ℝ) • dFac k ℓ v) ^ phaseExponent (sign ℓ) := by
  have hu : (4 : ℝ) • v ∈ closedBall (0 : ℂ) (Poincare4D.FiniteKinkPorts.outerRadius 1) := by
    rw [mem_closedBall_zero_iff, norm_smul]
    unfold Poincare4D.FiniteKinkPorts.outerRadius
    norm_num
    linarith
  rw [Poincare4D.ActualTypeIIHatchMeridian.phase_unclamped sign k v ⟨_, hu⟩ rfl]
  unfold innerPhaseExtension
  have hcoe : ∀ (f : Fin n → Circle), ((∏ i, f i : Circle) : ℂ) = ∏ i, (f i : ℂ) := fun f =>
    map_prod Circle.coeHom f Finset.univ
  rw [ContinuousMap.coe_prod, Finset.prod_apply, hcoe]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  by_cases hℓ : ℓ = k
  · subst hℓ
    simp
  · simp only [hℓ, ↓reduceDIte, ↓reduceIte]
    rw [ContinuousMap.zpow_apply, Circle.coe_zpow]
    obtain ⟨ε, hε, heq⟩ := unit_eq hℓ v
    rw [← even_zpow (sign ℓ) hε (((‖dFac k ℓ v‖⁻¹ : ℝ) • dFac k ℓ v)), ← heq]
    congr 1
    show ((‖(Poincare4D.FiniteKinkGeneratorTubes.blockCenter k + (7 / 32 : ℝ) • ((4 : ℝ) • v)) -
        Poincare4D.FiniteKinkGeneratorTubes.blockCenter ℓ‖⁻¹ : ℝ) •
        ((Poincare4D.FiniteKinkGeneratorTubes.blockCenter k + (7 / 32 : ℝ) • ((4 : ℝ) • v)) -
          Poincare4D.FiniteKinkGeneratorTubes.blockCenter ℓ)) = _
    have hD : (Poincare4D.FiniteKinkGeneratorTubes.blockCenter k + (7 / 32 : ℝ) • ((4 : ℝ) • v)) -
        Poincare4D.FiniteKinkGeneratorTubes.blockCenter ℓ =
        ((4 * ((k.val : ℝ) - (ℓ.val : ℝ)) : ℝ) : ℂ) + (7 / 8 : ℝ) • v := by
      unfold Poincare4D.FiniteKinkGeneratorTubes.blockCenter
      rw [smul_smul]
      push_cast
      ring_nf
    rw [hD]

/-! ### The lift -/

theorem exp_arctan_ratio {d : ℂ} (hd : 0 < d.re) :
    Complex.exp ((Real.arctan (d.im / d.re) : ℂ) * Complex.I) = ((‖d‖⁻¹ : ℝ) • d) := by
  have hd0 : d ≠ 0 := fun h => by rw [h, Complex.zero_re] at hd; exact lt_irrefl 0 hd
  have harg : Real.arctan (d.im / d.re) = Complex.arg d := by
    have hlt : |Complex.arg d| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hd)
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    rw [← Complex.tan_arg, Real.arctan_tan h1 h2]
  rw [harg]
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
  have h := Complex.norm_mul_exp_arg_mul_I d
  rw [Complex.real_smul]
  calc Complex.exp ((Complex.arg d : ℂ) * Complex.I)
      = ((‖d‖⁻¹ : ℝ) : ℂ) * ((‖d‖ : ℂ) * Complex.exp ((Complex.arg d : ℂ) * Complex.I)) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hn, Complex.ofReal_one, one_mul]
    _ = _ := by rw [h]

theorem phaseLift_zero (sign : Fin n → Bool) (k : Fin n) : phaseLift sign k 0 = 0 := by
  unfold phaseLift
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  split_ifs
  · rfl
  · simp [dFac]

theorem continuousOn_phaseLift (sign : Fin n → Bool) (k : Fin n) :
    ContinuousOn (phaseLift sign k) (closedBall (0 : ℂ) 2) := by
  unfold phaseLift
  refine continuousOn_finsetSum _ fun ℓ _ => ?_
  by_cases hℓ : ℓ = k
  · simp only [hℓ, ↓reduceIte]
    exact continuousOn_const
  · simp only [hℓ, ↓reduceIte]
    refine continuousOn_const.mul (Real.continuous_arctan.comp_continuousOn ?_)
    have hc : Continuous fun v : ℂ => dFac k ℓ v := by
      unfold dFac; fun_prop
    refine (Complex.continuous_im.comp hc).continuousOn.div (Complex.continuous_re.comp hc).continuousOn ?_
    intro v hv
    exact (dFac_re_pos hℓ (mem_closedBall_zero_iff.1 hv)).ne'

theorem angleH_phaseLift (sign : Fin n → Bool) (k : Fin n) {v : ℂ} (hv : ‖v‖ ≤ 2) :
    angleH ((phaseLift sign k v : ℝ) : Real.Angle) = childPhase sign k v := by
  apply Circle.ext
  rw [phase_product sign k hv, Poincare4D.ActualDesignOpenCharts.angleH_apply, Real.Angle.toCircle_coe,
    Circle.coe_exp]
  unfold phaseLift
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  by_cases hℓ : ℓ = k
  · simp [hℓ]
  · simp only [hℓ, ↓reduceIte]
    push_cast
    rw [mul_assoc, Complex.exp_int_mul, exp_arctan_ratio (dFac_re_pos hℓ hv)]

/-! ### The budget -/

theorem abs_arctan_le (t : ℝ) : |Real.arctan t| ≤ |t| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (Real.arctan_nonneg.2 ht)]
    rcases ht.eq_or_lt with h0 | hpos
    · rw [← h0, Real.arctan_zero]
    · have h1 := Real.arctan_pos.2 hpos
      have h2 := Real.arctan_lt_pi_div_two t
      have := Real.lt_tan h1 h2
      rw [Real.tan_arctan] at this
      exact this.le
  · have hn : 0 < -t := neg_pos.2 ht
    rw [abs_of_neg ht, abs_of_neg (Real.arctan_lt_zero.2 ht)]
    have h1 := Real.arctan_pos.2 hn
    have h2 := Real.arctan_lt_pi_div_two (-t)
    have := Real.lt_tan h1 h2
    rw [Real.tan_arctan, Real.arctan_neg] at this
    linarith

theorem budget_den_pos {k ℓ : Fin n} (hℓ : ℓ ≠ k) : 0 < 2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119 := by
  have := one_le_abs_sub hℓ
  linarith

theorem budget_term_le {k ℓ : Fin n} (hℓ : ℓ ≠ k) :
    238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119) ≤ 238 / 1929 := by
  have := one_le_abs_sub hℓ
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  linarith

theorem term_le {k ℓ : Fin n} (hℓ : ℓ ≠ k) (b : Bool) {v : ℂ} (hv : ‖v‖ ≤ 17 / 64) :
    |((phaseExponent b : ℤ) : ℝ) * Real.arctan ((dFac k ℓ v).im / (dFac k ℓ v).re)| ≤
      238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119) := by
  set x := |(k.val : ℝ) - (ℓ.val : ℝ)| with hx
  have hx1 : 1 ≤ x := one_le_abs_sub hℓ
  set lam := 7 / (32 * x) with hlam
  have hlamabs : |7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ)))| = lam := abs_coef hℓ
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 7 / 32 := by rw [hlam, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hvn := norm_nonneg v
  -- |Im d| ≤ lam b and Re d ≥ 1 − lam b
  have him : |(dFac k ℓ v).im| ≤ lam * (17 / 64) := by
    rw [dFac_im, abs_mul, hlamabs]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm v).trans hv) hlam0.le
  have hre : 1 - lam * (17 / 64) ≤ (dFac k ℓ v).re := by
    rw [dFac_re]
    have := abs_le.1 (abs_coef_mul_le (k := k) (ℓ := ℓ) (Complex.abs_re_le_norm v))
    rw [hlamabs] at this
    nlinarith
  have hpos : 0 < 1 - lam * (17 / 64) := by nlinarith
  have hexp : |((phaseExponent b : ℤ) : ℝ)| = 2 := by
    cases b <;> simp [phaseExponent]
  rw [abs_mul, hexp]
  have ht : |(dFac k ℓ v).im / (dFac k ℓ v).re| ≤ lam * (17 / 64) / (1 - lam * (17 / 64)) := by
    rw [abs_div, abs_of_pos (hpos.trans_le hre)]
    exact div_le_div₀ (by positivity) him hpos hre
  have hfin : 2 * (lam * (17 / 64) / (1 - lam * (17 / 64))) = 238 / (2048 * x - 119) := by
    rw [hlam]
    have : 2048 * x - 119 ≠ 0 := by nlinarith
    have hx0 : x ≠ 0 := by positivity
    field_simp
    ring
  calc 2 * |Real.arctan ((dFac k ℓ v).im / (dFac k ℓ v).re)|
      ≤ 2 * |(dFac k ℓ v).im / (dFac k ℓ v).re| := by linarith [abs_arctan_le ((dFac k ℓ v).im / (dFac k ℓ v).re)]
    _ ≤ 2 * (lam * (17 / 64) / (1 - lam * (17 / 64))) := by linarith
    _ = _ := hfin

theorem phaseLift_le (sign : Fin n → Bool) (k : Fin n) {v : ℂ} (hv : ‖v‖ ≤ 17 / 64) :
    |phaseLift sign k v| ≤ phaseBudget k := by
  unfold phaseLift phaseBudget
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  by_cases hℓ : ℓ = k
  · simp [hℓ]
  · simp only [hℓ, ↓reduceIte]
    exact term_le hℓ (sign ℓ) hv

theorem budget_small (k : Fin n) (hn : n ≤ 9) : phaseBudget k ≤ 8 * (238 / 1929) ∧ phaseBudget k < 1 := by
  have hle : phaseBudget k ≤ ∑ ℓ : Fin n, if ℓ = k then (0 : ℝ) else 238 / 1929 := by
    unfold phaseBudget
    refine Finset.sum_le_sum fun ℓ _ => ?_
    by_cases hℓ : ℓ = k
    · simp [hℓ]
    · simp only [hℓ, ↓reduceIte]
      exact budget_term_le hℓ
  have hsum : (∑ ℓ : Fin n, if ℓ = k then (0 : ℝ) else 238 / 1929) = ((n : ℝ) - 1) * (238 / 1929) := by
    have : ∀ ℓ : Fin n, (if ℓ = k then (0 : ℝ) else 238 / 1929) = 238 / 1929 - (if k = ℓ then 238 / 1929 else 0) := by
      intro ℓ
      by_cases hℓ : ℓ = k
      · subst hℓ; simp
      · simp [hℓ, Ne.symm hℓ]
    rw [Finset.sum_congr rfl fun ℓ _ => this ℓ, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq]
    simp
    ring
  have hn' : (n : ℝ) ≤ 9 := by exact_mod_cast hn
  have h8 : ((n : ℝ) - 1) * (238 / 1929) ≤ 8 * (238 / 1929) := by nlinarith
  refine ⟨hle.trans (hsum ▸ h8), ?_⟩
  linarith [hle.trans (hsum ▸ h8), show (8 : ℝ) * (238 / 1929) < 1 by norm_num]

/-- **The full actual phase, its real lift and its budget** (frozen `originalRamifiedPhaseTarget`). -/
theorem ramifiedPhase_holds : originalRamifiedPhaseTarget := fun _ sign k =>
  ⟨fun _ hℓ _ hv => factor_bounds hℓ hv, fun _ hv => phase_product sign k hv, continuousOn_phaseLift sign k,
    phaseLift_zero sign k, fun _ hv => angleH_phaseLift sign k hv, fun _ hℓ => ⟨budget_den_pos hℓ, budget_term_le hℓ⟩,
    fun _ hv => phaseLift_le sign k hv, fun hn => budget_small k hn⟩

end Poincare4D.ActualTypeIIRamifiedHatch
