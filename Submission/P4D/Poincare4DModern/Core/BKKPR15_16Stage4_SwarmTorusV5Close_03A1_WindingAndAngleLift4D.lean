import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Residual4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Obstruction 8 — Module 03A1: Discrete Winding & Angle Lifting
(`BKKPR15_16Stage4_SwarmTorusV5Close_03A1_WindingAndAngleLift4D`)

Self-contained elementary complex winding & continuous angle-lifting engine (minimal imports —
depends only on `SwarmTorusV5Residual4D`):
1. **`v5c_not_nullhomotopic_two_slit_loop`**: 2-slit-plane discrete winding obstruction in `ℂ \ {0}`.
2. **`v5c_angle_lift_diff_const`**: uniqueness up to `2πℤ` of continuous angle lifts on connected sets.
3. **`v5c_exists_param_interval_lift`** & **`v5c_exists_rect_angle_lift`**: continuous real angle
   lifting `exp(i α) = F / ‖F‖` on compact parametrized intervals and rectangles via `Complex.arg`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter BigOperators
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Elementary 2-Slit-Plane Discrete Winding Obstruction in `ℂ \ {0}` -/

section DiscreteWinding

private lemma v5c_exp_arg_mul_I_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.arg z * Complex.I) = z / (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  exact eq_div_of_mul_eq hn (by rw [mul_comm]; exact h)

private lemma v5c_real_arcsin_half_eq : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma v5c_arg_abs_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |Complex.arg z| < Real.pi / 2 := by
  have hsq : z.im ^ 2 < ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_pos_of_pos hz]
  have hn_pos : 0 < ‖z‖ := by
    have := Complex.abs_re_le_norm z; rw [abs_of_pos hz] at this; linarith
  have him_lt : |z.im| < ‖z‖ := by rw [← sq_abs] at hsq; nlinarith [abs_nonneg z.im]
  have hdiv : |z.im / ‖z‖| < 1 := by
    rw [abs_div, abs_of_pos hn_pos, div_lt_one hn_pos]; exact him_lt
  rw [Complex.arg_of_re_nonneg hz.le]
  have h1 := abs_lt.mp hdiv
  exact abs_lt.mpr ⟨by
    calc -(Real.pi / 2) = Real.arcsin (-1) := Real.arcsin_neg_one.symm
      _ < Real.arcsin (z.im / ‖z‖) := Real.arcsin_lt_arcsin le_rfl h1.1 h1.2.le,
    by
    calc Real.arcsin (z.im / ‖z‖) < Real.arcsin 1 := Real.arcsin_lt_arcsin h1.1.le h1.2 le_rfl
      _ = Real.pi / 2 := Real.arcsin_one⟩

private lemma v5c_arg_abs_lt_pi_div_three_of_norm_sub_one_lt {z : ℂ} (hz : ‖z - 1‖ < 1 / 4) :
    |Complex.arg z| < Real.pi / 3 := by
  have hre_sub : |z.re - 1| ≤ ‖z - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
  have him_le : |z.im| ≤ ‖z - 1‖ := by
    simpa [Complex.sub_im, Complex.one_im] using Complex.abs_im_le_norm (z - 1)
  have hre_gt : (3 / 4 : ℝ) < z.re := by linarith [(abs_le.mp hre_sub).1]
  have hre_pos : 0 < z.re := by linarith
  have hn_ge : (3 / 4 : ℝ) < ‖z‖ := lt_of_lt_of_le hre_gt (by
    have h1 := Complex.abs_re_le_norm z; rw [abs_of_pos hre_pos] at h1; exact h1)
  have hdiv_lt : |z.im / ‖z‖| < 1 / 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < ‖z‖), div_lt_iff₀ (by linarith : 0 < ‖z‖)]; linarith
  rw [Complex.arg_of_re_nonneg hre_pos.le]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_lt : Real.arcsin (z.im / ‖z‖) < Real.pi / 3 :=
    calc Real.arcsin (z.im / ‖z‖)
        < Real.arcsin (1 / 2) := Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hdiv_lt).1])
          (abs_lt.mp hdiv_lt).2 (by norm_num)
      _ = Real.pi / 6 := v5c_real_arcsin_half_eq
      _ < Real.pi / 3 := by linarith
  have hsin_gt : -(Real.pi / 3) < Real.arcsin (z.im / ‖z‖) :=
    calc -(Real.pi / 3)
        < -(Real.pi / 6) := by linarith
      _ = Real.arcsin (-(1 / 2)) := by rw [Real.arcsin_neg, v5c_real_arcsin_half_eq]
      _ < Real.arcsin (z.im / ‖z‖) := Real.arcsin_lt_arcsin (by norm_num)
          (abs_lt.mp hdiv_lt).1 (by linarith [(abs_lt.mp hdiv_lt).2])
  exact abs_lt.mpr ⟨hsin_gt, hsin_lt⟩

private lemma v5c_real_eq_of_exp_mul_I_eq {α β : ℝ}
    (hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I))
    (hdiff : |α - β| < 2 * Real.pi) : α = β := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hreal : α - β = (k : ℝ) * (2 * Real.pi) := by
    have hk' := congrArg Complex.im hk; simp [Complex.mul_im, Complex.mul_re] at hk'; linarith
  rw [hreal, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hdiff
  have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast (by simpa [Int.cast_abs] using hk_lt : (|k| : ℝ) < 1))
  subst hk0; simp only [Int.cast_zero, zero_mul] at hreal; linarith

private lemma v5c_arg_cocycle {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : |Complex.arg (b / a)| < Real.pi / 3)
    (hbc : |Complex.arg (c / b)| < Real.pi / 3)
    (hac : |Complex.arg (c / a)| < Real.pi / 3) :
    Complex.arg (b / a) + Complex.arg (c / b) = Complex.arg (c / a) := by
  refine v5c_real_eq_of_exp_mul_I_eq ?_ ?_
  · push_cast
    rw [add_mul, Complex.exp_add, v5c_exp_arg_mul_I_eq_div_norm (div_ne_zero hb ha),
      v5c_exp_arg_mul_I_eq_div_norm (div_ne_zero hc hb),
      v5c_exp_arg_mul_I_eq_div_norm (div_ne_zero hc ha)]
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    have hnb : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
    have hnc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    simp only [norm_div, Complex.ofReal_div]; field_simp [ha, hb, hc, hna, hnb, hnc]
  · have h1 := abs_lt.mp hab; have h2 := abs_lt.mp hbc; have h3 := abs_lt.mp hac
    exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma v5c_arg_div_eq_sub_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.arg (w / z) = Complex.arg w - Complex.arg z := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  symm; refine v5c_real_eq_of_exp_mul_I_eq ?_ ?_
  · push_cast
    rw [sub_mul, Complex.exp_sub, v5c_exp_arg_mul_I_eq_div_norm hw0,
      v5c_exp_arg_mul_I_eq_div_norm hz0, v5c_exp_arg_mul_I_eq_div_norm (div_ne_zero hw0 hz0)]
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
    simp only [norm_div, Complex.ofReal_div]; field_simp [hz0, hw0, hnz, hnw]
  · have h1 := abs_lt.mp (v5c_arg_abs_lt_pi_div_two_of_re_pos hz)
    have h2 := abs_lt.mp (v5c_arg_abs_lt_pi_div_two_of_re_pos hw)
    have h3 := Complex.arg_le_pi (w / z); have h4 := Complex.neg_pi_lt_arg (w / z)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private def v5cArgPlus (z : ℂ) : ℝ := Complex.arg (-z) + Real.pi

private lemma v5c_arg_div_eq_sub_argPlus {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hstep : |Complex.arg (w / z)| < Real.pi / 3)
    (hdiff : |v5cArgPlus w - v5cArgPlus z| < Real.pi / 3) :
    Complex.arg (w / z) = v5cArgPlus w - v5cArgPlus z := by
  symm; refine v5c_real_eq_of_exp_mul_I_eq ?_ ?_
  · have hsub : v5cArgPlus w - v5cArgPlus z = Complex.arg (-w) - Complex.arg (-z) := by
      unfold v5cArgPlus; ring
    rw [hsub]; push_cast
    rw [sub_mul, Complex.exp_sub, v5c_exp_arg_mul_I_eq_div_norm (neg_ne_zero.mpr hw),
      v5c_exp_arg_mul_I_eq_div_norm (neg_ne_zero.mpr hz),
      v5c_exp_arg_mul_I_eq_div_norm (div_ne_zero hw hz)]
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    simp only [norm_neg, norm_div, Complex.ofReal_div]; field_simp [hz, hw, hnz, hnw]
  · have h1 := abs_lt.mp hdiff; have h2 := abs_lt.mp hstep
    exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private def v5cDiscWind (γ : ℝ → ℂ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, Complex.arg (γ (((j + 1 : ℕ) : ℝ) / (N : ℝ)) / γ ((j : ℝ) / (N : ℝ)))

private lemma v5cDiscWind_const (c : ℂ) (hc : c ≠ 0) (N : ℕ) : v5cDiscWind (fun _ => c) N = 0 := by
  unfold v5cDiscWind; simp [div_self hc, Complex.arg_one]

/-- **2-Slit-Plane Winding Obstruction in `ℂ \ {0}` (`v5c_not_nullhomotopic_two_slit_loop`)**:
No continuous null-homotopy `H : [0, 1] × [0, 1] → ℂ \ {0}` can bound a loop `t ↦ H (1, t)` that
maps `[0, 1/2]` into `{re > 0}` and `[1/2, 1]` into `ℂ \ [0, ∞)` with `im(H(1, 0)) < 0 < im(H(1, 1/2))`. -/
theorem v5c_not_nullhomotopic_two_slit_loop
    (H : ℝ × ℝ → ℂ)
    (hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hH_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ≠ 0)
    (hH_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = H (s, 1))
    (hH_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) = H (0, 0))
    (hFirst : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < (H (1, t)).re)
    (hSecond : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ¬ (0 ≤ (H (1, t)).re ∧ (H (1, t)).im = 0))
    (h0_im : (H (1, 0)).im < 0)
    (hHalf_im : 0 < (H (1, 1 / 2)).im) :
    False := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_cpt : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩⟩
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hH_cont.norm
  set δ : ℝ := ‖H p₀‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hH_ne p₀.1 hp₀.1 p₀.2 hp₀.2)
  have hH_norm_ge : ∀ p ∈ S, δ ≤ ‖H p‖ := fun p hp => isMinOn_iff.mp hp₀_min p hp
  have hH_uc : UniformContinuousOn H S := hS_cpt.uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at hH_uc
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := hH_uc (δ / 4) (by positivity)
  have hargP_cont : ContinuousOn (fun t : ℝ => v5cArgPlus (H (1, t))) (Set.Icc (1 / 2 : ℝ) 1) := by
    have hpair : ContinuousOn (fun t : ℝ => ((1 : ℝ), t)) (Set.Icc (1 / 2 : ℝ) 1) :=
      continuousOn_const.prodMk continuousOn_id
    have hγ_cont : ContinuousOn (fun t : ℝ => -H (1, t)) (Set.Icc (1 / 2 : ℝ) 1) :=
      (hH_cont.comp hpair fun t ht =>
        ⟨right_mem_Icc.mpr zero_le_one, ⟨by linarith [ht.1], ht.2⟩⟩).neg
    refine ContinuousOn.add (fun t ht => ?_) continuousOn_const
    have hne_slit : -H (1, t) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases him : (H (1, t)).im = 0
      · left
        have hre_neg : (H (1, t)).re < 0 := lt_of_not_ge fun hge => hSecond t ht ⟨hge, him⟩
        simpa [Complex.neg_re] using neg_pos.mpr hre_neg
      · right; simpa [Complex.neg_im] using neg_ne_zero.mpr him
    exact (Complex.continuousAt_arg hne_slit).comp_continuousWithinAt
      (f := fun s : ℝ => -H (1, s)) (hγ_cont t ht)
  have hargP_uc : UniformContinuousOn (fun t : ℝ => v5cArgPlus (H (1, t))) (Set.Icc (1 / 2 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hargP_cont
  rw [Metric.uniformContinuousOn_iff] at hargP_uc
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := hargP_uc (Real.pi / 3) (by positivity)
  let η : ℝ := min (η₁ / 2) η₂
  have hη_pos : 0 < η := lt_min (by positivity) hη₂_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * η))
  have hM_pos : 0 < M := by
    by_contra h0; have hM0 : M = 0 := by omega
    rw [hM0] at hM; exact not_lt_of_ge (by positivity : (0 : ℝ) ≤ 1 / (2 * η)) (by simpa using hM)
  let N : ℕ := 2 * M
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt_η : 1 / (N : ℝ) < η := by
    have h2 : 1 < (2 * (M : ℝ)) * η := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * η)).mp hM; linarith
    have hNcast : (N : ℝ) = 2 * (M : ℝ) := by push_cast [N]; ring
    rw [div_lt_iff₀ hN_pos, hNcast]; linarith
  have hsmall_arg : ∀ p q : ℝ × ℝ, p ∈ S → q ∈ S →
      |p.1 - q.1| ≤ 1 / (N : ℝ) → |p.2 - q.2| ≤ 1 / (N : ℝ) →
      |Complex.arg (H q / H p)| < Real.pi / 3 := by
    intro p q hp hq h1 h2
    have hdist : dist p q < η₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      have hη1 : 1 / (N : ℝ) < η₁ / 2 := lt_of_lt_of_le hstep_lt_η (min_le_left _ _)
      exact ⟨by rw [Real.dist_eq]; linarith, by rw [Real.dist_eq]; linarith⟩
    have hHdist : ‖H q - H p‖ < δ / 4 := by
      simpa [dist_eq_norm] using hη₁ q hq p hp (by rw [dist_comm]; exact hdist)
    have hp0 : H p ≠ 0 := hH_ne p.1 hp.1 p.2 hp.2
    have hnorm_sub : ‖H q / H p - 1‖ < 1 / 4 := by
      rw [div_sub_one hp0, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hp0)]
      linarith [hH_norm_ge p hp]
    exact v5c_arg_abs_lt_pi_div_three_of_norm_sub_one_lt hnorm_sub
  have hrow_step : ∀ i : ℕ, i < N →
      v5cDiscWind (fun t => H (((i : ℝ) / (N : ℝ)), t)) N =
        v5cDiscWind (fun t => H ((((i + 1 : ℕ) : ℝ) / (N : ℝ)), t)) N := by
    intro i hi
    set s₀ : ℝ := (i : ℝ) / (N : ℝ)
    set s₁ : ℝ := ((i + 1 : ℕ) : ℝ) / (N : ℝ)
    have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hi.le)⟩
    have hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hi)⟩
    have hs_diff : |s₀ - s₁| ≤ 1 / (N : ℝ) := by
      have hsub : s₀ - s₁ = -(1 / (N : ℝ)) := by dsimp only [s₀, s₁]; push_cast; field_simp [hN_pos.ne']; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
    have hcell : ∀ j ∈ Finset.range N,
        Complex.arg (H (s₀, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (s₀, (j : ℝ) / (N : ℝ))) -
        Complex.arg (H (s₁, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (s₁, (j : ℝ) / (N : ℝ))) =
        Complex.arg (H (s₁, (j : ℝ) / (N : ℝ)) / H (s₀, (j : ℝ) / (N : ℝ))) -
        Complex.arg (H (s₁, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (s₀, ((j + 1 : ℕ) : ℝ) / (N : ℝ))) := by
      intro j hj; have hj_lt : j < N := Finset.mem_range.mp hj
      set t₀ : ℝ := (j : ℝ) / (N : ℝ)
      set t₁ : ℝ := ((j + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj_lt.le)⟩
      have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj_lt)⟩
      have ht_diff : |t₀ - t₁| ≤ 1 / (N : ℝ) := by
        have hsub : t₀ - t₁ = -(1 / (N : ℝ)) := by dsimp only [t₀, t₁]; push_cast; field_simp [hN_pos.ne']; ring
        rw [hsub, abs_neg, abs_of_pos (by positivity)]
      have hc1 := v5c_arg_cocycle (hH_ne s₀ hs₀ t₀ ht₀) (hH_ne s₀ hs₀ t₁ ht₁) (hH_ne s₁ hs₁ t₁ ht₁)
        (hsmall_arg (s₀, t₀) (s₀, t₁) ⟨hs₀, ht₀⟩ ⟨hs₀, ht₁⟩ (by simp) ht_diff)
        (hsmall_arg (s₀, t₁) (s₁, t₁) ⟨hs₀, ht₁⟩ ⟨hs₁, ht₁⟩ hs_diff (by simp))
        (hsmall_arg (s₀, t₀) (s₁, t₁) ⟨hs₀, ht₀⟩ ⟨hs₁, ht₁⟩ hs_diff ht_diff)
      have hc2 := v5c_arg_cocycle (hH_ne s₀ hs₀ t₀ ht₀) (hH_ne s₁ hs₁ t₀ ht₀) (hH_ne s₁ hs₁ t₁ ht₁)
        (hsmall_arg (s₀, t₀) (s₁, t₀) ⟨hs₀, ht₀⟩ ⟨hs₁, ht₀⟩ hs_diff (by simp))
        (hsmall_arg (s₁, t₀) (s₁, t₁) ⟨hs₁, ht₀⟩ ⟨hs₁, ht₁⟩ (by simp) ht_diff)
        (hsmall_arg (s₀, t₀) (s₁, t₁) ⟨hs₀, ht₀⟩ ⟨hs₁, ht₁⟩ hs_diff ht_diff)
      linarith
    have hsum : v5cDiscWind (fun t => H (s₀, t)) N - v5cDiscWind (fun t => H (s₁, t)) N = 0 := by
      unfold v5cDiscWind
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hcell, Finset.sum_range_sub']
      simp only [Nat.cast_zero, zero_div, div_self hN_pos.ne', hH_per s₀ hs₀, hH_per s₁ hs₁, sub_self]
    linarith
  have hwind_eq : v5cDiscWind (fun t => H (0, t)) N = v5cDiscWind (fun t => H (1, t)) N := by
    have hind : ∀ k ≤ N, v5cDiscWind (fun t => H (0, t)) N =
        v5cDiscWind (fun t => H ((k : ℝ) / (N : ℝ), t)) N := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih => rw [ih (Nat.le_of_succ_le hk), hrow_step k hk]
    simpa [div_self hN_pos.ne'] using hind N le_rfl
  have hwind_zero : v5cDiscWind (fun t => H (0, t)) N = 0 := by
    have hEq : v5cDiscWind (fun t => H (0, t)) N = v5cDiscWind (fun _ => H (0, 0)) N := by
      unfold v5cDiscWind; refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < N := Finset.mem_range.mp hj
      have ht0 : (j : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj_lt.le)⟩
      have ht1 : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj_lt)⟩
      dsimp only; rw [hH_const _ ht0, hH_const _ ht1]
    rw [hEq, v5cDiscWind_const _ (hH_ne 0 (left_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one))]
  have hsplit : v5cDiscWind (fun t => H (1, t)) N =
      (∑ j ∈ Finset.range M, Complex.arg (H (1, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, (j : ℝ) / (N : ℝ)))) +
      (∑ j ∈ Finset.range M, Complex.arg (H (1, ((M + j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, ((M + j : ℕ) : ℝ) / (N : ℝ)))) := by
    unfold v5cDiscWind
    rw [show Finset.range N = Finset.range (M + M) by congr 1; omega, Finset.sum_range_add]
  have hMdiv : (M : ℝ) / (N : ℝ) = 1 / 2 := by
    have hNcast : (N : ℝ) = 2 * (M : ℝ) := by push_cast [N]; ring
    have hMne : (M : ℝ) ≠ 0 := by positivity
    rw [hNcast]; field_simp [hMne]
  have hfirst_sum :
      (∑ j ∈ Finset.range M, Complex.arg (H (1, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, (j : ℝ) / (N : ℝ)))) =
      Complex.arg (H (1, 1 / 2)) - Complex.arg (H (1, 0)) := by
    have hterm : ∀ j ∈ Finset.range M,
        Complex.arg (H (1, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, (j : ℝ) / (N : ℝ))) =
        Complex.arg (H (1, ((j + 1 : ℕ) : ℝ) / (N : ℝ))) - Complex.arg (H (1, (j : ℝ) / (N : ℝ))) := by
      intro j hj; have hj_lt : j < M := Finset.mem_range.mp hj
      have hNcast : (N : ℝ) = 2 * (M : ℝ) := by push_cast [N]; ring
      have ht0 : (j : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2), hNcast]
        have hjm : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt.le
        linarith
      have ht1 : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2), hNcast]
        have hjm : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt
        linarith
      exact v5c_arg_div_eq_sub_of_re_pos (hFirst _ ht0) (hFirst _ ht1)
    rw [Finset.sum_congr rfl hterm]
    simpa [hMdiv] using Finset.sum_range_sub (fun j : ℕ => Complex.arg (H (1, (j : ℝ) / (N : ℝ)))) M
  have hsecond_sum :
      (∑ j ∈ Finset.range M, Complex.arg (H (1, ((M + j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, ((M + j : ℕ) : ℝ) / (N : ℝ)))) =
      v5cArgPlus (H (1, 1)) - v5cArgPlus (H (1, 1 / 2)) := by
    have hterm : ∀ j ∈ Finset.range M,
        Complex.arg (H (1, ((M + j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, ((M + j : ℕ) : ℝ) / (N : ℝ))) =
        v5cArgPlus (H (1, ((M + j + 1 : ℕ) : ℝ) / (N : ℝ))) - v5cArgPlus (H (1, ((M + j : ℕ) : ℝ) / (N : ℝ))) := by
      intro j hj; have hj_lt : j < M := Finset.mem_range.mp hj
      set t₀ : ℝ := ((M + j : ℕ) : ℝ) / (N : ℝ)
      set t₁ : ℝ := ((M + j + 1 : ℕ) : ℝ) / (N : ℝ)
      have hNcast : (N : ℝ) = 2 * (M : ℝ) := by push_cast [N]; ring
      have ht₀_half : t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hN_pos, hNcast]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j],
        (div_le_one hN_pos).mpr (by exact_mod_cast show M + j ≤ N by omega)⟩
      have ht₁_half : t₁ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hN_pos, hNcast]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j],
        (div_le_one hN_pos).mpr (by exact_mod_cast show M + j + 1 ≤ N by omega)⟩
      have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_half.1], ht₀_half.2⟩
      have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₁_half.1], ht₁_half.2⟩
      have htdiff : |t₀ - t₁| ≤ 1 / (N : ℝ) := by
        have hsub : t₀ - t₁ = -(1 / (N : ℝ)) := by dsimp only [t₀, t₁]; push_cast; field_simp [hN_pos.ne']; ring
        rw [hsub, abs_neg, abs_of_pos (by positivity)]
      have hstep := hsmall_arg (1, t₀) (1, t₁) ⟨right_mem_Icc.mpr zero_le_one, ht₀⟩
        ⟨right_mem_Icc.mpr zero_le_one, ht₁⟩ (by simp) htdiff
      have hdist_lt : dist t₁ t₀ < η₂ := by
        rw [Real.dist_eq, abs_sub_comm]; exact lt_of_le_of_lt htdiff (lt_of_lt_of_le hstep_lt_η (min_le_right _ _))
      have hdiff : |v5cArgPlus (H (1, t₁)) - v5cArgPlus (H (1, t₀))| < Real.pi / 3 := by
        simpa [Real.dist_eq] using hη₂ t₁ ht₁_half t₀ ht₀_half hdist_lt
      exact v5c_arg_div_eq_sub_argPlus
        (hH_ne 1 (right_mem_Icc.mpr zero_le_one) t₀ ht₀)
        (hH_ne 1 (right_mem_Icc.mpr zero_le_one) t₁ ht₁) hstep hdiff
    rw [Finset.sum_congr rfl hterm]
    have htele := Finset.sum_range_sub (fun j : ℕ => v5cArgPlus (H (1, ((M + j : ℕ) : ℝ) / (N : ℝ)))) M
    have h2Mdiv : ((M : ℝ) + (M : ℝ)) / (N : ℝ) = 1 := by
      have hNcast : (N : ℝ) = (M : ℝ) + (M : ℝ) := by push_cast [N]; ring
      rw [← hNcast, div_self hN_pos.ne']
    have h1 : (∑ j ∈ Finset.range M,
        (v5cArgPlus (H (1, ((M + j + 1 : ℕ) : ℝ) / (N : ℝ))) - v5cArgPlus (H (1, ((M + j : ℕ) : ℝ) / (N : ℝ))))) =
        v5cArgPlus (H (1, ((M + M : ℕ) : ℝ) / (N : ℝ))) - v5cArgPlus (H (1, ((M + 0 : ℕ) : ℝ) / (N : ℝ))) := by
      simpa [Nat.add_assoc] using htele
    rw [h1]
    have hMM : ((M + M : ℕ) : ℝ) / (N : ℝ) = 1 := by push_cast; exact h2Mdiv
    have hM0 : ((M + 0 : ℕ) : ℝ) / (N : ℝ) = 1 / 2 := by simpa using hMdiv
    rw [hMM, hM0]
  have h1_eq_0 : H (1, 1) = H (1, 0) := (hH_per 1 (right_mem_Icc.mpr zero_le_one)).symm
  have hargP_1 : v5cArgPlus (H (1, 1)) = Complex.arg (H (1, 0)) + 2 * Real.pi := by
    rw [h1_eq_0]; unfold v5cArgPlus; rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h0_im]; ring
  have hargP_half : v5cArgPlus (H (1, 1 / 2)) = Complex.arg (H (1, 1 / 2)) := by
    unfold v5cArgPlus; rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hHalf_im]; ring
  have hwind_2pi : v5cDiscWind (fun t => H (1, t)) N = 2 * Real.pi := by
    rw [hsplit, hfirst_sum, hsecond_sum, hargP_1, hargP_half]; ring
  linarith [Real.pi_pos]

end DiscreteWinding

/-! ## Section 2: Continuous Angle Lifting on Parametrized Intervals & Rectangles -/

section AngleLifting

/-- Two continuous real angle lifts of the same `S¹`-valued map on a connected set differ by a
constant integer multiple of `2π`. -/
lemma v5c_angle_lift_diff_const {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsConnected S) {α₁ α₂ : X → ℝ}
    (h1 : ContinuousOn α₁ S) (h2 : ContinuousOn α₂ S)
    (hEq : ∀ x ∈ S, Complex.exp ((α₁ x : ℂ) * Complex.I) = Complex.exp ((α₂ x : ℂ) * Complex.I)) :
    ∃ k : ℤ, ∀ x ∈ S, α₁ x - α₂ x = (k : ℝ) * (2 * Real.pi) := by
  let g : X → ℝ := fun x => (α₁ x - α₂ x) / (2 * Real.pi)
  have hg_cont : ContinuousOn g S := (h1.sub h2).div_const (2 * Real.pi)
  have hg_int : ∀ x ∈ S, ∃ k : ℤ, g x = (k : ℝ) := fun x hx => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hEq x hx)
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at him
    refine ⟨k, ?_⟩
    dsimp only [g]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff h2pi]; linarith
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  obtain ⟨k₀, hk₀⟩ := hg_int x₀ hx₀
  let U : Set X := {x | |g x - (k₀ : ℝ)| < 1 / 2}
  let V : Set X := {x | 1 / 2 < |g x - (k₀ : ℝ)|}
  have hcover : S ⊆ U ∪ V := fun x hx => by
    obtain ⟨k, hk⟩ := hg_int x hx
    by_cases hkk : k = k₀
    · left; change |g x - (k₀ : ℝ)| < 1 / 2; rw [hk, hkk, sub_self, abs_zero]; norm_num
    · right; change 1 / 2 < |g x - (k₀ : ℝ)|
      have hge1r : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkk)
      rw [hk]; linarith
  have hU_open : ∃ U' : Set X, IsOpen U' ∧ S ∩ U = S ∩ U' := by
    have hcont_sub : ContinuousOn (fun x => |g x - (k₀ : ℝ)|) S := (hg_cont.sub continuousOn_const).abs
    obtain ⟨U', hU'o, hU'eq⟩ := continuousOn_iff'.mp hcont_sub (Set.Iio (1 / 2 : ℝ)) isOpen_Iio
    exact ⟨U', hU'o, by rw [Set.inter_comm, Set.inter_comm S U', ← hU'eq]; rfl⟩
  have hV_open : ∃ V' : Set X, IsOpen V' ∧ S ∩ V = S ∩ V' := by
    have hcont_sub : ContinuousOn (fun x => |g x - (k₀ : ℝ)|) S := (hg_cont.sub continuousOn_const).abs
    obtain ⟨V', hV'o, hV'eq⟩ := continuousOn_iff'.mp hcont_sub (Set.Ioi (1 / 2 : ℝ)) isOpen_Ioi
    exact ⟨V', hV'o, by rw [Set.inter_comm, Set.inter_comm S V', ← hV'eq]; rfl⟩
  obtain ⟨U', hU'o, hU'eq⟩ := hU_open
  obtain ⟨V', hV'o, hV'eq⟩ := hV_open
  have hsubUV : S ⊆ U' ∪ V' := fun x hx => by
    rcases hcover hx with hU | hV
    · left; exact (hU'eq.subset ⟨hx, hU⟩).2
    · right; exact (hV'eq.subset ⟨hx, hV⟩).2
  have hdisj : S ∩ (U' ∩ V') = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hxU' hxV'
    have h1 : |g x - (k₀ : ℝ)| < 1 / 2 := (hU'eq.symm.subset ⟨hx, hxU'⟩).2
    have h2 : 1 / 2 < |g x - (k₀ : ℝ)| := (hV'eq.symm.subset ⟨hx, hxV'⟩).2
    linarith
  have hx₀U' : (S ∩ U').Nonempty := ⟨x₀, hU'eq.subset ⟨hx₀, by
    change |g x₀ - (k₀ : ℝ)| < 1 / 2; rw [hk₀, sub_self, abs_zero]; norm_num⟩⟩
  have hSV_empty : ¬ (S ∩ V').Nonempty := fun hne => by
    obtain ⟨y, hy⟩ := hS.isPreconnected U' V' hU'o hV'o hsubUV hx₀U' hne
    rw [hdisj] at hy; exact hy
  refine ⟨k₀, fun x hx => ?_⟩
  have hxU : x ∈ U := by
    rcases hcover hx with h | h
    · exact h
    · exact absurd ⟨x, hV'eq.subset ⟨hx, h⟩⟩ hSV_empty
  obtain ⟨k, hk⟩ := hg_int x hx
  have hkk : k = k₀ := by
    by_contra hne
    have hge1r : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have hlt : |(k : ℝ) - (k₀ : ℝ)| < 1 / 2 := by simpa [U, hk] using hxU
    linarith
  exact (div_eq_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp (hk.trans (by rw [hkk]))

/-- **Parametrized Interval Angle Lift (`v5c_exists_param_interval_lift`)**:
Continuous relative angle lift `Δ` on `S ×ˢ Icc c d` with `Δ x c = 0` and
`exp(i Δ x t) = (G x t / ‖G x t‖) / (G x c / ‖G x c‖)`. -/
lemma v5c_exists_param_interval_lift {X : Type*} [MetricSpace X] {S : Set X}
    (hS_cpt : IsCompact S) {c d : ℝ} (hcd : c ≤ d)
    {G : X → ℝ → ℂ} (hG_cont : ContinuousOn (Function.uncurry G) (S ×ˢ Set.Icc c d))
    (hG_ne : ∀ x ∈ S, ∀ t ∈ Set.Icc c d, G x t ≠ 0) :
    ∃ Δ : X → ℝ → ℝ,
      ContinuousOn (Function.uncurry Δ) (S ×ˢ Set.Icc c d) ∧
      (∀ x ∈ S, Δ x c = 0) ∧
      (∀ x ∈ S, ∀ t ∈ Set.Icc c d,
        Complex.exp ((Δ x t : ℂ) * Complex.I) =
          (G x t / (‖G x t‖ : ℂ)) / (G x c / (‖G x c‖ : ℂ))) := by
  by_cases hS_ne : S.Nonempty
  · by_cases hlt : c < d
    · have hK_cpt : IsCompact (S ×ˢ Set.Icc c d) := hS_cpt.prod isCompact_Icc
      have hK_ne : (S ×ˢ Set.Icc c d).Nonempty := ⟨(hS_ne.some, c), hS_ne.some_mem, left_mem_Icc.mpr hcd⟩
      obtain ⟨p₀, hp₀, hp₀_min⟩ := hK_cpt.exists_isMinOn hK_ne hG_cont.norm
      set δ : ℝ := ‖G p₀.1 p₀.2‖
      have hδ_pos : 0 < δ := norm_pos_iff.mpr (hG_ne p₀.1 hp₀.1 p₀.2 hp₀.2)
      have hG_ge : ∀ x ∈ S, ∀ t ∈ Set.Icc c d, δ ≤ ‖G x t‖ := fun x hx t ht =>
        isMinOn_iff.mp hp₀_min (x, t) ⟨hx, ht⟩
      have hG_uc : UniformContinuousOn (Function.uncurry G) (S ×ˢ Set.Icc c d) :=
        hK_cpt.uniformContinuousOn_of_continuous hG_cont
      rw [Metric.uniformContinuousOn_iff] at hG_uc
      obtain ⟨η, hη_pos, hη⟩ := hG_uc (δ / 4) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_gt ((d - c) / η)
      have hN_pos : 0 < N := by
        by_contra h0; have hN0 : N = 0 := by omega
        rw [hN0] at hN; exact not_lt_of_ge (by positivity : (0 : ℝ) ≤ (d - c) / η) (by simpa using hN)
      have hstep : (d - c) / (N : ℝ) < η := by
        have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        rw [div_lt_iff₀ hN_r]; have := (div_lt_iff₀ hη_pos).mp hN; linarith
      let y : ℕ → ℝ := fun k => c + (k : ℝ) * ((d - c) / (N : ℝ))
      have hy_mem : ∀ k ≤ N, y k ∈ Set.Icc c d := fun k hk => by
        dsimp only [y]
        have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        refine ⟨by nlinarith [div_pos (sub_pos.mpr hlt) hN_r, Nat.cast_nonneg (α := ℝ) k], ?_⟩
        have h1 : (k : ℝ) * ((d - c) / (N : ℝ)) ≤ (N : ℝ) * ((d - c) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
        rw [mul_div_cancel₀ _ hN_r.ne'] at h1; linarith
      have hy_mono : ∀ k, y k ≤ y (k + 1) := fun k => by
        dsimp only [y]; push_cast
        have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        nlinarith [div_pos (sub_pos.mpr hlt) hN_r]
      have hy_diff : ∀ k, y (k + 1) - y k = (d - c) / (N : ℝ) := fun k => by
        dsimp only [y]; push_cast; ring
      have hslit : ∀ k < N, ∀ x ∈ S, ∀ t ∈ Set.Icc (y k) (y (k + 1)),
          G x t / G x (y k) ∈ Complex.slitPlane := fun k hk x hx t ht => by
        have hyk_mem : y k ∈ Set.Icc c d := hy_mem k hk.le
        have ht_mem : t ∈ Set.Icc c d := ⟨(hy_mem k hk.le).1.trans ht.1, ht.2.trans (hy_mem (k + 1) hk).2⟩
        have hdist : dist (x, t) (x, y k) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact lt_of_le_of_lt (by linarith [ht.2, hy_diff k]) hstep
        have hGd : ‖G x t - G x (y k)‖ < δ / 4 := by
          simpa [dist_eq_norm] using hη (x, t) ⟨hx, ht_mem⟩ (x, y k) ⟨hx, hyk_mem⟩ hdist
        have hne : G x (y k) ≠ 0 := hG_ne x hx (y k) hyk_mem
        have hsub : ‖G x t / G x (y k) - 1‖ < 1 / 4 := by
          rw [div_sub_one hne, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hne)]
          linarith [hG_ge x hx (y k) hyk_mem]
        have hre_sub : |(G x t / G x (y k)).re - 1| ≤ ‖G x t / G x (y k) - 1‖ := by
          simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (G x t / G x (y k) - 1)
        rw [Complex.mem_slitPlane_iff]; left; linarith [(abs_le.mp hre_sub).1]
      have hind : ∀ m ≤ N, ∃ Δ : X → ℝ → ℝ,
          ContinuousOn (Function.uncurry Δ) (S ×ˢ Set.Icc c (y m)) ∧
          (∀ x ∈ S, Δ x c = 0) ∧
          (∀ x ∈ S, ∀ t ∈ Set.Icc c (y m),
            Complex.exp ((Δ x t : ℂ) * Complex.I) =
              (G x t / (‖G x t‖ : ℂ)) / (G x c / (‖G x c‖ : ℂ))) := by
        intro m hm; induction m with
        | zero =>
          refine ⟨fun _ _ => 0, continuousOn_const, fun _ _ => rfl, fun x hx t ht => ?_⟩
          have htc : t = c := le_antisymm (by simpa [y] using ht.2) ht.1
          subst htc
          have hne : G x t / (‖G x t‖ : ℂ) ≠ 0 :=
            div_ne_zero (hG_ne x hx t ⟨le_rfl, hcd⟩)
              (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hG_ne x hx t ⟨le_rfl, hcd⟩)))
          simp [div_self hne]
        | succ m ih =>
          obtain ⟨Δm, hΔm_cont, hΔm_c, hΔm_exp⟩ := ih (Nat.le_of_succ_le hm)
          let Δ' : X → ℝ → ℝ := fun x t =>
            if t ≤ y m then Δm x t else Δm x (y m) + Complex.arg (G x t / G x (y m))
          have hΔ'_right : ∀ x ∈ S, ∀ t ∈ Set.Icc (y m) (y (m + 1)),
              Δ' x t = Δm x (y m) + Complex.arg (G x t / G x (y m)) := fun x hx t ht => by
            dsimp only [Δ']; split_ifs with hle
            · have hteq : t = y m := le_antisymm hle ht.1
              subst hteq
              rw [div_self (hG_ne x hx (y m) (hy_mem m (Nat.le_of_succ_le hm))), Complex.arg_one, add_zero]
            · rfl
          have hU_eq : S ×ˢ Set.Icc c (y (m + 1)) = (S ×ˢ Set.Icc c (y m)) ∪ (S ×ˢ Set.Icc (y m) (y (m + 1))) := by
            ext ⟨x, t⟩; simp only [Set.mem_union, Set.mem_prod, Set.mem_Icc]
            constructor
            · rintro ⟨hx, h1, h2⟩
              rcases le_total t (y m) with hle | hge
              · exact Or.inl ⟨hx, h1, hle⟩
              · exact Or.inr ⟨hx, hge, h2⟩
            · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
              · exact ⟨hx, h1, h2.trans (hy_mono m)⟩
              · exact ⟨hx, (hy_mem m (Nat.le_of_succ_le hm)).1.trans h1, h2⟩
          have hcont_left : ContinuousOn (Function.uncurry Δ') (S ×ˢ Set.Icc c (y m)) :=
            hΔm_cont.congr fun p hp => by dsimp only [Function.uncurry, Δ']; simp only [hp.2.2, ↓reduceIte]
          have hcont_right : ContinuousOn (Function.uncurry Δ') (S ×ˢ Set.Icc (y m) (y (m + 1))) := by
            have h1 : ContinuousOn (fun p : X × ℝ => Δm p.1 (y m)) (S ×ˢ Set.Icc (y m) (y (m + 1))) :=
              hΔm_cont.comp (continuousOn_fst.prodMk continuousOn_const) fun p hp =>
                ⟨hp.1, (hy_mem m (Nat.le_of_succ_le hm)).1, le_rfl⟩
            have hGt : ContinuousOn (fun p : X × ℝ => G p.1 p.2) (S ×ˢ Set.Icc (y m) (y (m + 1))) :=
              hG_cont.mono fun p hp => ⟨hp.1, (hy_mem m (Nat.le_of_succ_le hm)).1.trans hp.2.1,
                hp.2.2.trans (hy_mem (m + 1) hm).2⟩
            have hGym : ContinuousOn (fun p : X × ℝ => G p.1 (y m)) (S ×ˢ Set.Icc (y m) (y (m + 1))) :=
              hG_cont.comp (continuousOn_fst.prodMk continuousOn_const) fun p hp =>
                ⟨hp.1, hy_mem m (Nat.le_of_succ_le hm)⟩
            have hdiv : ContinuousOn (fun p : X × ℝ => G p.1 p.2 / G p.1 (y m)) (S ×ˢ Set.Icc (y m) (y (m + 1))) :=
              hGt.div hGym fun p hp => hG_ne p.1 hp.1 (y m) (hy_mem m (Nat.le_of_succ_le hm))
            have harg : ContinuousOn (fun p : X × ℝ => Complex.arg (G p.1 p.2 / G p.1 (y m)))
                (S ×ˢ Set.Icc (y m) (y (m + 1))) := fun p hp =>
              (Complex.continuousAt_arg (hslit m hm p.1 hp.1 p.2 hp.2)).comp_continuousWithinAt
                (f := fun q : X × ℝ => G q.1 q.2 / G q.1 (y m)) (hdiv p hp)
            exact (h1.add harg).congr fun p hp => hΔ'_right p.1 hp.1 p.2 hp.2
          have hΔ'_cont : ContinuousOn (Function.uncurry Δ') (S ×ˢ Set.Icc c (y (m + 1))) := by
            rw [hU_eq]
            exact hcont_left.union_of_isClosed hcont_right
              (hS_cpt.isClosed.prod isClosed_Icc) (hS_cpt.isClosed.prod isClosed_Icc)
          refine ⟨Δ', hΔ'_cont, fun x hx => ?_, fun x hx t ht => ?_⟩
          · dsimp only [Δ']; simp only [(hy_mem m (Nat.le_of_succ_le hm)).1, ↓reduceIte]; exact hΔm_c x hx
          · rcases le_total t (y m) with hle | hge
            · dsimp only [Δ']; simp only [hle, ↓reduceIte]; exact hΔm_exp x hx t ⟨ht.1, hle⟩
            · rw [hΔ'_right x hx t ⟨hge, ht.2⟩]; push_cast
              have hne_ym : G x (y m) ≠ 0 := hG_ne x hx (y m) (hy_mem m (Nat.le_of_succ_le hm))
              have hne_t : G x t ≠ 0 := hG_ne x hx t ⟨ht.1, ht.2.trans (hy_mem (m + 1) hm).2⟩
              have hne_c : G x c ≠ 0 := hG_ne x hx c ⟨le_rfl, hcd⟩
              rw [add_mul, Complex.exp_add, hΔm_exp x hx (y m) ⟨(hy_mem m (Nat.le_of_succ_le hm)).1, le_rfl⟩,
                v5c_exp_arg_mul_I_eq_div_norm (div_ne_zero hne_t hne_ym)]
              have hn_ym : (‖G x (y m)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne_ym)
              have hn_t : (‖G x t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne_t)
              have hn_c : (‖G x c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne_c)
              simp only [norm_div, Complex.ofReal_div]; field_simp [hne_ym, hne_t, hne_c, hn_ym, hn_t, hn_c]
      have hyN : y N = d := by
        dsimp only [y]; have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        rw [mul_div_cancel₀ _ hN_r.ne']; ring
      obtain ⟨Δ, h1, h2, h3⟩ := hind N le_rfl
      rw [hyN] at h1 h3; exact ⟨Δ, h1, h2, h3⟩
    · have hceq : c = d := le_antisymm hcd (not_lt.mp hlt); subst hceq
      refine ⟨fun _ _ => 0, continuousOn_const, fun _ _ => rfl, fun x hx t ht => ?_⟩
      have htc : t = c := le_antisymm ht.2 ht.1; subst htc
      have hne : G x t / (‖G x t‖ : ℂ) ≠ 0 :=
        div_ne_zero (hG_ne x hx t ⟨le_rfl, le_rfl⟩)
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hG_ne x hx t ⟨le_rfl, le_rfl⟩)))
      simp [div_self hne]
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne; subst hS_ne
    exact ⟨fun _ _ => 0, by simp, by simp, by simp⟩

/-- **Compact Rectangle Angle Lift (`v5c_exists_rect_angle_lift`)**. -/
lemma v5c_exists_rect_angle_lift {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℂ} (hF_cont : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d))
    (hF_ne : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, F p ≠ 0) :
    ∃ α : ℝ × ℝ → ℝ, ContinuousOn α (Set.Icc a b ×ˢ Set.Icc c d) ∧
      ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d,
        Complex.exp ((α p : ℂ) * Complex.I) = F p / (‖F p‖ : ℂ) := by
  have hbase_cont : ContinuousOn (Function.uncurry fun (_ : Unit) (x : ℝ) => F (x, c))
      ((Set.univ : Set Unit) ×ˢ Set.Icc a b) :=
    hF_cont.comp (continuousOn_snd.prodMk continuousOn_const) fun p hp => ⟨hp.2, left_mem_Icc.mpr hcd⟩
  obtain ⟨Δ₀, hΔ₀_cont, _, hΔ₀_exp⟩ := v5c_exists_param_interval_lift isCompact_univ hab hbase_cont
    fun _ _ x hx => hF_ne (x, c) ⟨hx, left_mem_Icc.mpr hcd⟩
  obtain ⟨Δ₁, hΔ₁_cont, _, hΔ₁_exp⟩ := v5c_exists_param_interval_lift isCompact_Icc hcd
    (G := fun x y => F (x, y)) hF_cont fun x hx y hy => hF_ne (x, y) ⟨hx, hy⟩
  let α : ℝ × ℝ → ℝ := fun p => Complex.arg (F (a, c)) + Δ₀ () p.1 + Δ₁ p.1 p.2
  have hα_cont : ContinuousOn α (Set.Icc a b ×ˢ Set.Icc c d) :=
    (continuousOn_const.add (hΔ₀_cont.comp (s := Set.Icc a b ×ˢ Set.Icc c d) (continuousOn_const.prodMk continuousOn_fst)
      fun p hp => ⟨trivial, hp.1⟩)).add hΔ₁_cont
  refine ⟨α, hα_cont, fun p hp => ?_⟩
  dsimp only [α]; push_cast
  have hne_ac : F (a, c) ≠ 0 := hF_ne (a, c) ⟨left_mem_Icc.mpr hab, left_mem_Icc.mpr hcd⟩
  have hne_pc : F (p.1, c) ≠ 0 := hF_ne (p.1, c) ⟨hp.1, left_mem_Icc.mpr hcd⟩
  have hne_p : F p ≠ 0 := hF_ne p hp
  have hn_ac : (‖F (a, c)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne_ac)
  have hn_pc : (‖F (p.1, c)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne_pc)
  have hn_p : (‖F p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne_p)
  rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add,
    v5c_exp_arg_mul_I_eq_div_norm hne_ac, hΔ₀_exp () trivial p.1 hp.1, hΔ₁_exp p.1 hp.1 p.2 hp.2]
  field_simp [hne_ac, hne_pc, hne_p, hn_ac, hn_pc, hn_p]

end AngleLifting

#print axioms v5c_not_nullhomotopic_two_slit_loop
#print axioms v5c_exists_rect_angle_lift

end SwarmV5Close

end Poincare4DModern.Core
