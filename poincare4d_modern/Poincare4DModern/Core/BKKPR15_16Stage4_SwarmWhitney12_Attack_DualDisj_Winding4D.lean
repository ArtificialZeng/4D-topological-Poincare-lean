import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_Final4D

/-!
# AGY #58 — Discrete Winding Obstruction & `SwarmW12PreparedStage3Bundle` Linking Refutation Engine

Provides:
1. Elementary discrete winding number invariance for continuous loops/homotopies in `ℂ \ {0}`
   using only `Complex.arg` cocycle telescoping (`not_nullhomotopic_two_slit_loop_complex`).
2. The explicit polynomial linking map `swarmW12LinkMap : Euc4 → ℂ` for the linking dual 2-sphere
   `{x₁ = 1/4, x₀² + (x₂ + 100)² + x₃² = (999/10)²} ⊂ ℝ⁴`.
3. Standalone 4D topological/homological counterexample (`swarmW12_model_whitney_disc_hits_linking_sphere`):
   no continuous disc in `ℝ⁴` avoiding the linking 2-sphere can bound a Whitney loop on
   `witnessDisc0.core ∪ witnessDisc1.core` joining the two opposite-sign double points.
4. Full `SwarmW12PreparedStage3Bundle` obstruction (`swarmW12_no_dualDisjoint_bundle_of_linking_model`):
   for ANY `(η_fill, P, A)` on `Euc4` with `ι = Fin 3` realizing `(witnessDisc0, witnessDisc1)` at
   indices `0, 1` and the linking sphere at `A.G 2`, NO `B : SwarmW12PreparedStage3Bundle η_fill P A`
   can have `∀ l i, Disjoint (Set.range (B.S3.S.whitney l).core) (Set.range (A.G i).core)`.

All exported theorems use strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter BigOperators
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Elementary Discrete Winding Obstruction in `ℂ \ {0}` -/

section WindingObstruction

private lemma complex_exp_arg_mul_I_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.arg z * Complex.I) = z / (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  exact eq_div_of_mul_eq hn (by rw [mul_comm]; exact h)

private lemma real_arcsin_half_eq : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma complex_arg_abs_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |Complex.arg z| < Real.pi / 2 := by
  have hsq : z.im ^ 2 < ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_pos_of_pos hz]
  have hn_pos : 0 < ‖z‖ := by
    have := Complex.abs_re_le_norm z; rw [abs_of_pos hz] at this; linarith
  have him_lt : |z.im| < ‖z‖ := by
    rw [← sq_abs] at hsq; nlinarith [abs_nonneg z.im]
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

private lemma complex_arg_abs_lt_pi_div_three_of_norm_sub_one_lt {z : ℂ} (hz : ‖z - 1‖ < 1 / 4) :
    |Complex.arg z| < Real.pi / 3 := by
  have hre_sub : |z.re - 1| ≤ ‖z - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
  have him_le : |z.im| ≤ ‖z - 1‖ := by
    simpa [Complex.sub_im, Complex.one_im] using Complex.abs_im_le_norm (z - 1)
  have hre_gt : (3 / 4 : ℝ) < z.re := by linarith [(abs_le.mp hre_sub).1]
  have hre_pos : 0 < z.re := by linarith
  have hn_ge : (3 / 4 : ℝ) < ‖z‖ := lt_of_lt_of_le hre_gt (by
    have h1 := Complex.abs_re_le_norm z
    rw [abs_of_pos hre_pos] at h1; exact h1)
  have hdiv_lt : |z.im / ‖z‖| < 1 / 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < ‖z‖), div_lt_iff₀ (by linarith : 0 < ‖z‖)]
    linarith
  rw [Complex.arg_of_re_nonneg hre_pos.le]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_lt : Real.arcsin (z.im / ‖z‖) < Real.pi / 3 := by
    calc Real.arcsin (z.im / ‖z‖)
        < Real.arcsin (1 / 2) := Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hdiv_lt).1])
          (abs_lt.mp hdiv_lt).2 (by norm_num)
      _ = Real.pi / 6 := real_arcsin_half_eq
      _ < Real.pi / 3 := by linarith
  have hsin_gt : -(Real.pi / 3) < Real.arcsin (z.im / ‖z‖) := by
    calc -(Real.pi / 3)
        < -(Real.pi / 6) := by linarith
      _ = Real.arcsin (-(1 / 2)) := by rw [Real.arcsin_neg, real_arcsin_half_eq]
      _ < Real.arcsin (z.im / ‖z‖) := Real.arcsin_lt_arcsin (by norm_num)
          (abs_lt.mp hdiv_lt).1 (by linarith [(abs_lt.mp hdiv_lt).2])
  exact abs_lt.mpr ⟨hsin_gt, hsin_lt⟩

private lemma real_eq_of_exp_mul_I_eq {α β : ℝ}
    (hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I))
    (hdiff : |α - β| < 2 * Real.pi) : α = β := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hreal : α - β = (k : ℝ) * (2 * Real.pi) := by
    have hk' := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at hk'
    linarith
  rw [hreal, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hdiff
  have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_int : |k| < 1 := by
      have : (|k| : ℝ) < 1 := by simpa [Int.cast_abs] using hk_lt
      exact_mod_cast this
    exact Int.abs_lt_one_iff.mp hk_int
  subst hk0
  simp only [Int.cast_zero, zero_mul] at hreal
  linarith

private lemma complex_arg_cocycle {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : |Complex.arg (b / a)| < Real.pi / 3)
    (hbc : |Complex.arg (c / b)| < Real.pi / 3)
    (hac : |Complex.arg (c / a)| < Real.pi / 3) :
    Complex.arg (b / a) + Complex.arg (c / b) = Complex.arg (c / a) := by
  refine real_eq_of_exp_mul_I_eq ?_ ?_
  · push_cast
    rw [add_mul, Complex.exp_add, complex_exp_arg_mul_I_eq_div_norm (div_ne_zero hb ha),
      complex_exp_arg_mul_I_eq_div_norm (div_ne_zero hc hb),
      complex_exp_arg_mul_I_eq_div_norm (div_ne_zero hc ha)]
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    have hnb : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
    have hnc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    simp only [norm_div, Complex.ofReal_div]
    field_simp [ha, hb, hc, hna, hnb, hnc]
  · have h1 := abs_lt.mp hab
    have h2 := abs_lt.mp hbc
    have h3 := abs_lt.mp hac
    exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma complex_arg_div_eq_sub_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.arg (w / z) = Complex.arg w - Complex.arg z := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  symm
  refine real_eq_of_exp_mul_I_eq ?_ ?_
  · push_cast
    rw [sub_mul, Complex.exp_sub, complex_exp_arg_mul_I_eq_div_norm hw0,
      complex_exp_arg_mul_I_eq_div_norm hz0, complex_exp_arg_mul_I_eq_div_norm (div_ne_zero hw0 hz0)]
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
    simp only [norm_div, Complex.ofReal_div]
    field_simp [hz0, hw0, hnz, hnw]
  · have h1 := abs_lt.mp (complex_arg_abs_lt_pi_div_two_of_re_pos hz)
    have h2 := abs_lt.mp (complex_arg_abs_lt_pi_div_two_of_re_pos hw)
    have h3 := Complex.arg_le_pi (w / z)
    have h4 := Complex.neg_pi_lt_arg (w / z)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private def argPlus (z : ℂ) : ℝ := Complex.arg (-z) + Real.pi

private lemma complex_arg_div_eq_sub_argPlus {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hstep : |Complex.arg (w / z)| < Real.pi / 3)
    (hdiff : |argPlus w - argPlus z| < Real.pi / 3) :
    Complex.arg (w / z) = argPlus w - argPlus z := by
  symm
  refine real_eq_of_exp_mul_I_eq ?_ ?_
  · have hsub : argPlus w - argPlus z = Complex.arg (-w) - Complex.arg (-z) := by
      unfold argPlus; ring
    rw [hsub]
    push_cast
    rw [sub_mul, Complex.exp_sub, complex_exp_arg_mul_I_eq_div_norm (neg_ne_zero.mpr hw),
      complex_exp_arg_mul_I_eq_div_norm (neg_ne_zero.mpr hz),
      complex_exp_arg_mul_I_eq_div_norm (div_ne_zero hw hz)]
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    simp only [norm_neg, norm_div, Complex.ofReal_div]
    field_simp [hz, hw, hnz, hnw]
  · have h1 := abs_lt.mp hdiff
    have h2 := abs_lt.mp hstep
    exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private def discWind (γ : ℝ → ℂ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N,
    Complex.arg (γ (((j + 1 : ℕ) : ℝ) / (N : ℝ)) / γ ((j : ℝ) / (N : ℝ)))

private lemma discWind_const (c : ℂ) (hc : c ≠ 0) (N : ℕ) : discWind (fun _ => c) N = 0 := by
  unfold discWind
  simp [div_self hc, Complex.arg_one]

/-- **Core 2-Slit-Plane Winding Obstruction in `ℂ \ {0}`**:
No continuous homotopy `H : ℝ × ℝ → ℂ` on `[0, 1] × [0, 1]` avoiding `0` with periodic slices
`H (s, 0) = H (s, 1)` and constant bottom `H (0, t) = c₀` can have top boundary `γ t = H (1, t)`
sending `[0, 1/2]` into the right half-plane `{re > 0}` and `[1/2, 1]` into the slit plane
`ℂ \ [0, ∞)` with `γ 0` in the 4th quadrant (`im < 0`) and `γ (1/2)` in the 1st quadrant (`im > 0`). -/
theorem not_nullhomotopic_two_slit_loop_complex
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
  have hargP_cont : ContinuousOn (fun t : ℝ => argPlus (H (1, t))) (Set.Icc (1 / 2 : ℝ) 1) := by
    have hγ_cont : ContinuousOn (fun t : ℝ => -H (1, t)) (Set.Icc (1 / 2 : ℝ) 1) := by
      have hpair : ContinuousOn (fun t : ℝ => ((1 : ℝ), t)) (Set.Icc (1 / 2 : ℝ) 1) :=
        continuousOn_const.prodMk continuousOn_id
      exact (hH_cont.comp hpair fun t ht =>
        ⟨right_mem_Icc.mpr zero_le_one, ⟨by linarith [ht.1], ht.2⟩⟩).neg
    have hcomp : ContinuousOn (fun t : ℝ => Complex.arg (-H (1, t))) (Set.Icc (1 / 2 : ℝ) 1) := by
      intro t ht
      have hne_slit : -H (1, t) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        have h := hSecond t ht
        by_cases him : (H (1, t)).im = 0
        · left
          have hre_neg : (H (1, t)).re < 0 := lt_of_not_ge fun hge => h ⟨hge, him⟩
          simpa [Complex.neg_re] using neg_pos.mpr hre_neg
        · right; simpa [Complex.neg_im] using neg_ne_zero.mpr him
      exact (Complex.continuousAt_arg hne_slit).comp_continuousWithinAt
        (f := fun s : ℝ => -H (1, s)) (hγ_cont t ht)
    exact hcomp.add continuousOn_const
  have hargP_uc : UniformContinuousOn (fun t : ℝ => argPlus (H (1, t))) (Set.Icc (1 / 2 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hargP_cont
  rw [Metric.uniformContinuousOn_iff] at hargP_uc
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := hargP_uc (Real.pi / 3) (by positivity)
  let η : ℝ := min (η₁ / 2) η₂
  have hη_pos : 0 < η := lt_min (by positivity) hη₂_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * η))
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0] at hM
    exact not_lt_of_ge (by positivity : (0 : ℝ) ≤ 1 / (2 * η)) (by simpa using hM)
  let N : ℕ := 2 * M
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt_η : 1 / (N : ℝ) < η := by
    have h2 : 1 < (2 * (M : ℝ)) * η := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * η)).mp hM
      linarith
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
      have hge := hH_norm_ge p hp
      linarith
    exact complex_arg_abs_lt_pi_div_three_of_norm_sub_one_lt hnorm_sub
  have hrow_step : ∀ i : ℕ, i < N →
      discWind (fun t => H (((i : ℝ) / (N : ℝ)), t)) N =
        discWind (fun t => H ((((i + 1 : ℕ) : ℝ) / (N : ℝ)), t)) N := by
    intro i hi
    set s₀ : ℝ := (i : ℝ) / (N : ℝ)
    set s₁ : ℝ := ((i + 1 : ℕ) : ℝ) / (N : ℝ)
    have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hi.le)⟩
    have hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hi)⟩
    have hs_diff : |s₀ - s₁| ≤ 1 / (N : ℝ) := by
      have hsub : s₀ - s₁ = -(1 / (N : ℝ)) := by
        dsimp only [s₀, s₁]; push_cast; field_simp [hN_pos.ne']; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
    have hcell : ∀ j ∈ Finset.range N,
        Complex.arg (H (s₀, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (s₀, (j : ℝ) / (N : ℝ))) -
        Complex.arg (H (s₁, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (s₁, (j : ℝ) / (N : ℝ))) =
        Complex.arg (H (s₁, (j : ℝ) / (N : ℝ)) / H (s₀, (j : ℝ) / (N : ℝ))) -
        Complex.arg (H (s₁, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (s₀, ((j + 1 : ℕ) : ℝ) / (N : ℝ))) := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      set t₀ : ℝ := (j : ℝ) / (N : ℝ)
      set t₁ : ℝ := ((j + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj_lt.le)⟩
      have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj_lt)⟩
      have ht_diff : |t₀ - t₁| ≤ 1 / (N : ℝ) := by
        have hsub : t₀ - t₁ = -(1 / (N : ℝ)) := by
          dsimp only [t₀, t₁]; push_cast; field_simp [hN_pos.ne']; ring
        rw [hsub, abs_neg, abs_of_pos (by positivity)]
      have hc1 := complex_arg_cocycle (hH_ne s₀ hs₀ t₀ ht₀) (hH_ne s₀ hs₀ t₁ ht₁) (hH_ne s₁ hs₁ t₁ ht₁)
        (hsmall_arg (s₀, t₀) (s₀, t₁) ⟨hs₀, ht₀⟩ ⟨hs₀, ht₁⟩ (by simp) ht_diff)
        (hsmall_arg (s₀, t₁) (s₁, t₁) ⟨hs₀, ht₁⟩ ⟨hs₁, ht₁⟩ hs_diff (by simp))
        (hsmall_arg (s₀, t₀) (s₁, t₁) ⟨hs₀, ht₀⟩ ⟨hs₁, ht₁⟩ hs_diff ht_diff)
      have hc2 := complex_arg_cocycle (hH_ne s₀ hs₀ t₀ ht₀) (hH_ne s₁ hs₁ t₀ ht₀) (hH_ne s₁ hs₁ t₁ ht₁)
        (hsmall_arg (s₀, t₀) (s₁, t₀) ⟨hs₀, ht₀⟩ ⟨hs₁, ht₀⟩ hs_diff (by simp))
        (hsmall_arg (s₁, t₀) (s₁, t₁) ⟨hs₁, ht₀⟩ ⟨hs₁, ht₁⟩ (by simp) ht_diff)
        (hsmall_arg (s₀, t₀) (s₁, t₁) ⟨hs₀, ht₀⟩ ⟨hs₁, ht₁⟩ hs_diff ht_diff)
      linarith
    have hsum : discWind (fun t => H (s₀, t)) N - discWind (fun t => H (s₁, t)) N = 0 := by
      unfold discWind
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hcell, Finset.sum_range_sub']
      have h0 : (0 : ℝ) / (N : ℝ) = 0 := zero_div _
      have h1 : (N : ℝ) / (N : ℝ) = 1 := div_self hN_pos.ne'
      simp only [Nat.cast_zero, h0, h1, hH_per s₀ hs₀, hH_per s₁ hs₁, sub_self]
    linarith
  have hwind_eq : discWind (fun t => H (0, t)) N = discWind (fun t => H (1, t)) N := by
    have hind : ∀ k ≤ N, discWind (fun t => H (0, t)) N =
        discWind (fun t => H ((k : ℝ) / (N : ℝ), t)) N := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih => rw [ih (Nat.le_of_succ_le hk), hrow_step k hk]
    simpa [div_self hN_pos.ne'] using hind N le_rfl
  have hwind_zero : discWind (fun t => H (0, t)) N = 0 := by
    have hEq : discWind (fun t => H (0, t)) N = discWind (fun _ => H (0, 0)) N := by
      unfold discWind
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < N := Finset.mem_range.mp hj
      have ht0 : (j : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj_lt.le)⟩
      have ht1 : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj_lt)⟩
      dsimp only
      rw [hH_const _ ht0, hH_const _ ht1]
    rw [hEq, discWind_const _ (hH_ne 0 (left_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one))]
  have hsplit : discWind (fun t => H (1, t)) N =
      (∑ j ∈ Finset.range M,
        Complex.arg (H (1, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, (j : ℝ) / (N : ℝ)))) +
      (∑ j ∈ Finset.range M,
        Complex.arg (H (1, ((M + j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, ((M + j : ℕ) : ℝ) / (N : ℝ)))) := by
    unfold discWind
    rw [show Finset.range N = Finset.range (M + M) by congr 1; omega, Finset.sum_range_add]
  have hMdiv : (M : ℝ) / (N : ℝ) = 1 / 2 := by
    have hNcast : (N : ℝ) = 2 * (M : ℝ) := by push_cast [N]; ring
    have hMne : (M : ℝ) ≠ 0 := by positivity
    rw [hNcast]; field_simp [hMne]
  have hfirst_sum :
      (∑ j ∈ Finset.range M,
        Complex.arg (H (1, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, (j : ℝ) / (N : ℝ)))) =
      Complex.arg (H (1, 1 / 2)) - Complex.arg (H (1, 0)) := by
    have hterm : ∀ j ∈ Finset.range M,
        Complex.arg (H (1, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, (j : ℝ) / (N : ℝ))) =
        Complex.arg (H (1, ((j + 1 : ℕ) : ℝ) / (N : ℝ))) -
          Complex.arg (H (1, (j : ℝ) / (N : ℝ))) := by
      intro j hj
      have hj_lt : j < M := Finset.mem_range.mp hj
      have hNcast : (N : ℝ) = 2 * (M : ℝ) := by push_cast [N]; ring
      have ht0 : (j : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2), hNcast]
        have : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt.le
        linarith
      have ht1 : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2), hNcast]
        have : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt
        linarith
      exact complex_arg_div_eq_sub_of_re_pos (hFirst _ ht0) (hFirst _ ht1)
    rw [Finset.sum_congr rfl hterm]
    have htele := Finset.sum_range_sub (fun j : ℕ => Complex.arg (H (1, (j : ℝ) / (N : ℝ)))) M
    simpa [hMdiv] using htele
  have hsecond_sum :
      (∑ j ∈ Finset.range M,
        Complex.arg (H (1, ((M + j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, ((M + j : ℕ) : ℝ) / (N : ℝ)))) =
      argPlus (H (1, 1)) - argPlus (H (1, 1 / 2)) := by
    have hterm : ∀ j ∈ Finset.range M,
        Complex.arg (H (1, ((M + j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (1, ((M + j : ℕ) : ℝ) / (N : ℝ))) =
        argPlus (H (1, ((M + j + 1 : ℕ) : ℝ) / (N : ℝ))) -
          argPlus (H (1, ((M + j : ℕ) : ℝ) / (N : ℝ))) := by
      intro j hj
      have hj_lt : j < M := Finset.mem_range.mp hj
      set t₀ : ℝ := ((M + j : ℕ) : ℝ) / (N : ℝ)
      set t₁ : ℝ := ((M + j + 1 : ℕ) : ℝ) / (N : ℝ)
      have hNcast : (N : ℝ) = 2 * (M : ℝ) := by push_cast [N]; ring
      have ht₀_half : t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
        refine ⟨?_, (div_le_one hN_pos).mpr (by exact_mod_cast show M + j ≤ N by omega)⟩
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hN_pos, hNcast]
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      have ht₁_half : t₁ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
        refine ⟨?_, (div_le_one hN_pos).mpr (by exact_mod_cast show M + j + 1 ≤ N by omega)⟩
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hN_pos, hNcast]
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_half.1], ht₀_half.2⟩
      have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₁_half.1], ht₁_half.2⟩
      have htdiff : |t₀ - t₁| ≤ 1 / (N : ℝ) := by
        have hsub : t₀ - t₁ = -(1 / (N : ℝ)) := by
          dsimp only [t₀, t₁]; push_cast; field_simp [hN_pos.ne']; ring
        rw [hsub, abs_neg, abs_of_pos (by positivity)]
      have hstep := hsmall_arg (1, t₀) (1, t₁) ⟨right_mem_Icc.mpr zero_le_one, ht₀⟩
        ⟨right_mem_Icc.mpr zero_le_one, ht₁⟩ (by simp) htdiff
      have hdist_lt : dist t₁ t₀ < η₂ := by
        rw [Real.dist_eq, abs_sub_comm]
        exact lt_of_le_of_lt htdiff (lt_of_lt_of_le hstep_lt_η (min_le_right _ _))
      have hdiff : |argPlus (H (1, t₁)) - argPlus (H (1, t₀))| < Real.pi / 3 := by
        simpa [Real.dist_eq] using hη₂ t₁ ht₁_half t₀ ht₀_half hdist_lt
      exact complex_arg_div_eq_sub_argPlus
        (hH_ne 1 (right_mem_Icc.mpr zero_le_one) t₀ ht₀)
        (hH_ne 1 (right_mem_Icc.mpr zero_le_one) t₁ ht₁) hstep hdiff
    rw [Finset.sum_congr rfl hterm]
    have htele := Finset.sum_range_sub (fun j : ℕ => argPlus (H (1, ((M + j : ℕ) : ℝ) / (N : ℝ)))) M
    have h2Mdiv : ((M : ℝ) + (M : ℝ)) / (N : ℝ) = 1 := by
      have hNcast : (N : ℝ) = (M : ℝ) + (M : ℝ) := by push_cast [N]; ring
      rw [← hNcast, div_self hN_pos.ne']
    have h1 : (∑ j ∈ Finset.range M,
        (argPlus (H (1, ((M + j + 1 : ℕ) : ℝ) / (N : ℝ))) -
          argPlus (H (1, ((M + j : ℕ) : ℝ) / (N : ℝ))))) =
        argPlus (H (1, ((M + M : ℕ) : ℝ) / (N : ℝ))) - argPlus (H (1, ((M + 0 : ℕ) : ℝ) / (N : ℝ))) := by
      simpa [Nat.add_assoc] using htele
    rw [h1]
    have hMM : ((M + M : ℕ) : ℝ) / (N : ℝ) = 1 := by push_cast; exact h2Mdiv
    have hM0 : ((M + 0 : ℕ) : ℝ) / (N : ℝ) = 1 / 2 := by simpa using hMdiv
    rw [hMM, hM0]
  have h1_eq_0 : H (1, 1) = H (1, 0) := (hH_per 1 (right_mem_Icc.mpr zero_le_one)).symm
  have hargP_1 : argPlus (H (1, 1)) = Complex.arg (H (1, 0)) + 2 * Real.pi := by
    rw [h1_eq_0]; unfold argPlus
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h0_im]; ring
  have hargP_half : argPlus (H (1, 1 / 2)) = Complex.arg (H (1, 1 / 2)) := by
    unfold argPlus
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hHalf_im]; ring
  have htot : discWind (fun t => H (1, t)) N = 2 * Real.pi := by
    rw [hsplit, hfirst_sum, hsecond_sum, hargP_1, hargP_half]; ring
  linarith [Real.pi_pos]

end WindingObstruction

/-! ## Section 2: Explicit 4D Polynomial Linking Map & Model Counterexample -/

section LinkingMap4D

/-- Polynomial linking map `Φ_link : Euc4 → ℂ` vanishing **exactly** on the 2-sphere
`G₂ = {x₁ = 1/4, x₀² + (x₂ + 100)² + x₃² = (999/10)²} ⊂ ℝ⁴`. -/
def swarmW12LinkMap (x : Euc4) : ℂ :=
  ⟨x 0 ^ 2 + (x 2 + 100) ^ 2 + x 3 ^ 2 - (999 / 10 : ℝ) ^ 2, x 1 - 1 / 4⟩

lemma continuous_swarmW12LinkMap : Continuous swarmW12LinkMap := by
  have hc : ∀ k : Fin 4, Continuous (fun x : Euc4 => x k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hre : Continuous (fun x : Euc4 => x 0 ^ 2 + (x 2 + (100 : ℝ)) ^ 2 + x 3 ^ 2 - (999 / 10 : ℝ) ^ 2) :=
    ((((hc 0).pow 2).add (((hc 2).add continuous_const).pow 2)).add ((hc 3).pow 2)).sub continuous_const
  have him : Continuous (fun x : Euc4 => x 1 - (1 / 4 : ℝ)) := (hc 1).sub continuous_const
  exact Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)

lemma swarmW12LinkMap_eq_zero_iff (x : Euc4) :
    swarmW12LinkMap x = 0 ↔
      x 1 = 1 / 4 ∧ x 0 ^ 2 + (x 2 + 100) ^ 2 + x 3 ^ 2 = (999 / 10 : ℝ) ^ 2 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [swarmW12LinkMap, Complex.zero_re, Complex.zero_im] at hre him
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, hsq⟩
    apply Complex.ext <;> simp [swarmW12LinkMap, h1, hsq]

/-- On ALL of `witnessDisc0.core`, `Re(Φ_link) > 0` strictly (`≥ 3.99`). -/
lemma swarmW12LinkMap_re_pos_on_disc0 (u : ClosedD2) :
    0 < (swarmW12LinkMap (witnessDisc0.core u)).re := by
  rw [witnessDisc0_core_eq]
  change 0 < (u : Euc 2) 0 ^ 2 + (0 + 100 : ℝ) ^ 2 + 0 ^ 2 - (999 / 10 : ℝ) ^ 2
  nlinarith [sq_nonneg ((u : Euc 2) 0)]

/-- On ALL of `witnessDisc1.core`, `Φ_link` avoids the nonnegative real ray `[0, ∞)`. -/
lemma swarmW12LinkMap_not_nonneg_real_on_disc1 (u : ClosedD2) :
    ¬ (0 ≤ (swarmW12LinkMap (witnessDisc1.core u)).re ∧
       (swarmW12LinkMap (witnessDisc1.core u)).im = 0) := by
  have hcore : witnessDisc1.core u =
      WithLp.toLp 2 ![(u : Euc 2) 0, (u : Euc 2) 1, (u : Euc 2) 1 ^ 2 - 1 / 4, (u : Euc 2) 0] := by
    ext i; fin_cases i <;>
      simp [witnessDisc1, FramedImmersedDisc.core, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4]
  rintro ⟨hre, him⟩
  rw [hcore] at hre him
  have hu1 : (u : Euc 2) 1 = 1 / 4 := by
    change (u : Euc 2) 1 - 1 / 4 = 0 at him; linarith
  have hu0_sq : (u : Euc 2) 0 ^ 2 ≤ 1 := by
    have h1 := norm_le_one_of_closedD2 u
    have hsq := EuclideanSpace.norm_sq_eq (u : Euc 2)
    rw [Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [norm_nonneg (u : Euc 2), sq_nonneg ((u : Euc 2) 1)]
  change 0 ≤ (u : Euc 2) 0 ^ 2 + ((u : Euc 2) 1 ^ 2 - 1 / 4 + 100) ^ 2 + (u : Euc 2) 0 ^ 2 -
      (999 / 10 : ℝ) ^ 2 at hre
  rw [hu1] at hre
  nlinarith

lemma swarmW12LinkMap_xPos_im :
    (swarmW12LinkMap (witnessDisc0.core xPosEuc4)).im < 0 := by
  rw [witnessDisc0_core_eq]
  change (xPosEuc4 : Euc 2) 1 - 1 / 4 < 0
  simp [xPosEuc4]; norm_num

lemma swarmW12LinkMap_xNeg_im :
    0 < (swarmW12LinkMap (witnessDisc0.core xNegEuc4)).im := by
  rw [witnessDisc0_core_eq]
  change 0 < (xNegEuc4 : Euc 2) 1 - 1 / 4
  simp [xNegEuc4]; norm_num

/-- **Standalone 4D Topological/Homological Linking Obstruction**:
Let `G_link = {x : Euc4 | swarmW12LinkMap x = 0}` be the round 2-sphere of radius `999/10` in
`{x₁ = 1/4}` centered at `(0, 1/4, -100, 0)`. For ANY continuous disc `W : C(ClosedD2, Euc4)`
whose boundary loop is homotopic in `Euc4 \ G_link` to a Whitney circle traversing
`witnessDisc0.core` on `[0, 1/2]` and `witnessDisc1.core` on `[1/2, 1]` between the two double
points `{p_+, p_-}`, `Set.range W` MUST intersect `G_link`. -/
theorem swarmW12_model_whitney_disc_hits_linking_sphere
    (H : ℝ × ℝ → Euc4)
    (hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hH_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = H (s, 1))
    (hH_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) = H (0, 0))
    (hFirst : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), H (1, t) ∈ Set.range witnessDisc0.core)
    (hSecond : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, H (1, t) ∈ Set.range witnessDisc1.core)
    (hEndpoints : (H (1, 0) = witnessDisc0.core xPosEuc4 ∧ H (1, 1 / 2) = witnessDisc0.core xNegEuc4) ∨
      (H (1, 0) = witnessDisc0.core xNegEuc4 ∧ H (1, 1 / 2) = witnessDisc0.core xPosEuc4)) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, swarmW12LinkMap (H (s, t)) = 0 := by
  by_contra hAvoid
  push Not at hAvoid
  rcases hEndpoints with ⟨h0, hhalf⟩ | ⟨h0, hhalf⟩
  · exact not_nullhomotopic_two_slit_loop_complex (fun p => swarmW12LinkMap (H p))
      (continuous_swarmW12LinkMap.comp_continuousOn hH_cont)
      hAvoid
      (fun s hs => congrArg swarmW12LinkMap (hH_per s hs))
      (fun t ht => congrArg swarmW12LinkMap (hH_const t ht))
      (fun t ht => by obtain ⟨u, hu⟩ := hFirst t ht; rw [← hu]; exact swarmW12LinkMap_re_pos_on_disc0 u)
      (fun t ht => by obtain ⟨u, hu⟩ := hSecond t ht; rw [← hu]; exact swarmW12LinkMap_not_nonneg_real_on_disc1 u)
      (by rw [h0]; exact swarmW12LinkMap_xPos_im)
      (by rw [hhalf]; exact swarmW12LinkMap_xNeg_im)
  · let rev : ℝ → ℝ := fun t => if t ≤ 1 / 2 then 1 / 2 - t else 3 / 2 - t
    have hrev_cont : ContinuousOn (fun p : ℝ × ℝ => H (p.1, rev p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hU : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 =
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) ∪
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1) := by
        ext ⟨s, t⟩; simp only [mem_prod, mem_union, mem_Icc]
        constructor
        · rintro ⟨hs, ht0, ht1⟩
          rcases le_or_gt t (1 / 2) with h | h
          · exact Or.inl ⟨hs, ht0, h⟩
          · exact Or.inr ⟨hs, h.le, ht1⟩
        · rintro (⟨hs, ht0, ht1⟩ | ⟨hs, ht0, ht1⟩) <;> exact ⟨hs, by linarith, by linarith⟩
      rw [hU]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
        (isClosed_Icc.prod isClosed_Icc)
      · have hmap : ContinuousOn (fun p : ℝ × ℝ => (p.1, (1 / 2 : ℝ) - p.2))
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) :=
          continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd)
        refine (hH_cont.comp hmap fun p hp =>
          ⟨hp.1, by linarith [hp.2.1, hp.2.2], by linarith [hp.2.1, hp.2.2]⟩).congr ?_
        intro p hp; dsimp [rev]; simp only [hp.2.2, ↓reduceIte]
      · have hmap : ContinuousOn (fun p : ℝ × ℝ => (p.1, (3 / 2 : ℝ) - p.2))
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1) :=
          continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd)
        refine (hH_cont.comp hmap fun p hp =>
          ⟨hp.1, by linarith [hp.2.1, hp.2.2], by linarith [hp.2.1, hp.2.2]⟩).congr ?_
        intro p hp; dsimp [rev]
        by_cases hle : p.2 ≤ 1 / 2
        · have heq : p.2 = 1 / 2 := le_antisymm hle hp.2.1
          simp only [hle, ↓reduceIte]; rw [heq]
          norm_num; exact hH_per p.1 hp.1
        · simp only [hle, ↓reduceIte]
    have hrev_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, rev t ∈ Set.Icc (0 : ℝ) 1 := fun t ht => by
      dsimp [rev]; split_ifs with h
      · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · exact ⟨by linarith [ht.2], by linarith⟩
    exact not_nullhomotopic_two_slit_loop_complex (fun p => swarmW12LinkMap (H (p.1, rev p.2)))
      (continuous_swarmW12LinkMap.comp_continuousOn hrev_cont)
      (fun s hs t ht => hAvoid s hs (rev t) (hrev_mem t ht))
      (fun s hs => by dsimp [rev]; norm_num)
      (fun t ht => by
        have h1 := hH_const (rev t) (hrev_mem t ht)
        have h2 := hH_const (rev 0) (hrev_mem 0 (left_mem_Icc.mpr zero_le_one))
        exact congrArg swarmW12LinkMap (h1.trans h2.symm))
      (fun t ht => by
        have hrt : rev t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
          dsimp [rev]; simp only [ht.2, ↓reduceIte]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        obtain ⟨u, hu⟩ := hFirst (rev t) hrt
        rw [← hu]; exact swarmW12LinkMap_re_pos_on_disc0 u)
      (fun t ht => by
        by_cases hle : t ≤ 1 / 2
        · have heq : t = 1 / 2 := le_antisymm hle ht.1
          subst heq
          have hrt : rev (1 / 2) = 0 := by dsimp [rev]; norm_num
          rw [hrt, hH_per 1 (right_mem_Icc.mpr zero_le_one)]
          obtain ⟨u, hu⟩ := hSecond 1 (right_mem_Icc.mpr (by norm_num))
          rw [← hu]; exact swarmW12LinkMap_not_nonneg_real_on_disc1 u
        · have hrt : rev t ∈ Set.Icc (1 / 2 : ℝ) 1 := by
            dsimp [rev]; simp only [hle, ↓reduceIte]
            exact ⟨by linarith [ht.2], by linarith⟩
          obtain ⟨u, hu⟩ := hSecond (rev t) hrt
          rw [← hu]; exact swarmW12LinkMap_not_nonneg_real_on_disc1 u)
      (by
        have hr0 : rev 0 = 1 / 2 := by dsimp [rev]; norm_num
        rw [hr0, hhalf]; exact swarmW12LinkMap_xPos_im)
      (by
        have hrh : rev (1 / 2) = 0 := by dsimp [rev]; norm_num
        rw [hrh, h0]; exact swarmW12LinkMap_xNeg_im)

end LinkingMap4D


end Poincare4DModern.Core
