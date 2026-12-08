import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50B1_TorusTopExitPolar4D

/-! Top exit frame adapter (`G_flat`): connects a flat product cross-section
`(τ_star + c_sgn * δ_v * w₁, φ_star + δ_v * w₀, r_bot)` smoothly onto `G_pol`'s
`‖u‖ = 1` curved face at polar radius `R₁ = 1 + d + Δ`, with `r > r_bot` and
`cdx25B2_exitPolarSq > R₁²` strictly on `openAnnulus`. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Step 2 (Flat-to-curved straightening `G_flat`)**: connects a flat product cross-section
at radius `r_bot = 1 + ε_s - ε_t0 * (R₁ + Δ)` smoothly onto the curved arc at radius `R₁ = 1 + d + Δ`
(at `‖u‖ = 3/2`), with `cdx25B2_exitPolarSq > R₁²` strictly on `openAnnulus` and `r > r_bot` strictly! -/
theorem cdx25B2_topExit_flat_to_polar_tube4D
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 d Δ σ_max : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    (hd0 : 0 < d) (hΔ0 : 0 < Δ) (hσm0 : 0 < σ_max) (hσm1 : σ_max ≤ 1)
    (hα_lo : -(1 / 2 : ℝ) < τ_star - ε_t1 * (1 + d + Δ))
    (hα_hi : τ_star + ε_t1 * (1 + d + Δ) < Real.pi)
    (hψ_bd : |φ_star| + (1 / 8 : ℝ) * σ_max < 1 / 2)
    (hr_lo : 1 / 2 < 1 + ε_s - ε_t0 * (1 + d + 2 * Δ))
    (hr_hi : 1 + ε_s < 2) (hR1_le : 1 + d + Δ ≤ 2) :
    let c_sgn : ℝ := cdx25B2_shellSgn sgn
    let R₁ : ℝ := 1 + d + Δ
    let r_bot : ℝ := 1 + ε_s - ε_t0 * (R₁ + Δ)
    ∃ σ' : ℝ, 0 < σ' ∧ σ' ≤ σ_max ∧
      let δ_v : ℝ := ε_t1 * R₁ * ((1 / 8 : ℝ) * σ')
      ∃ A : Cdx25B2RegularAnnulus Euc4,
        (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ_star + c_sgn * δ_v * q.1.2.1 1,
                             φ_star + δ_v * q.1.2.1 0],
             r_bot • rotAngle2D s_star (s2bPinch2D q.1.1.1)))) ∧
        (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ_star + c_sgn * ε_t1 * R₁ * Real.sin ((1 / 8 : ℝ) * σ' * q.1.2.1 1),
                             φ_star + ((1 / 8 : ℝ) * σ') * q.1.2.1 0],
             (1 + ε_s - ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ' * q.1.2.1 1)) •
               rotAngle2D s_star (s2bPinch2D q.1.1.1)))) ∧
        (∀ z ∈ cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
          |α - τ_star| ≤ ε_t1 * R₁ * ((1 / 8 : ℝ) * σ') ∧
          |ψ - φ_star| ≤ max δ_v ((1 / 8 : ℝ) * σ') ∧
          r_bot ≤ ‖v‖ ∧
          ‖v‖ ≤ 1 + ε_s - ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ') ∧
          (z ∈ cdx25B_openAnnulus →
            R₁ ^ 2 < cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α ‖v‖) ∧
          A.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
  intro c_sgn R₁ r_bot
  obtain ⟨M_st, hMst0, hMst_bd⟩ := SwarmV5Close.v5c_deriv_smoothTransition_bound
  have hMst : 1 ≤ max 1 M_st := le_max_left _ _
  let M : ℝ := max 1 M_st
  have hM_bd : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := fun t => (hMst_bd t).trans (le_max_right _ _)
  have hR1_pos : 0 < R₁ := by dsimp [R₁]; linarith
  have hM_pos : 0 < M := by linarith
  -- Choose `σ' ≤ σ_max` small enough that `(4 * M * R₁ / Δ) * ((σ' / 8) ^ 4) ≤ 1 / 4` and `(σ' / 8) * 2 ≤ 1 / 2`:
  let σ' : ℝ := min σ_max (min (1 / 2) (Δ / (16 * M * R₁)))
  have hσ'0 : 0 < σ' := lt_min hσm0 (lt_min (by norm_num) (by positivity))
  have hσ'_le : σ' ≤ σ_max := min_le_left _ _
  have hσ'_half : σ' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ'_small : σ' ≤ Δ / (16 * M * R₁) := (min_le_right _ _).trans (min_le_right _ _)
  have hσ'_16MR : 16 * M * R₁ * σ' ≤ Δ := by
    have := (le_div_iff₀ (show 0 < 16 * M * R₁ by positivity)).mp hσ'_small; linarith
  let δ_v : ℝ := ε_t1 * R₁ * ((1 / 8 : ℝ) * σ')
  have hδv0 : 0 < δ_v := by dsimp [δ_v]; have := hp.hεt1_pos; positivity
  have hc_abs : |c_sgn| = 1 := cdx25B2_shellSgn_abs sgn
  have hc_ne : c_sgn ≠ 0 := fun h => by rw [h, abs_zero] at hc_abs; norm_num at hc_abs
  have hc_sq : c_sgn ^ 2 = 1 := by have := sq_abs c_sgn; rw [hc_abs] at this; linarith
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * (t - 1))
  let wψ : ℝ → ℝ := fun t => δ_v + ((1 / 8 : ℝ) * σ' - δ_v) * χ t
  have hwψ_pos (t : ℝ) : 0 < wψ t := by
    dsimp [wψ, χ]
    have h0 := Real.smoothTransition.nonneg (2 * (t - 1))
    have h1 := Real.smoothTransition.le_one (2 * (t - 1))
    rcases le_total δ_v ((1 / 8 : ℝ) * σ') with h | h <;> nlinarith
  have hwψ_le (t : ℝ) : wψ t ≤ max δ_v ((1 / 8 : ℝ) * σ') := by
    dsimp [wψ, χ]
    have h0 := Real.smoothTransition.nonneg (2 * (t - 1))
    have h1 := Real.smoothTransition.le_one (2 * (t - 1))
    rcases le_total δ_v ((1 / 8 : ℝ) * σ') with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  let rtop : ℝ → ℝ := fun y => 1 + ε_s - ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ' * y)
  have hrtop_diff (y : ℝ) : ε_t0 * Δ ≤ rtop y - r_bot := by
    have h1 : ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ' * y) ≤ ε_t0 * R₁ :=
      mul_le_of_le_one_right (mul_pos hp.hεt0_pos hR1_pos).le (Real.cos_le_one _)
    dsimp [rtop, r_bot]; linarith
  let G : Euc 3 → Euc 3 := fun p =>
    let x := (1 / 8 : ℝ) * σ' * p 2
    WithLp.toLp 2 ![τ_star + c_sgn * ε_t1 * R₁ * ((1 - χ (p 0)) * x + χ (p 0) * Real.sin x),
      φ_star + wψ (p 0) * p 1,
      r_bot + (rtop (p 2) - r_bot) * (2 * (p 0 - 1))]
  let U_3 : Set (Euc 3) := {p : Euc 3 | 1 / 2 < p 0 ∧ p 0 < 2 ∧ |p 2| < 2 ∧
    -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
    |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2}
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hχ_cd : ContDiff ℝ ∞ (fun p : Euc 3 => χ (p 0)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (hp0.sub contDiff_const))
  have hwψ_cd : ContDiff ℝ ∞ (fun p : Euc 3 => wψ (p 0)) :=
    contDiff_const.add (contDiff_const.mul hχ_cd)
  have hrtop_cd : ContDiff ℝ ∞ (fun p : Euc 3 => rtop (p 2)) :=
    contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hp2)))
  have hG_cd : ContDiff ℝ ∞ G :=
    cdx25B2_euc3_mk_contDiff
      (contDiff_const.add (contDiff_const.mul
        (((contDiff_const.sub hχ_cd).mul (contDiff_const.mul hp2)).add
          (hχ_cd.mul (Real.contDiff_sin.comp (contDiff_const.mul hp2))))))
      (contDiff_const.add (hwψ_cd.mul hp1))
      (contDiff_const.add ((hrtop_cd.sub contDiff_const).mul (contDiff_const.mul (hp0.sub contDiff_const))))
  have hU3_open : IsOpen U_3 := by
    have hg0 : Continuous (fun p => (G p) 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cd.continuous
    have hg1 : Continuous (fun p => (G p) 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hG_cd.continuous
    have hg2 : Continuous (fun p => (G p) 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cd.continuous
    exact (isOpen_lt continuous_const hp0.continuous).inter
      ((isOpen_lt hp0.continuous continuous_const).inter
        ((isOpen_lt hp2.continuous.abs continuous_const).inter
          ((isOpen_lt continuous_const hg0).inter
            ((isOpen_lt hg0 continuous_const).inter
              ((isOpen_lt hg1.abs continuous_const).inter
                ((isOpen_lt continuous_const hg2).inter (isOpen_lt hg2 continuous_const)))))))
  have hEval : ∀ p : Euc 3, 1 ≤ p 0 → p 0 ≤ 3 / 2 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
      |(G p) 0 - τ_star| ≤ ε_t1 * R₁ * ((1 / 8 : ℝ) * σ') ∧
      |(G p) 1 - φ_star| ≤ max δ_v ((1 / 8 : ℝ) * σ') ∧
      r_bot ≤ (G p) 2 ∧
      (G p) 2 ≤ 1 + ε_s - ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ') ∧
      (1 < p 0 → r_bot < (G p) 2) ∧
      (p 0 < 3 / 2 → R₁ ^ 2 < cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 ((G p) 0) ((G p) 2)) := fun p h0a h0b h12 => by
    have h1 : |p 1| ≤ 1 := by nlinarith [sq_abs (p 1), sq_nonneg (p 2), abs_nonneg (p 1)]
    have h2 : |p 2| ≤ 1 := by nlinarith [sq_abs (p 2), sq_nonneg (p 1), abs_nonneg (p 2)]
    let x := (1 / 8 : ℝ) * σ' * p 2
    have hx_le : |x| ≤ (1 / 8 : ℝ) * σ' := by
      dsimp [x]; rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) h2
    have hx1 : |x| ≤ 1 := hx_le.trans (by linarith)
    have hχ0 : 0 ≤ χ (p 0) := Real.smoothTransition.nonneg (2 * (p 0 - 1))
    have hχ1 : χ (p 0) ≤ 1 := Real.smoothTransition.le_one (2 * (p 0 - 1))
    have hCosLo : Real.cos ((1 / 8 : ℝ) * σ') ≤ Real.cos x := by
      rw [← Real.cos_abs x]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩
        ⟨by positivity, by linarith [Real.pi_gt_three]⟩ hx_le
    have hCosPos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, (abs_le.mp hx_le).1],
        by linarith [Real.pi_gt_three, (abs_le.mp hx_le).2]⟩
    have hrtop_le : rtop (p 2) ≤ 1 + ε_s - ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ') := by
      have := mul_le_mul_of_nonneg_left hCosLo (mul_pos hp.hεt0_pos hR1_pos).le
      dsimp [rtop]; linarith
    have hDiffPos : 0 < rtop (p 2) - r_bot := lt_of_lt_of_le (mul_pos hp.hεt0_pos hΔ0) (hrtop_diff (p 2))
    refine ⟨?_, ?_, ?_, ?_, fun hlt => ?_, fun hlt => ?_⟩
    · change |τ_star + c_sgn * ε_t1 * R₁ * ((1 - χ (p 0)) * x + χ (p 0) * Real.sin x) - τ_star| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_mul, abs_mul, hc_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos hR1_pos]
      have hconv : |(1 - χ (p 0)) * x + χ (p 0) * Real.sin x| ≤ |x| := by
        calc |(1 - χ (p 0)) * x + χ (p 0) * Real.sin x|
            ≤ |(1 - χ (p 0)) * x| + |χ (p 0) * Real.sin x| := abs_add_le _ _
          _ = (1 - χ (p 0)) * |x| + χ (p 0) * |Real.sin x| := by
              rw [abs_mul (1 - χ (p 0)) x, abs_mul (χ (p 0)) (Real.sin x),
                abs_of_nonneg (by linarith), abs_of_nonneg hχ0]
          _ ≤ (1 - χ (p 0)) * |x| + χ (p 0) * |x| := by nlinarith [Real.abs_sin_le_abs (x := x)]
          _ = |x| := by ring
      exact mul_le_mul_of_nonneg_left (hconv.trans hx_le) (mul_pos hp.hεt1_pos hR1_pos).le
    · change |φ_star + wψ (p 0) * p 1 - φ_star| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (hwψ_pos _)]
      exact (mul_le_of_le_one_right (hwψ_pos _).le h1).trans (hwψ_le _)
    · change r_bot ≤ r_bot + (rtop (p 2) - r_bot) * (2 * (p 0 - 1)); nlinarith
    · change r_bot + (rtop (p 2) - r_bot) * (2 * (p 0 - 1)) ≤ _; nlinarith
    · change r_bot < r_bot + (rtop (p 2) - r_bot) * (2 * (p 0 - 1)); nlinarith
    · unfold cdx25B2_exitPolarSq
      have hA_eq : ((G p) 0 - τ_star) / ε_t1 = c_sgn * R₁ * ((1 - χ (p 0)) * x + χ (p 0) * Real.sin x) := by
        change (τ_star + c_sgn * ε_t1 * R₁ * ((1 - χ (p 0)) * x + χ (p 0) * Real.sin x) - τ_star) / ε_t1 = _
        field_simp [hp.hεt1_pos.ne']; ring
      have hA_ge : (R₁ * Real.sin x) ^ 2 ≤ (((G p) 0 - τ_star) / ε_t1) ^ 2 := by
        rw [hA_eq]
        have hcs : (c_sgn * R₁ * ((1 - χ (p 0)) * x + χ (p 0) * Real.sin x)) ^ 2 =
            R₁ ^ 2 * ((1 - χ (p 0)) * x + χ (p 0) * Real.sin x) ^ 2 := by
          calc _ = c_sgn ^ 2 * (R₁ ^ 2 * ((1 - χ (p 0)) * x + χ (p 0) * Real.sin x) ^ 2) := by ring
            _ = _ := by rw [hc_sq, one_mul]
        rw [hcs]
        have hsin_ge := cdx25B2_abs_convex_sin_ge hx1 hχ0 hχ1
        have hsq : (Real.sin x) ^ 2 ≤ ((1 - χ (p 0)) * x + χ (p 0) * Real.sin x) ^ 2 := by
          nlinarith [sq_abs (Real.sin x), sq_abs ((1 - χ (p 0)) * x + χ (p 0) * Real.sin x), abs_nonneg (Real.sin x)]
        nlinarith [sq_nonneg R₁]
      have hr_lt : (G p) 2 < rtop (p 2) := by
        change r_bot + (rtop (p 2) - r_bot) * (2 * (p 0 - 1)) < rtop (p 2); nlinarith
      have hB_gt : R₁ * Real.cos x < (1 + ε_s - (G p) 2) / ε_t0 := by
        rw [lt_div_iff₀ hp.hεt0_pos]; dsimp [rtop] at hr_lt; linarith
      have hB_sq : (R₁ * Real.cos x) ^ 2 < ((1 + ε_s - (G p) 2) / ε_t0) ^ 2 := by
        nlinarith [mul_pos hR1_pos hCosPos]
      have hsum : (R₁ * Real.sin x) ^ 2 + (R₁ * Real.cos x) ^ 2 = R₁ ^ 2 := by
        calc _ = R₁ ^ 2 * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
          _ = R₁ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      linarith
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    rintro p ⟨h0a, h0b, h12⟩
    have h2 : |p 2| ≤ 1 := by nlinarith [sq_abs (p 2), sq_nonneg (p 1), abs_nonneg (p 2)]
    obtain ⟨hb1, hb2, hb3, hb4, _, _⟩ := hEval p h0a h0b h12
    have hδv_le : δ_v ≤ (1 / 8 : ℝ) * σ' := by
      dsimp [δ_v]
      have hR_le : ε_t1 * R₁ ≤ 1 := by
        have h1 := hp.hεt1_le; have h2' := hp.hεs_le
        dsimp [R₁]; nlinarith [hp.hεt1_pos, hR1_pos, hR1_le]
      nlinarith [show (0 : ℝ) < (1 / 8 : ℝ) * σ' by positivity]
    have hψabs : |(G p) 1| < 1 / 2 := by
      have ht := abs_add_le ((G p) 1 - φ_star) φ_star; rw [sub_add_cancel] at ht
      have hmax : max δ_v ((1 / 8 : ℝ) * σ') ≤ (1 / 8 : ℝ) * σ_max :=
        max_le (hδv_le.trans (by linarith)) (by linarith)
      linarith
    have hCosPos : 0 < Real.cos ((1 / 8 : ℝ) * σ') :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hα_s : ε_t1 * R₁ * ((1 / 8 : ℝ) * σ') ≤ ε_t1 * R₁ :=
      mul_le_of_le_one_right (mul_pos hp.hεt1_pos hR1_pos).le (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith [(abs_le.mp hb1).1],
      by linarith [(abs_le.mp hb1).2], hψabs, by linarith [hr_lo],
      by have := mul_pos (mul_pos hp.hεt0_pos hR1_pos) hCosPos; linarith⟩
  -- Derivative bijectivity and global injectivity via sharp `O(σ'⁴)` diagonal dominance!
  have hχ_deriv_le (t : ℝ) : |deriv χ t| ≤ 2 * M := by
    have hd : HasDerivAt χ (deriv Real.smoothTransition (2 * (t - 1)) * 2) t := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * (s - 1)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul (2 : ℝ)
      have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      exact (hst.differentiable (by simp) _).hasDerivAt.comp t h1
    rw [hd.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hM_bd (2 * (t - 1))]
  have hG_bij : ∀ p ∈ U_3, Bijective (fderiv ℝ G p) := fun p hpU => by
    suffices hinj : Injective (fderiv ℝ G p) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul ℝ v)
    have hγ : HasDerivAt (fun t : ℝ => G (p + t • v)) 0 0 := by
      have h1 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by
        simpa using (hG_cd.differentiable (by simp) p).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => G (p + t • v)) (fderiv ℝ G p v) 0 := h1.comp_hasDerivAt 0 hline
      rwa [hv] at h2
    let x := (1 / 8 : ℝ) * σ' * p 2
    have hx_le : |x| ≤ (1 / 4 : ℝ) * σ' := by
      dsimp [x]; rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [hpU.2.2.1]
    have hx1 : |x| ≤ 1 := hx_le.trans (by linarith)
    have hχ0 : 0 ≤ χ (p 0) := Real.smoothTransition.nonneg (2 * (p 0 - 1))
    have hχ1 : χ (p 0) ≤ 1 := Real.smoothTransition.le_one (2 * (p 0 - 1))
    have hCos_half : (1 / 2 : ℝ) ≤ Real.cos x := by
      have h1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
      rw [← h1, ← Real.cos_abs x]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_gt_three])
    -- Partial derivatives in `(v 0, v 2)`:
    have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
    have h2d : HasDerivAt (fun t : ℝ => p 2 + t * v 2) (v 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)).congr_deriv (one_mul _)
    have hχt : HasDerivAt (fun t : ℝ => χ (p 0 + t * v 0)) (deriv χ (p 0) * v 0) 0 := by
      have hcd : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
      have h1 : HasDerivAt χ (deriv χ (p 0)) (p 0 + (0 : ℝ) * v 0) := by
        rw [zero_mul, add_zero]; exact (hcd.differentiable (by simp) (p 0)).hasDerivAt
      exact h1.comp 0 h0d
    have hxt : HasDerivAt (fun t : ℝ => (1 / 8 : ℝ) * σ' * (p 2 + t * v 2)) ((1 / 8 : ℝ) * σ' * v 2) 0 :=
      h2d.const_mul ((1 / 8 : ℝ) * σ')
    have hsint : HasDerivAt (fun t : ℝ => Real.sin ((1 / 8 : ℝ) * σ' * (p 2 + t * v 2)))
        (Real.cos x * ((1 / 8 : ℝ) * σ' * v 2)) 0 := by
      have h0 : (1 / 8 : ℝ) * σ' * (p 2 + (0 : ℝ) * v 2) = x := by simp [x]
      rw [← h0]; exact (Real.hasDerivAt_sin _).comp 0 hxt
    have hcost : HasDerivAt (fun t : ℝ => Real.cos ((1 / 8 : ℝ) * σ' * (p 2 + t * v 2)))
        (-Real.sin x * ((1 / 8 : ℝ) * σ' * v 2)) 0 := by
      have h0 : (1 / 8 : ℝ) * σ' * (p 2 + (0 : ℝ) * v 2) = x := by simp [x]
      rw [← h0]; exact (Real.hasDerivAt_cos _).comp 0 hxt
    let a_t := deriv χ (p 0) * (Real.sin x - x)
    let a_w := ((1 - χ (p 0)) + χ (p 0) * Real.cos x) * ((1 / 8 : ℝ) * σ')
    let r_t := 2 * (rtop (p 2) - r_bot)
    let r_w := 2 * (p 0 - 1) * (ε_t0 * R₁ * Real.sin x * ((1 / 8 : ℝ) * σ'))
    have ha0 : HasDerivAt (fun t : ℝ => (G (p + t • v)) 0)
        (c_sgn * ε_t1 * R₁ * (a_t * v 0 + a_w * v 2)) 0 := by
      have h1 := ((hχt.const_sub 1).mul hxt).add (hχt.mul hsint)
      have h2 := (h1.const_mul (c_sgn * ε_t1 * R₁)).const_add τ_star
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [G])).congr_deriv ?_
      dsimp [a_t, a_w, x]; simp only [zero_mul, add_zero]; ring
    have hb0 : HasDerivAt (fun t : ℝ => (G (p + t • v)) 0) 0 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ
    have ha2 : HasDerivAt (fun t : ℝ => (G (p + t • v)) 2) (r_t * v 0 + r_w * v 2) 0 := by
      have hrt : HasDerivAt (fun t : ℝ => rtop (p 2 + t * v 2) - r_bot)
          (ε_t0 * R₁ * Real.sin x * ((1 / 8 : ℝ) * σ' * v 2)) 0 := by
        have h1 := ((hcost.const_mul (ε_t0 * R₁)).const_sub (1 + ε_s)).sub_const r_bot
        exact h1.congr_deriv (by ring)
      have h2 := (hrt.mul ((h0d.sub_const 1).const_mul 2)).const_add r_bot
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [G])).congr_deriv ?_
      dsimp [r_t, r_w, rtop]; simp only [zero_mul, add_zero]; ring
    have hb2 : HasDerivAt (fun t : ℝ => (G (p + t • v)) 2) 0 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ
    have heq0 : a_t * v 0 + a_w * v 2 = 0 :=
      (mul_eq_zero.mp (ha0.unique hb0)).resolve_left (mul_ne_zero (mul_ne_zero hc_ne hp.hεt1_pos.ne') hR1_pos.ne')
    have heq2 : r_t * v 0 + r_w * v 2 = 0 := ha2.unique hb2
    have haw_ge : (1 / 2 : ℝ) * ((1 / 8 : ℝ) * σ') ≤ a_w := by
      have hlin : (1 / 2 : ℝ) ≤ (1 - χ (p 0)) + χ (p 0) * Real.cos x := by nlinarith
      exact mul_le_mul_of_nonneg_right hlin (by positivity)
    have hrt_ge : 2 * ε_t0 * Δ ≤ r_t := by dsimp [r_t]; linarith [hrtop_diff (p 2)]
    have hat_le : |a_t| ≤ 2 * M * ((1 / 4 : ℝ) * σ') ^ 3 := by
      dsimp [a_t]
      rw [abs_mul, abs_sub_comm]
      have h1 := hχ_deriv_le (p 0)
      have h2 := (cdx25B2_abs_sub_sin_le_cube hx1).trans (pow_le_pow_left₀ (abs_nonneg x) hx_le 3)
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hrw_le : |r_w| ≤ 2 * ε_t0 * R₁ * ((1 / 4 : ℝ) * σ') * ((1 / 8 : ℝ) * σ') := by
      have hp0_bd : |2 * (p 0 - 1)| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hpU.1, hpU.2.1]
      have hsin_le : |Real.sin x| ≤ (1 / 4 : ℝ) * σ' := Real.abs_sin_le_abs.trans hx_le
      have hrw_abs : |r_w| = |2 * (p 0 - 1)| * (ε_t0 * R₁ * |Real.sin x| * ((1 / 8 : ℝ) * σ')) := by
        calc |r_w| = |2 * (p 0 - 1)| * |ε_t0 * R₁ * Real.sin x * ((1 / 8 : ℝ) * σ')| := abs_mul _ _
          _ = |2 * (p 0 - 1)| * (ε_t0 * R₁ * |Real.sin x| * ((1 / 8 : ℝ) * σ')) := by
              congr 1; rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp.hεt0_pos, abs_of_pos hR1_pos,
                abs_of_pos (show (0 : ℝ) < (1 / 8 : ℝ) * σ' by positivity)]
      rw [hrw_abs]
      have hinner : ε_t0 * R₁ * |Real.sin x| * ((1 / 8 : ℝ) * σ') ≤
          ε_t0 * R₁ * ((1 / 4 : ℝ) * σ') * ((1 / 8 : ℝ) * σ') :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_le (mul_pos hp.hεt0_pos hR1_pos).le) (by positivity)
      have hnn : 0 ≤ ε_t0 * R₁ * |Real.sin x| * ((1 / 8 : ℝ) * σ') := by have := hp.hεt0_pos; positivity
      exact (mul_le_mul hp0_bd hinner hnn (by norm_num)).trans_eq (by ring)
    have hdet_pos : 0 < r_t * a_w - r_w * a_t := by
      have hmain : ε_t0 * Δ * ((1 / 8 : ℝ) * σ') ≤ r_t * a_w := by
        have h1 := mul_le_mul hrt_ge haw_ge (by positivity) (by linarith [mul_pos hp.hεt0_pos hΔ0, hrt_ge])
        linarith
      have herr : |r_w * a_t| ≤ (1 / 2 : ℝ) * (ε_t0 * Δ * ((1 / 8 : ℝ) * σ')) := by
        rw [abs_mul]
        have hnn_rw : 0 ≤ 2 * ε_t0 * R₁ * ((1 / 4 : ℝ) * σ') * ((1 / 8 : ℝ) * σ') := by have := hp.hεt0_pos; positivity
        have h1 := mul_le_mul hrw_le hat_le (abs_nonneg _) hnn_rw
        have hσ4 : σ' ^ 4 ≤ σ' := by
          have hσ1 : σ' ≤ 1 := by linarith
          calc σ' ^ 4 = σ' * (σ' ^ 2 * σ') := by ring
            _ ≤ σ' * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hσ'0.le
            _ = σ' := mul_one _
        have h2 : 2 * ε_t0 * R₁ * ((1 / 4 : ℝ) * σ') * ((1 / 8 : ℝ) * σ') * (2 * M * ((1 / 4 : ℝ) * σ') ^ 3) =
            ε_t0 * ((1 / 8 : ℝ) * σ') * ((1 / 64 : ℝ) * (M * R₁ * σ' ^ 4)) := by ring
        rw [h2] at h1
        have h3 : (1 / 64 : ℝ) * (M * R₁ * σ' ^ 4) ≤ (1 / 2 : ℝ) * Δ := by
          have h3a := mul_le_mul_of_nonneg_left hσ4 (mul_pos hM_pos hR1_pos).le
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hp.hεt0_pos (show (0 : ℝ) < (1 / 8 : ℝ) * σ' by positivity)).le
        linarith
      linarith [(abs_le.mp herr).2, mul_pos (mul_pos hp.hεt0_pos hΔ0) (show (0 : ℝ) < (1 / 8 : ℝ) * σ' by positivity)]
    have hv0 : v 0 = 0 := by
      have h : (r_t * a_w - r_w * a_t) * v 0 = 0 := by
        have h' : (r_t * a_w - r_w * a_t) * v 0 = a_w * (r_t * v 0 + r_w * v 2) - r_w * (a_t * v 0 + a_w * v 2) := by ring
        rw [heq2, heq0] at h'; simpa only [mul_zero, sub_self] using h'
      exact (mul_eq_zero.mp h).resolve_left hdet_pos.ne'
    have hv2 : v 2 = 0 := by
      rw [hv0, mul_zero, zero_add] at heq0
      exact (mul_eq_zero.mp heq0).resolve_left (by linarith [show (0 : ℝ) < (1 / 8 : ℝ) * σ' by positivity])
    have hv1 : v 1 = 0 := by
      have h1d : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)
      have ha1 : HasDerivAt (fun t : ℝ => φ_star + wψ (p 0) * (p 1 + t * v 1)) (wψ (p 0) * v 1) 0 :=
        (h1d.const_mul (wψ (p 0))).const_add φ_star
      have hb1 : HasDerivAt (fun t : ℝ => φ_star + wψ (p 0) * (p 1 + t * v 1)) 0 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp [G, hv0])
      exact (mul_eq_zero.mp (ha1.unique hb1)).resolve_left (hwψ_pos _).ne'
    ext i; fin_cases i <;> assumption
  have hG_inj : InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p hp' q hq' hEq
    have h0 : (G p) 0 = (G q) 0 := congrArg (fun x : Euc 3 => x 0) hEq
    have h1 : (G p) 1 = (G q) 1 := congrArg (fun x : Euc 3 => x 1) hEq
    have h2 : (G p) 2 = (G q) 2 := congrArg (fun x : Euc 3 => x 2) hEq
    have hp2_le : |p 2| ≤ 1 := by nlinarith [sq_abs (p 2), sq_nonneg (p 1), abs_nonneg (p 2), hp'.2.2]
    have hq2_le : |q 2| ≤ 1 := by nlinarith [sq_abs (q 2), sq_nonneg (q 1), abs_nonneg (q 2), hq'.2.2]
    -- Mean-value bounds on `G_2` (gives `|p 0 - q 0| ≤ c_1 * |p 2 - q 2|`) and `G_0` (gives `|p 2 - q 2| ≤ c_2 * |p 0 - q 0|`):
    have hRdiff : |rtop (p 2) - rtop (q 2)| ≤ ε_t0 * R₁ * ((1 / 8 : ℝ) * σ') ^ 2 * |p 2 - q 2| := by
      let xp := (1 / 8 : ℝ) * σ' * p 2; let xq := (1 / 8 : ℝ) * σ' * q 2
      have hxp : |xp| ≤ (1 / 8 : ℝ) * σ' := by
        dsimp [xp]; rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hp2_le
      have hxq : |xq| ≤ (1 / 8 : ℝ) * σ' := by
        dsimp [xq]; rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hq2_le
      have hcos_lip_lt : ∀ {a b : ℝ}, |a| ≤ (1 / 8 : ℝ) * σ' → |b| ≤ (1 / 8 : ℝ) * σ' → a < b →
          |Real.cos a - Real.cos b| ≤ ((1 / 8 : ℝ) * σ') * |a - b| := fun {a b} ha hb hlt => by
        obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope Real.cos (fun s => -Real.sin s) hlt
          Real.continuous_cos.continuousOn (fun s _ => Real.hasDerivAt_cos s)
        have hc_bd : |c| ≤ (1 / 8 : ℝ) * σ' := abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp hb).2]⟩
        have heq : Real.cos b - Real.cos a = (-Real.sin c) * (b - a) := (div_eq_iff (sub_pos.mpr hlt).ne').mp hmv.symm
        rw [abs_sub_comm (Real.cos a), abs_sub_comm a, heq, abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs.trans hc_bd) (abs_nonneg _)
      have hcos_lip : |Real.cos xp - Real.cos xq| ≤ ((1 / 8 : ℝ) * σ') * |xp - xq| := by
        rcases lt_trichotomy xp xq with hlt | h | hgt
        · exact hcos_lip_lt hxp hxq hlt
        · rw [h, sub_self, abs_zero]; positivity
        · rw [abs_sub_comm (Real.cos xp), abs_sub_comm xp]; exact hcos_lip_lt hxq hxp hgt
      have hrt_eq : rtop (p 2) - rtop (q 2) = -(ε_t0 * R₁) * (Real.cos xp - Real.cos xq) := by
        dsimp [rtop, xp, xq]; ring
      have hx_sub : |xp - xq| = (1 / 8 : ℝ) * σ' * |p 2 - q 2| := by
        dsimp [xp, xq]; rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      rw [hrt_eq, abs_mul, abs_neg, abs_of_pos (mul_pos hp.hεt0_pos hR1_pos)]
      calc ε_t0 * R₁ * |Real.cos xp - Real.cos xq|
          ≤ ε_t0 * R₁ * (((1 / 8 : ℝ) * σ') * |xp - xq|) := mul_le_mul_of_nonneg_left hcos_lip (mul_pos hp.hεt0_pos hR1_pos).le
        _ = ε_t0 * R₁ * ((1 / 8 : ℝ) * σ') ^ 2 * |p 2 - q 2| := by rw [hx_sub]; ring
    have hdt_le : 2 * ε_t0 * Δ * |p 0 - q 0| ≤ ε_t0 * R₁ * ((1 / 8 : ℝ) * σ') ^ 2 * |p 2 - q 2| := by
      change r_bot + (rtop (p 2) - r_bot) * (2 * (p 0 - 1)) = r_bot + (rtop (q 2) - r_bot) * (2 * (q 0 - 1)) at h2
      have heq : (rtop (p 2) - r_bot) * (2 * (p 0 - q 0)) = -(rtop (p 2) - rtop (q 2)) * (2 * (q 0 - 1)) := by linarith
      have h1 := congrArg abs heq
      rw [abs_mul (rtop (p 2) - r_bot), abs_mul (2 : ℝ), abs_mul (-(rtop (p 2) - rtop (q 2))), abs_neg,
        abs_of_pos (lt_of_lt_of_le (mul_pos hp.hεt0_pos hΔ0) (hrtop_diff (p 2))),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by linarith [hq'.1] : 0 ≤ 2 * (q 0 - 1))] at h1
      have hq20 : 2 * (q 0 - 1) ≤ 1 := by linarith [hq'.2.1]
      have h1' : 2 * ε_t0 * Δ * |p 0 - q 0| ≤ (rtop (p 2) - r_bot) * (2 * |p 0 - q 0|) := by
        have := mul_le_mul_of_nonneg_right (hrtop_diff (p 2)) (mul_nonneg zero_le_two (abs_nonneg (p 0 - q 0)))
        linarith
      have h2' : |rtop (p 2) - rtop (q 2)| * (2 * (q 0 - 1)) ≤ |rtop (p 2) - rtop (q 2)| :=
        mul_le_of_le_one_right (abs_nonneg _) hq20
      linarith
    -- Next bound `|p 2 - q 2|` from `h0`:
    let F_a : ℝ → ℝ → ℝ := fun t y => (1 - χ t) * ((1 / 8 : ℝ) * σ' * y) + χ t * Real.sin ((1 / 8 : ℝ) * σ' * y)
    have hFa_eq : F_a (p 0) (p 2) = F_a (q 0) (q 2) := by
      simp only [G, Matrix.cons_val_zero] at h0
      dsimp only [F_a]
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc_ne hp.hεt1_pos.ne') hR1_pos.ne') (by linarith)
    have hFa_y_lt : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → a < b →
        (1 / 2 : ℝ) * ((1 / 8 : ℝ) * σ') * |b - a| ≤ |F_a (p 0) b - F_a (p 0) a| := fun {a b} ha hb hlt => by
      have h1 : ∀ y : ℝ, HasDerivAt (F_a (p 0)) (((1 - χ (p 0)) + χ (p 0) * Real.cos ((1 / 8 : ℝ) * σ' * y)) * ((1 / 8 : ℝ) * σ')) y := fun y => by
        have hy : HasDerivAt (fun s : ℝ => (1 / 8 : ℝ) * σ' * s) ((1 / 8 : ℝ) * σ') y := by
          simpa using (hasDerivAt_id y).const_mul ((1 / 8 : ℝ) * σ')
        have hs : HasDerivAt (fun s : ℝ => Real.sin ((1 / 8 : ℝ) * σ' * s)) (Real.cos ((1 / 8 : ℝ) * σ' * y) * ((1 / 8 : ℝ) * σ')) y :=
          (Real.hasDerivAt_sin _).comp y hy
        exact ((hy.const_mul (1 - χ (p 0))).add (hs.const_mul (χ (p 0)))).congr_deriv (by ring)
      obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope (F_a (p 0)) _ hlt
        (fun y _ => (h1 y).continuousAt.continuousWithinAt) (fun y _ => h1 y)
      have heq : F_a (p 0) b - F_a (p 0) a =
          (((1 - χ (p 0)) + χ (p 0) * Real.cos ((1 / 8 : ℝ) * σ' * c)) * ((1 / 8 : ℝ) * σ')) * (b - a) :=
        (div_eq_iff (sub_pos.mpr hlt).ne').mp hmv.symm
      have hc_bd : |(1 / 8 : ℝ) * σ' * c| ≤ (1 / 8 : ℝ) * σ' := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp hb).2]⟩)
      have hCos_half : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * σ' * c) := by
        rw [← Real.cos_pi_div_three, ← Real.cos_abs ((1 / 8 : ℝ) * σ' * c)]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_gt_three])
      have hχ0 : 0 ≤ χ (p 0) := Real.smoothTransition.nonneg (2 * (p 0 - 1))
      have hχ1 : χ (p 0) ≤ 1 := Real.smoothTransition.le_one (2 * (p 0 - 1))
      have hge : (1 / 2 : ℝ) * ((1 / 8 : ℝ) * σ') ≤
          ((1 - χ (p 0)) + χ (p 0) * Real.cos ((1 / 8 : ℝ) * σ' * c)) * ((1 / 8 : ℝ) * σ') :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      rw [heq, abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) hge)]
      exact mul_le_mul_of_nonneg_right hge (abs_nonneg _)
    have hFa_y : (1 / 2 : ℝ) * ((1 / 8 : ℝ) * σ') * |p 2 - q 2| ≤ |F_a (p 0) (p 2) - F_a (p 0) (q 2)| := by
      rcases lt_trichotomy (q 2) (p 2) with hlt | h | hgt
      · exact hFa_y_lt hq2_le hp2_le hlt
      · rw [h, sub_self, abs_zero, mul_zero]; exact abs_nonneg _
      · rw [abs_sub_comm (p 2), abs_sub_comm (F_a (p 0) (p 2))]; exact hFa_y_lt hp2_le hq2_le hgt
    have hFa_t : |F_a (q 0) (q 2) - F_a (p 0) (q 2)| ≤ 2 * M * ((1 / 8 : ℝ) * σ') ^ 3 * |p 0 - q 0| := by
      have heq : F_a (q 0) (q 2) - F_a (p 0) (q 2) =
          (χ (p 0) - χ (q 0)) * ((1 / 8 : ℝ) * σ' * q 2 - Real.sin ((1 / 8 : ℝ) * σ' * q 2)) := by
        dsimp [F_a]; ring
      have hχ_lip_lt : ∀ {a b : ℝ}, a < b → |χ b - χ a| ≤ 2 * M * |b - a| := fun {a b} hlt => by
        have hcd : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
        obtain ⟨c, _, hmv⟩ := exists_hasDerivAt_eq_slope χ (deriv χ) hlt hcd.continuous.continuousOn
          (fun s _ => (hcd.differentiable (by simp) s).hasDerivAt)
        have he : χ b - χ a = deriv χ c * (b - a) := (div_eq_iff (sub_pos.mpr hlt).ne').mp hmv.symm
        rw [he, abs_mul]; exact mul_le_mul_of_nonneg_right (hχ_deriv_le c) (abs_nonneg _)
      have hχ_lip : |χ (p 0) - χ (q 0)| ≤ 2 * M * |p 0 - q 0| := by
        rcases lt_trichotomy (q 0) (p 0) with hlt | h | hgt
        · exact hχ_lip_lt hlt
        · rw [h, sub_self, sub_self, abs_zero, mul_zero]
        · rw [abs_sub_comm (χ (p 0)), abs_sub_comm (p 0)]; exact hχ_lip_lt hgt
      have hxq : |(1 / 8 : ℝ) * σ' * q 2| ≤ (1 / 8 : ℝ) * σ' := by
        rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hq2_le
      have hcub : |(1 / 8 : ℝ) * σ' * q 2 - Real.sin ((1 / 8 : ℝ) * σ' * q 2)| ≤ ((1 / 8 : ℝ) * σ') ^ 3 :=
        (cdx25B2_abs_sub_sin_le_cube (hxq.trans (by linarith))).trans
          (pow_le_pow_left₀ (abs_nonneg _) hxq 3)
      rw [heq, abs_mul]
      calc |χ (p 0) - χ (q 0)| * |(1 / 8 : ℝ) * σ' * q 2 - Real.sin ((1 / 8 : ℝ) * σ' * q 2)|
          ≤ (2 * M * |p 0 - q 0|) * ((1 / 8 : ℝ) * σ') ^ 3 := mul_le_mul hχ_lip hcub (abs_nonneg _) (by positivity)
        _ = 2 * M * ((1 / 8 : ℝ) * σ') ^ 3 * |p 0 - q 0| := by ring
    rw [hFa_eq] at hFa_y
    have hcomb : (1 / 2 : ℝ) * ((1 / 8 : ℝ) * σ') * |p 2 - q 2| ≤ 2 * M * ((1 / 8 : ℝ) * σ') ^ 3 * |p 0 - q 0| :=
      hFa_y.trans hFa_t
    have hp2_eq : p 2 = q 2 := by
      by_contra hne
      have hpos : 0 < |p 2 - q 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hdt_clean : 2 * Δ * |p 0 - q 0| ≤ R₁ * ((1 / 8 : ℝ) * σ') ^ 2 * |p 2 - q 2| :=
        le_of_mul_le_mul_left (show ε_t0 * (2 * Δ * |p 0 - q 0|) ≤ ε_t0 * (R₁ * ((1 / 8 : ℝ) * σ') ^ 2 * |p 2 - q 2|) by linarith [hdt_le]) hp.hεt0_pos
      have h1 : Δ * ((1 / 8 : ℝ) * σ') * |p 2 - q 2| ≤
          2 * M * R₁ * ((1 / 8 : ℝ) * σ') ^ 5 * |p 2 - q 2| := by
        have hmul1 := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 2 * Δ by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hdt_clean (show 0 ≤ 2 * M * ((1 / 8 : ℝ) * σ') ^ 3 by positivity)
        calc Δ * ((1 / 8 : ℝ) * σ') * |p 2 - q 2|
            = 2 * Δ * ((1 / 2 : ℝ) * ((1 / 8 : ℝ) * σ') * |p 2 - q 2|) := by ring
          _ ≤ 2 * Δ * (2 * M * ((1 / 8 : ℝ) * σ') ^ 3 * |p 0 - q 0|) := hmul1
          _ = 2 * M * ((1 / 8 : ℝ) * σ') ^ 3 * (2 * Δ * |p 0 - q 0|) := by ring
          _ ≤ 2 * M * ((1 / 8 : ℝ) * σ') ^ 3 * (R₁ * ((1 / 8 : ℝ) * σ') ^ 2 * |p 2 - q 2|) := hmul2
          _ = 2 * M * R₁ * ((1 / 8 : ℝ) * σ') ^ 5 * |p 2 - q 2| := by ring
      have hσ4 : ((1 / 8 : ℝ) * σ') ^ 4 ≤ σ' := by
        have hle1 : (1 / 8 : ℝ) * σ' ≤ 1 := by linarith
        have hnn : 0 ≤ (1 / 8 : ℝ) * σ' := by positivity
        calc ((1 / 8 : ℝ) * σ') ^ 4 = ((1 / 8 : ℝ) * σ') * (((1 / 8 : ℝ) * σ') ^ 2 * ((1 / 8 : ℝ) * σ')) := by ring
          _ ≤ ((1 / 8 : ℝ) * σ') * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hnn
          _ ≤ σ' := by linarith
      have hstrict : 2 * M * R₁ * ((1 / 8 : ℝ) * σ') ^ 5 < Δ * ((1 / 8 : ℝ) * σ') := by
        have hlt : 2 * M * R₁ * ((1 / 8 : ℝ) * σ') ^ 4 < Δ := by
          have h1' : 2 * M * R₁ * ((1 / 8 : ℝ) * σ') ^ 4 ≤ 2 * M * R₁ * σ' :=
            mul_le_mul_of_nonneg_left hσ4 (by positivity)
          have h2' : 0 < M * R₁ * σ' := by positivity
          linarith
        have h3' := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < (1 / 8 : ℝ) * σ' by positivity)
        linarith [show 2 * M * R₁ * ((1 / 8 : ℝ) * σ') ^ 4 * ((1 / 8 : ℝ) * σ') =
          2 * M * R₁ * ((1 / 8 : ℝ) * σ') ^ 5 by ring]
      have := mul_lt_mul_of_pos_right hstrict hpos; linarith
    have hp0_eq : p 0 = q 0 := by
      rw [hp2_eq, sub_self, abs_zero, mul_zero] at hdt_le
      have hpos : 0 < 2 * ε_t0 * Δ := by have := hp.hεt0_pos; positivity
      have : |p 0 - q 0| = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp this)
    have hp1_eq : p 1 = q 1 := by
      simp only [G, hp0_eq, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      exact mul_left_cancel₀ (hwψ_pos _).ne' (by linarith)
    ext i; fin_cases i <;> assumption
  obtain ⟨A, hAF⟩ := cdx25B2_lift_3D_to_regularAnnulus s_star hU3_open hU3_sub hG_cd.contDiffOn
    hG_bij hG_inj (fun _ hp => hp.2.2.2) contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩)
  refine ⟨σ', hσ'0, hσ'_le, A, ?_, ?_, ?_⟩
  · intro q
    rw [hAF]
    have h1 : (euc4ToEuc2Prod (handleToEuc4 q.1)).1 = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (handleToEuc4 q.1)).2 = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    simp only [h1, h2, hnq, inv_one, one_smul, s31cCircleIso_one, Bool.false_eq_true, ↓reduceIte,
      G, χ, wψ, δ_v, sub_self, mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl,
      sub_zero, one_mul, zero_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    congr 1; congr 1
    refine Prod.ext ?_ rfl
    ext i; fin_cases i <;> (simp; try ring)
  · intro q
    rw [hAF]
    have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).1 = (3 / 2 : ℝ) • q.1.1.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).2 = q.1.2.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hun : (3 / 2 : ℝ)⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by rw [smul_smul]; norm_num
    simp only [h1, h2, hnq, hun, s31cCircleIso_one, Bool.false_eq_true, ↓reduceIte,
      G, χ, wψ, rtop, show (2 : ℝ) * (3 / 2 - 1) = 1 by norm_num,
      Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_mul, zero_add, one_mul, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    congr 1; congr 1
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> (simp; try ring)
    · congr 1; ring
  · intro z hz
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let p : Euc 3 := WithLp.toLp 2 ![‖u‖, w 0, w 1]
    have hp12 : (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 := by
      have hsq := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hle : ‖w‖ ^ 2 ≤ 1 := by nlinarith [hz.2.2, norm_nonneg w]
      change (w 0) ^ 2 + (w 1) ^ 2 ≤ 1; linarith
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hEval p hz.1 hz.2.1 hp12
    have hθ : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1])), inv_mul_cancel₀ (by linarith [hz.1])]
    let v := (G p) 2 • s31cCircleIso false s_star 1 (‖u‖⁻¹ • u)
    have hvn : ‖v‖ = (G p) 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr_lo, hb3]), s31cCircleIso_norm, hθ, mul_one]
    refine ⟨(G p) 0, (G p) 1, v, hb1, hb2, hvn ▸ hb3, hvn ▸ hb4, fun ho => ?_, ?_⟩
    · rw [hvn]; exact hb6 ho.2.1
    · rw [hAF]

#print axioms cdx25B2_topExit_flat_to_polar_tube4D

end Poincare4DModern.Core
