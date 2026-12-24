/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphB0_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1 Slice A3b1: Radial-Squeeze `W_raw` Derivative Bounds (`SwFinal_99B_Step1SigmaGraphB1_4D`)
Zero-`SwFinal_99B`-dependency `W_raw` `C¹` approximation bounds for `Step1SigmaGraphB_4D`. -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SigmaGraphEucB1

/-- Pure algebra estimate for the `v₁ (d₀ v₁ - v₀ d₁) / n³` error term in `W_raw'`. -/
private lemma s1sg_wraw_err2_bound {c_min c_max M_all R_ext M_b1 s_sq C_v3 v0 v1 d0 d1 n : ℝ}
    (hcmax1 : 1 ≤ c_max) (hMall1 : 1 ≤ M_all) (hRext0 : 0 < R_ext) (hMb10 : 0 < M_b1)
    (hsq0 : 0 < s_sq) (hsq_half : s_sq ≤ 1 / 2)
    (hCv3_eq : C_v3 = 16 * M_all ^ 2 * (2 * M_all + 1) * R_ext * (M_b1 * R_ext + 1) + 1)
    (hsq_Cv3 : C_v3 * s_sq ≤ c_min / 16)
    (hsq_n : (2 * c_max + M_all) * R_ext * s_sq ≤ 1 / 8)
    (hd0_bd : |d0| ≤ M_all * (2 * M_all + 1) * s_sq) (hd1_bd : |d1| ≤ M_all * (2 * M_all + 1) * s_sq)
    (hn_ge : 7 / 8 ≤ n) (hv0_bd : |v0| ≤ 9 / 8) (hv1_bd : |v1| ≤ M_all * s_sq * R_ext) :
    |((1 - s_sq) / s_sq) * (v1 * (d0 * v1 - v0 * d1) / n ^ 3)| ≤ c_min / (16 * (M_b1 * R_ext + 1)) := by
  have hv1_le1 : |v1| ≤ 1 / 8 := by
    have h0 : 0 ≤ 2 * c_max * R_ext * s_sq := by positivity
    linarith [show (2 * c_max + M_all) * R_ext * s_sq = 2 * c_max * R_ext * s_sq + M_all * s_sq * R_ext by ring]
  have hnum : |d0 * v1 - v0 * d1| ≤ 2 * M_all * (2 * M_all + 1) * s_sq := by
    have h1 := abs_sub (d0 * v1) (v0 * d1); rw [abs_mul, abs_mul] at h1
    have hm1 := mul_le_mul hd0_bd hv1_le1 (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul hv0_bd hd1_bd (abs_nonneg _) (by positivity)
    have hnn : 0 ≤ M_all * (2 * M_all + 1) * s_sq := by positivity
    linarith
  have hn3 : (1 / 2 : ℝ) ≤ n ^ 3 := by
    have h1 : (7 / 8 : ℝ) ^ 3 ≤ n ^ 3 := pow_le_pow_left₀ (by norm_num) hn_ge 3
    norm_num at h1; linarith
  rw [abs_mul, abs_div, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - s_sq), abs_of_pos hsq0, abs_of_pos (by linarith : 0 < n ^ 3)]
  have hfrac : |v1| * |d0 * v1 - v0 * d1| / n ^ 3 ≤ 4 * M_all ^ 2 * (2 * M_all + 1) * R_ext * s_sq ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have hp := mul_le_mul hv1_bd hnum (abs_nonneg _) (by positivity)
    have h2 : M_all * s_sq * R_ext * (2 * M_all * (2 * M_all + 1) * s_sq) =
        2 * M_all ^ 2 * (2 * M_all + 1) * R_ext * s_sq ^ 2 := by ring
    have hnn : 0 ≤ 4 * M_all ^ 2 * (2 * M_all + 1) * R_ext * s_sq ^ 2 := by positivity
    nlinarith
  have hmul : (1 - s_sq) / s_sq * (|v1| * |d0 * v1 - v0 * d1| / n ^ 3) ≤ 4 * M_all ^ 2 * (2 * M_all + 1) * R_ext * s_sq := by
    have h1 : (1 - s_sq) / s_sq ≤ 1 / s_sq := div_le_div_of_nonneg_right (by linarith) hsq0.le
    have h2 := mul_le_mul h1 hfrac (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith)) (by positivity)
    have h3 : 1 / s_sq * (4 * M_all ^ 2 * (2 * M_all + 1) * R_ext * s_sq ^ 2) =
        4 * M_all ^ 2 * (2 * M_all + 1) * R_ext * s_sq := by field_simp [hsq0.ne']
    linarith
  have h4 : 4 * M_all ^ 2 * (2 * M_all + 1) * R_ext * s_sq * (M_b1 * R_ext + 1) ≤ C_v3 * s_sq := by
    rw [hCv3_eq]; have hnn : 0 ≤ M_all ^ 2 * (2 * M_all + 1) * R_ext * (M_b1 * R_ext + 1) * s_sq := by positivity
    linarith [show 4 * M_all ^ 2 * (2 * M_all + 1) * R_ext * s_sq * (M_b1 * R_ext + 1) =
      4 * (M_all ^ 2 * (2 * M_all + 1) * R_ext * (M_b1 * R_ext + 1) * s_sq) by ring,
      show (16 * M_all ^ 2 * (2 * M_all + 1) * R_ext * (M_b1 * R_ext + 1) + 1) * s_sq =
      16 * (M_all ^ 2 * (2 * M_all + 1) * R_ext * (M_b1 * R_ext + 1) * s_sq) + s_sq by ring]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (M_b1 * R_ext + 1))]
  have h5 := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 16 * (M_b1 * R_ext + 1))
  have h6 : 4 * M_all ^ 2 * (2 * M_all + 1) * R_ext * s_sq * (16 * (M_b1 * R_ext + 1)) =
      16 * (4 * M_all ^ 2 * (2 * M_all + 1) * R_ext * s_sq * (M_b1 * R_ext + 1)) := by ring
  linarith

/-- Uniform `C¹` linearization bounds for `W_raw w₀ τ` under `swAlphaBody07_radialSqueeze2D`. -/
theorem s1sg_2d_Wraw_deriv_bounds
    {c₁ δ_r ε_g : ℝ} (hδr0 : 0 < δ_r) (hεg0 : 0 < ε_g)
    (h_core : Euc 2 → Euc4)
    (h_cd : ContDiffOn ℝ ∞ h_core {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r})
    (h_bdy : ∀ s₁ : ℝ, |s₁| < 3 / 16 → h_core (WithLp.toLp 2 ![s₁, 1]) = WithLp.toLp 2 ![s₁, c₁, 1, 0])
    (h_cr_pos : ∀ s₁ : ℝ, |s₁| ≤ 23 / 128 → 0 < -(deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1)) :
    let c_r : ℝ → ℝ := fun s₁ => -(deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1)
    ∃ (c_min c_max M_all R_τ δ_τ M_b1 δ_col s_cap : ℝ) (u_of : ℝ × ℝ → ℝ) (c_lin : ℝ → ℝ),
      0 < c_min ∧ 1 ≤ c_max ∧ 1 ≤ M_all ∧ R_τ = 2 / c_min ∧ 0 < δ_τ ∧ δ_τ ≤ 1 / 2 ∧
      0 < M_b1 ∧ (∀ t, |deriv (swV3BGlue04Bump1D 0 R_τ δ_τ) t| ≤ M_b1) ∧
      0 < δ_col ∧ δ_col < δ_r ∧ 0 < s_cap ∧ s_cap ≤ 1 / 2 ∧
      ContDiff ℝ ∞ u_of ∧ ContDiff ℝ ∞ c_lin ∧
      (∀ w₀, |w₀| ≤ 11 / 64 → c_lin w₀ = c_r w₀) ∧
      (∀ w₀, c_min ≤ c_lin w₀) ∧
      (∀ s₁, |s₁| ≤ 23 / 128 → c_min ≤ c_r s₁ ∧ c_r s₁ ≤ c_max) ∧
      (∀ s₁ r, |s₁| ≤ 11 / 64 → |r - 1| ≤ δ_col → u_of (h_core (WithLp.toLp 2 ![s₁, r]) 0, r) = s₁) ∧
      (∀ s₁ r, |s₁| ≤ 11 / 64 → 1 - δ_col ≤ r → r ≤ 1 →
        1 + (c_min / 2) * (1 - r) ≤ h_core (WithLp.toLp 2 ![s₁, r]) 2) ∧
      (∀ {s_sq : ℝ}, 0 < s_sq → s_sq ≤ s_cap →
        s_sq * (R_τ + δ_τ) ≤ δ_col / 2 ∧
        ∃ ρ_sh : SmoothEucDiffeo 2,
          (∀ v : Euc 2, ‖ρ_sh.toEquiv v‖ = swAlphaBody07RadProf s_sq ‖v‖) ∧
          (∀ v : Euc 2, ‖v‖ ≤ 1 / 2 → ρ_sh.toEquiv v = v) ∧
          (∀ (r : ℝ) (u : Euc 2), 3 / 4 ≤ r → ‖u‖ = 1 → ρ_sh.toEquiv (r • u) = (1 + s_sq * (r - 1)) • u) ∧
          (∀ v : Euc 2, ‖ρ_sh.toEquiv v‖ ≤ 1 ↔ ‖v‖ ≤ 1) ∧
          (∀ v : Euc 2, ‖v‖ < 2 → ‖ρ_sh.toEquiv v‖ < 1 + s_sq) ∧
          let W_raw : ℝ → ℝ → ℝ := fun w₀ τ =>
            (ρ_sh.toEquiv.symm (euc4SndCLM (h_core (WithLp.toLp 2 ![u_of (w₀, 1 - s_sq * τ), 1 - s_sq * τ])))) 0
          (∀ w₀ τ, |w₀| ≤ 5 / 32 + 1 / 128 → -δ_τ ≤ τ → τ ≤ R_τ + δ_τ →
            let r := 1 - s_sq * τ
            let s := u_of (w₀, r)
            |r - 1| ≤ δ_col / 2 ∧ |s| ≤ 11 / 64 ∧ h_core (WithLp.toLp 2 ![s, r]) 0 = w₀ ∧
            |h_core (WithLp.toLp 2 ![s, r]) 1 - c₁| ≤ ε_g ∧
            |(ρ_sh.toEquiv.symm (euc4SndCLM (h_core (WithLp.toLp 2 ![s, r])))) 1| ≤ ε_g ∧
            HasDerivAt (W_raw w₀) (deriv (W_raw w₀) τ) τ ∧
            |deriv (W_raw w₀) τ - c_r w₀| ≤ c_min / (8 * (M_b1 * (R_τ + δ_τ) + 1)) ∧
            |W_raw w₀ τ - (1 + c_r w₀ * τ)| ≤ c_min / (8 * (M_b1 * (R_τ + δ_τ) + 1)) * |τ|)) := by
  classical
  intro c_r
  obtain ⟨c_min, c_max, M_all, R_τ, δ_τ, M_b1, ε_1, η_cr, δ_col, C_v3, K_v3, s_cap, u_of, c_lin,
    hcmin0, hcmax1, hMall1, hRτ_eq, hδτ0, hδτ_half, hδτ_max, hMb10, hMb1_bd, hε10, hε1_4, hε1_cm,
    hηcr0, hηcr_le, hδcol0, hδcol_r, hCv3_eq, hKv3_eq, hscap0, hscap_half,
    hsc_dcol, hsc_η, hsc_Cv3, hsc_eg, hsc_n, hu_cd, hclin_cd, hu_bdy, hu_inv,
    hclin_eq, hclin_ge, hcr_bd, hu_left, hMall_le, hU1, hmvt_k, h2_ge⟩ :=
    s1sg_2d_Wraw_setup hδr0 hεg0 h_core h_cd h_bdy h_cr_pos
  have hRτ0 : 0 < R_τ := by rw [hRτ_eq]; exact div_pos (by norm_num) hcmin0
  let R_ext : ℝ := R_τ + δ_τ
  have hRext0 : 0 < R_ext := add_pos hRτ0 hδτ0
  let Ω : Set (Euc 2) := {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const)
  let mk2 (s r : ℝ) : Euc 2 := WithLp.toLp 2 ![s, r]
  have hmk2_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => mk2 p.1 p.2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_fst; exact contDiff_snd)
  refine ⟨c_min, c_max, M_all, R_τ, δ_τ, M_b1, δ_col, s_cap, u_of, c_lin,
    hcmin0, hcmax1, hMall1, hRτ_eq, hδτ0, hδτ_half, hMb10, hMb1_bd,
    hδcol0, hδcol_r, hscap0, hscap_half, hu_cd, hclin_cd, hclin_eq, hclin_ge, hcr_bd, hu_left, h2_ge, ?_⟩
  intro s_sq hsq0 hsq_le
  have hsq_half : s_sq ≤ 1 / 2 := hsq_le.trans hscap_half
  have hsq1 : s_sq < 1 := hsq_half.trans_lt (by norm_num)
  have hsq_dcol : s_sq * R_ext ≤ δ_col / 2 := (mul_le_mul_of_nonneg_right hsq_le hRext0.le).trans hsc_dcol
  have hsq_η : 2 * M_all * R_ext * s_sq < η_cr := (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_lt hsc_η
  have hsq_Cv3 : C_v3 * s_sq ≤ c_min / 16 := (mul_le_mul_of_nonneg_left hsq_le (by rw [hCv3_eq]; positivity)).trans hsc_Cv3
  have hsq_eg : (K_v3 + M_all * R_ext) * s_sq ≤ ε_g := (mul_le_mul_of_nonneg_left hsq_le (by rw [hKv3_eq]; positivity)).trans hsc_eg
  have hsq_n : (2 * c_max + M_all) * R_ext * s_sq ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans hsc_n
  obtain ⟨ρ_sh, hρ_n, hρ_id, hρ_lin, hρ_le1, hρ_lt2⟩ := swAlphaBody07_radialSqueeze2D hsq0 hsq1
  refine ⟨hsq_dcol, ρ_sh, hρ_n, hρ_id, hρ_lin, hρ_le1, hρ_lt2, ?_⟩
  intro W_raw
  have hBox (w₀ τ : ℝ) (hw : |w₀| ≤ 5 / 32 + 1 / 128) (hτ1 : -δ_τ ≤ τ) (hτ2 : τ ≤ R_ext) :
      let r := 1 - s_sq * τ
      let s := u_of (w₀, r)
      let v := euc4SndCLM (h_core (mk2 s r))
      |r - 1| ≤ δ_col / 2 ∧ |s| ≤ 11 / 64 ∧ h_core (mk2 s r) 0 = w₀ ∧
      1 - s_sq / 8 ≤ ‖v‖ ∧ 7 / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 9 / 8 ∧
      |h_core (mk2 s r) 1 - c₁| ≤ ε_g ∧ |v 1| ≤ M_all * s_sq * R_ext ∧
      W_raw w₀ τ = ((1 + (‖v‖ - 1) / s_sq) / ‖v‖) * v 0 ∧
      |(ρ_sh.toEquiv.symm v) 1| ≤ ε_g := by
    intro r s v
    have hτ_abs : |τ| ≤ R_ext := abs_le.mpr ⟨by linarith [hRτ0], hτ2⟩
    have hr_eq : |r - 1| = s_sq * |τ| := by
      have : r - 1 = -(s_sq * τ) := by dsimp only [r]; ring
      rw [this, abs_neg, abs_mul, abs_of_pos hsq0]
    have hr_bd : |r - 1| ≤ δ_col / 2 := by rw [hr_eq]; exact (mul_le_mul_of_nonneg_left hτ_abs hsq0.le).trans hsq_dcol
    have hu := hu_inv w₀ r hw (hr_bd.trans (by linarith [hδcol0]))
    have hV2_diff : |v 0 - 1| ≤ 2 * c_max * s_sq * |τ| := by
      have hmvt := s1sg_mvt_diff (a := 1) (b := r) (M := 2 * c_max) (f := fun ρ => h_core (mk2 s ρ) 2)
        (fun t ht => by
          have ht_bd : |t - 1| ≤ δ_col / 2 := by
            rw [Set.mem_uIcc] at ht; rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact abs_le.mpr ⟨by linarith [(abs_le.mp hr_bd).1], by linarith [(abs_le.mp hr_bd).2]⟩
          exact (s1sg_core_r_hasDeriv h_cd 2 (hu.1.trans_lt (by norm_num)) (ht_bd.trans_lt (by linarith [hδcol_r]))).differentiableAt)
        (fun t ht => by
          have ht_bd : |t - 1| ≤ δ_col / 2 := by
            rw [Set.mem_uIcc] at ht; rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact abs_le.mpr ⟨by linarith [(abs_le.mp hr_bd).1], by linarith [(abs_le.mp hr_bd).2]⟩
          rw [(s1sg_core_r_hasDeriv h_cd 2 (hu.1.trans_lt (by norm_num)) (ht_bd.trans_lt (by linarith [hδcol_r]))).deriv]
          have h1 := (hU1 s t (hu.1.trans (by norm_num)) (ht_bd.trans (by linarith [hδcol0]))).2.2
          have hcr := hcr_bd s (hu.1.trans (by norm_num))
          have := abs_sub_abs_le_abs_sub (fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s t) (EuclideanSpace.single 1 (1 : ℝ))) (-c_r s)
          rw [sub_neg_eq_add, abs_neg, abs_of_pos (hcmin0.trans_le hcr.1)] at this; linarith)
      have hb : h_core (mk2 s 1) 2 = 1 := by change h_core (WithLp.toLp 2 ![s, 1]) 2 = 1; rw [h_bdy s (hu.1.trans_lt (by norm_num))]; rfl
      rw [hb, hr_eq] at hmvt; change |h_core (mk2 s r) 2 - 1| ≤ _; linarith
    have hV1_eg : |h_core (mk2 s r) 1 - c₁| ≤ ε_g := by
      have hmvt := hmvt_k 1 s r hu.1 (hr_bd.trans (by linarith [hδcol0]))
      have hb : h_core (mk2 s 1) 1 = c₁ := by change h_core (WithLp.toLp 2 ![s, 1]) 1 = c₁; rw [h_bdy s (hu.1.trans_lt (by norm_num))]; rfl
      rw [hb, hr_eq] at hmvt
      have h1 : M_all * (s_sq * |τ|) ≤ M_all * R_ext * s_sq := by
        have := mul_le_mul_of_nonneg_left hτ_abs (mul_nonneg (le_trans zero_le_one hMall1) hsq0.le)
        linarith [show M_all * s_sq * |τ| = M_all * (s_sq * |τ|) by ring, show M_all * s_sq * R_ext = M_all * R_ext * s_sq by ring]
      have hKv0 : 0 ≤ K_v3 * s_sq := by rw [hKv3_eq]; positivity
      linarith
    have hV3_diff : |v 1| ≤ M_all * s_sq * R_ext := by
      have hmvt := hmvt_k 3 s r hu.1 (hr_bd.trans (by linarith [hδcol0]))
      have hb : h_core (mk2 s 1) 3 = 0 := by change h_core (WithLp.toLp 2 ![s, 1]) 3 = 0; rw [h_bdy s (hu.1.trans_lt (by norm_num))]; rfl
      rw [hb, sub_zero, hr_eq] at hmvt; change |h_core (mk2 s r) 3| ≤ _
      have := mul_le_mul_of_nonneg_left hτ_abs (mul_nonneg (le_trans zero_le_one hMall1) hsq0.le)
      linarith [show M_all * s_sq * |τ| = M_all * (s_sq * |τ|) by ring]
    have hv0_ge : 1 - s_sq / 8 ≤ v 0 := by
      by_cases hτ0 : 0 ≤ τ
      · have hr_le1 : r ≤ 1 := by dsimp only [r]; nlinarith [hsq0, hτ0]
        have h2 := h2_ge s r hu.1 (by linarith [(abs_le.mp hr_bd).1, hδcol0]) hr_le1
        change 1 - s_sq / 8 ≤ h_core (mk2 s r) 2
        have : 0 ≤ c_min / 2 * (1 - r) := mul_nonneg (half_pos hcmin0).le (by linarith)
        linarith
      · push Not at hτ0
        have hτ_le : |τ| ≤ δ_τ := by rw [abs_of_neg hτ0]; linarith
        have hmul : 2 * c_max * δ_τ ≤ 1 / 8 := by
          calc 2 * c_max * δ_τ ≤ 2 * c_max * (1 / (16 * c_max)) := mul_le_mul_of_nonneg_left hδτ_max (by linarith)
            _ = 1 / 8 := by field_simp [show (c_max : ℝ) ≠ 0 by linarith]; norm_num
        have h2 : 2 * c_max * s_sq * |τ| ≤ s_sq / 8 := by
          have := mul_le_mul_of_nonneg_left hτ_le (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * c_max) hsq0.le)
          have h3 := mul_le_mul_of_nonneg_left hmul hsq0.le
          linarith [show s_sq * (2 * c_max * δ_τ) = 2 * c_max * s_sq * δ_τ by ring]
        linarith [(abs_le.mp hV2_diff).1]
    have hEst := s1sg_box_v_estimates hcmax1 hMall1 hRext0 hsq0 hsq_half hKv3_eq hsq_eg hsq_n hρ_lin hτ_abs hV2_diff hV3_diff hv0_ge
    exact ⟨hr_bd, hu.1, hu.2, hEst.1, hEst.2.1, hEst.2.2.1, hV1_eg, hV3_diff, hEst.2.2.2.1, hEst.2.2.2.2⟩
  have hW_deriv (w₀ τ : ℝ) (hw : |w₀| ≤ 5 / 32 + 1 / 128) (hτ1 : -δ_τ ≤ τ) (hτ2 : τ ≤ R_ext) :
      HasDerivAt (W_raw w₀) (deriv (W_raw w₀) τ) τ ∧
      |deriv (W_raw w₀) τ - c_r w₀| ≤ c_min / (8 * (M_b1 * R_ext + 1)) := by
    let e0 : Euc 2 := EuclideanSpace.single 0 (1 : ℝ); let e1 : Euc 2 := EuclideanSpace.single 1 (1 : ℝ)
    have hG := hBox w₀ τ hw hτ1 hτ2
    set r0 : ℝ := 1 - s_sq * τ; set s0 : ℝ := u_of (w₀, r0)
    have hm0 : mk2 s0 r0 ∈ Ω := ⟨hG.2.1.trans_lt (by norm_num), hG.1.trans_lt (by linarith [hδcol_r])⟩
    have hr_d : HasDerivAt (fun t : ℝ => 1 - s_sq * t) (-s_sq) τ := by
      have h := (hasDerivAt_const τ (1 : ℝ)).sub ((hasDerivAt_id τ).const_mul s_sq)
      have heq : ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => s_sq * id y) = fun t : ℝ => 1 - s_sq * t := rfl
      rw [heq] at h; convert h using 1; ring
    have hu_d : HasDerivAt (fun t : ℝ => u_of (w₀, 1 - s_sq * t)) (deriv (fun t : ℝ => u_of (w₀, 1 - s_sq * t)) τ) τ :=
      ((hu_cd.comp (contDiff_const.prodMk (contDiff_const.sub (contDiff_const.mul contDiff_id)))).differentiable (by simp) τ).hasDerivAt
    set u' : ℝ := deriv (fun t : ℝ => u_of (w₀, 1 - s_sq * t)) τ
    have hmk_d : HasDerivAt (fun t : ℝ => mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)) (u' • e0 + (-s_sq) • e1) τ := by
      have hE : (fun t : ℝ => mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)) = fun t => u_of (w₀, 1 - s_sq * t) • e0 + (1 - s_sq * t) • e1 := by
        funext t; ext i; fin_cases i <;> simp [mk2, e0, e1, EuclideanSpace.single]
      rw [hE]; exact (hu_d.smul_const _).add (hr_d.smul_const _)
    have hck_d (k : Fin 4) : HasDerivAt (fun t : ℝ => h_core (mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)) k)
        (u' * fderiv ℝ (fun x : Euc 2 => h_core x k) (mk2 s0 r0) e0 - s_sq * fderiv ℝ (fun x : Euc 2 => h_core x k) (mk2 s0 r0) e1) τ := by
      have hda : DifferentiableAt ℝ (fun x : Euc 2 => h_core x k) (mk2 s0 r0) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn.comp h_cd (fun _ _ => Set.mem_univ _)).differentiableOn
          (by simp)).differentiableAt (hΩ_open.mem_nhds hm0)
      have h1 := hda.hasFDerivAt.comp_hasDerivAt τ hmk_d
      rw [map_add, map_smul, map_smul] at h1
      change HasDerivAt ((fun x : Euc 2 => h_core x k) ∘ fun t : ℝ => mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)) _ τ
      convert h1 using 1; ring
    have hu'_eq : u' * fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s0 r0) e0 - s_sq * fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s0 r0) e1 = 0 := by
      have hloc : (fun t : ℝ => h_core (mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)) 0) =ᶠ[nhds τ] fun _ => w₀ := by
        filter_upwards [(isOpen_lt ((continuous_const.sub (continuous_const.mul continuous_id)).sub continuous_const).abs continuous_const).mem_nhds
          (hG.1.trans_lt (by linarith [hδcol0] : δ_col / 2 < δ_col))] with t ht
        exact (hu_inv w₀ (1 - s_sq * t) hw ht.le).2
      rw [← (hck_d 0).deriv, hloc.deriv_eq, deriv_const]
    have hU := hU1 s0 r0 (hG.2.1.trans (by norm_num)) (hG.1.trans (by linarith [hδcol0]))
    have hdu0_ge : (1 / 2 : ℝ) ≤ fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s0 r0) e0 := by linarith [(abs_le.mp hU.1).1]
    have hM01 := hMall_le s0 r0 (hG.2.1.trans (by norm_num)) (hG.1.trans (by linarith [hδcol0])) 0 1
    have hu'_bd : |u'| ≤ 2 * M_all * s_sq := by
      have heq : u' * fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s0 r0) e0 = s_sq * fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s0 r0) e1 := by linarith
      have hab := congrArg abs heq
      rw [abs_mul, abs_mul, abs_of_pos hsq0, abs_of_pos (by linarith : 0 < fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s0 r0) e0)] at hab
      have h1 : |u'| * (1 / 2) ≤ |u'| * fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s0 r0) e0 := mul_le_mul_of_nonneg_left hdu0_ge (abs_nonneg _)
      have h2 : s_sq * |fderiv ℝ (fun x : Euc 2 => h_core x 0) (mk2 s0 r0) e1| ≤ s_sq * M_all := mul_le_mul_of_nonneg_left hM01 hsq0.le
      linarith
    have hW_loc : W_raw w₀ =ᶠ[nhds τ]
        fun t => h_core (mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)) 2 / s_sq -
          ((1 - s_sq) / s_sq) * (h_core (mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)) 2 /
            Real.sqrt ((h_core (mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)) 2) ^ 2 +
              (h_core (mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)) 3) ^ 2)) := by
      have hmk_c : Continuous (fun t : ℝ => mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)) :=
        hmk2_cd.continuous.comp ((hu_cd.continuous.comp (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id)))).prodMk
          (continuous_const.sub (continuous_const.mul continuous_id)))
      have hc1 : ContinuousAt (fun t : ℝ => h_core (mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t))) τ :=
        ContinuousAt.comp (g := h_core) (f := fun t : ℝ => mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t))
          (h_cd.continuousOn.continuousAt (hΩ_open.mem_nhds hm0)) hmk_c.continuousAt
      have hcont_n : ContinuousAt (fun t : ℝ => ‖euc4SndCLM (h_core (mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t)))‖) τ :=
        euc4SndCLM.continuous.norm.continuousAt.comp hc1
      filter_upwards [hcont_n.preimage_mem_nhds (Ioi_mem_nhds (by linarith [hG.2.2.2.1, hsq0] :
          1 - s_sq / 4 < ‖euc4SndCLM (h_core (mk2 (u_of (w₀, 1 - s_sq * τ)) (1 - s_sq * τ)))‖))] with t ht
      set zt := h_core (mk2 (u_of (w₀, 1 - s_sq * t)) (1 - s_sq * t))
      have hnv_pos : 0 < ‖euc4SndCLM zt‖ := by linarith [show 1 - s_sq / 4 < ‖euc4SndCLM zt‖ from ht]
      have hnsq : Real.sqrt ((zt 2) ^ 2 + (zt 3) ^ 2) = ‖euc4SndCLM zt‖ := by
        rw [← s1sg_snd_norm_sq zt, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [W_raw]; rw [s1sg_rho_symm_formula hsq0 hsq1 hρ_lin (le_of_lt ht), hnsq]
      change ((1 + (‖euc4SndCLM zt‖ - 1) / s_sq) / ‖euc4SndCLM zt‖) * zt 2 = _
      field_simp [hsq0.ne', hnv_pos.ne']; ring
    set v0 := h_core (mk2 s0 r0) 2
    set v1 := h_core (mk2 s0 r0) 3
    set d0 := u' * fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s0 r0) (EuclideanSpace.single 0 (1 : ℝ)) -
      s_sq * fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s0 r0) (EuclideanSpace.single 1 (1 : ℝ))
    set d1 := u' * fderiv ℝ (fun x : Euc 2 => h_core x 3) (mk2 s0 r0) (EuclideanSpace.single 0 (1 : ℝ)) -
      s_sq * fderiv ℝ (fun x : Euc 2 => h_core x 3) (mk2 s0 r0) (EuclideanSpace.single 1 (1 : ℝ))
    have hn_pos : 0 < v0 ^ 2 + v1 ^ 2 := by
      have hsq := s1sg_snd_norm_sq (h_core (mk2 s0 r0))
      have h78 : (7 / 8 : ℝ) ^ 2 ≤ ‖euc4SndCLM (h_core (mk2 s0 r0))‖ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hG.2.2.2.2.1 2
      linarith
    have hW_hd : HasDerivAt (W_raw w₀)
        (d0 / s_sq - ((1 - s_sq) / s_sq) * (v1 * (d0 * v1 - v0 * d1) / (Real.sqrt (v0 ^ 2 + v1 ^ 2)) ^ 3)) τ :=
      (((hck_d 2).div_const s_sq).sub ((s1sg_deriv_quot_norm (hck_d 2) (hck_d 3) hn_pos).const_mul ((1 - s_sq) / s_sq))).congr_of_eventuallyEq hW_loc
    refine ⟨by rw [hW_hd.deriv]; exact hW_hd, ?_⟩
    rw [hW_hd.deriv]
    have hs0_w0 : |s0 - w₀| < η_cr := by
      have hmvt := hmvt_k 0 s0 r0 hG.2.1 (hG.1.trans (by linarith [hδcol0]))
      have hb : h_core (mk2 s0 1) 0 = s0 := by change h_core (WithLp.toLp 2 ![s0, 1]) 0 = s0; rw [h_bdy s0 (hG.2.1.trans_lt (by norm_num))]; rfl
      rw [hG.2.2.1, hb, abs_sub_comm] at hmvt
      have hτ_abs : |τ| ≤ R_ext := abs_le.mpr ⟨by linarith [hRτ0], hτ2⟩
      have hr_eq : |r0 - 1| = s_sq * |τ| := by
        have : r0 - 1 = -(s_sq * τ) := by dsimp only [r0]; ring
        rw [this, abs_neg, abs_mul, abs_of_pos hsq0]
      rw [hr_eq] at hmvt
      have hle1 : M_all * (s_sq * |τ|) ≤ M_all * R_ext * s_sq := by
        have := mul_le_mul_of_nonneg_left hτ_abs (mul_nonneg (le_trans zero_le_one hMall1) hsq0.le)
        linarith [show M_all * s_sq * |τ| = M_all * (s_sq * |τ|) by ring, show M_all * s_sq * R_ext = M_all * R_ext * s_sq by ring]
      have hle2 : M_all * R_ext * s_sq ≤ 2 * M_all * R_ext * s_sq := by
        have : 0 ≤ M_all * R_ext * s_sq := by positivity
        linarith
      exact (hmvt.trans (hle1.trans hle2)).trans_lt hsq_η
    have hcr_diff : |c_r s0 - c_r w₀| ≤ ε_1 := hηcr_le s0 w₀ (hG.2.1.trans (by norm_num)) (hw.trans (by norm_num)) hs0_w0
    have ht1 : |d0 / s_sq - c_r w₀| ≤ c_min / (16 * (M_b1 * R_ext + 1)) := by
      have hsplit : d0 / s_sq - c_r w₀ =
          (u' / s_sq) * fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s0 r0) e0 -
          (fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s0 r0) e1 + c_r s0) + (c_r s0 - c_r w₀) := by
        dsimp only [d0]; field_simp [hsq0.ne']; ring
      have hu'_div : |u' / s_sq| ≤ 2 * M_all := by rw [abs_div, abs_of_pos hsq0, div_le_iff₀ hsq0]; exact hu'_bd
      have ha : |(u' / s_sq) * fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s0 r0) e0| ≤ 2 * M_all * ε_1 := by
        rw [abs_mul]; exact mul_le_mul hu'_div hU.2.1 (abs_nonneg _) (by positivity)
      have htri : |d0 / s_sq - c_r w₀| ≤ (2 * M_all + 2) * ε_1 := by
        rw [hsplit]
        have h1 := abs_add_le ((u' / s_sq) * fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s0 r0) e0 -
          (fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s0 r0) e1 + c_r s0)) (c_r s0 - c_r w₀)
        have h2 := abs_sub ((u' / s_sq) * fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s0 r0) e0)
          (fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s0 r0) e1 + c_r s0)
        linarith [ha, hU.2.2, hcr_diff]
      have h2 := mul_le_mul_of_nonneg_left hε1_cm (by linarith : (0 : ℝ) ≤ 2 * M_all + 2)
      have ha0 : (2 * M_all + 2 : ℝ) ≠ 0 := by linarith
      have hb0 : (M_b1 * R_ext + 1 : ℝ) ≠ 0 := by linarith [mul_pos hMb10 hRext0]
      have h3 : (2 * M_all + 2) * (c_min / (64 * (2 * M_all + 2) * (M_b1 * R_ext + 1))) = c_min / (64 * (M_b1 * R_ext + 1)) := by
        field_simp [ha0, hb0]
      have hp : 0 < M_b1 * R_ext + 1 := by linarith [mul_pos hMb10 hRext0]
      have h4 : c_min / (64 * (M_b1 * R_ext + 1)) ≤ c_min / (16 * (M_b1 * R_ext + 1)) :=
        div_le_div_of_nonneg_left hcmin0.le (by linarith) (by linarith)
      linarith
    have hd_bd (k : Fin 4) : |u' * fderiv ℝ (fun x : Euc 2 => h_core x k) (mk2 s0 r0) e0 -
        s_sq * fderiv ℝ (fun x : Euc 2 => h_core x k) (mk2 s0 r0) e1| ≤ M_all * (2 * M_all + 1) * s_sq := by
      have hk0 := hMall_le s0 r0 (hG.2.1.trans (by norm_num)) (hG.1.trans (by linarith [hδcol0])) k 0
      have hk1 := hMall_le s0 r0 (hG.2.1.trans (by norm_num)) (hG.1.trans (by linarith [hδcol0])) k 1
      have htri := abs_sub (u' * fderiv ℝ (fun x : Euc 2 => h_core x k) (mk2 s0 r0) e0)
        (s_sq * fderiv ℝ (fun x : Euc 2 => h_core x k) (mk2 s0 r0) e1)
      rw [abs_mul, abs_mul, abs_of_pos hsq0] at htri
      have hm1 := mul_le_mul hu'_bd hk0 (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hk1 hsq0.le
      linarith [show 2 * M_all * s_sq * M_all + s_sq * M_all = M_all * (2 * M_all + 1) * s_sq by ring]
    have hsqn : Real.sqrt (v0 ^ 2 + v1 ^ 2) = ‖euc4SndCLM (h_core (mk2 s0 r0))‖ := by
      rw [← s1sg_snd_norm_sq (h_core (mk2 s0 r0)), Real.sqrt_sq (norm_nonneg _)]
    have hv0_bd : |v0| ≤ 9 / 8 := by
      have hsq := s1sg_snd_norm_sq (h_core (mk2 s0 r0))
      have h98 : ‖euc4SndCLM (h_core (mk2 s0 r0))‖ ^ 2 ≤ (9 / 8 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hG.2.2.2.2.2.1 2
      have hv0sq : v0 ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by linarith [sq_nonneg v1]
      rw [← sq_abs] at hv0sq; nlinarith [abs_nonneg v0]
    have ht2 := s1sg_wraw_err2_bound (v0 := v0) (v1 := v1) (d0 := d0) (d1 := d1) (n := Real.sqrt (v0 ^ 2 + v1 ^ 2))
      hcmax1 hMall1 hRext0 hMb10 hsq0 hsq_half hCv3_eq hsq_Cv3 hsq_n
      (hd_bd 2) (hd_bd 3) (by rw [hsqn]; exact hG.2.2.2.2.1) hv0_bd hG.2.2.2.2.2.2.2.1
    have htri : |d0 / s_sq - ((1 - s_sq) / s_sq) * (v1 * (d0 * v1 - v0 * d1) / (Real.sqrt (v0 ^ 2 + v1 ^ 2)) ^ 3) - c_r w₀| ≤
        |d0 / s_sq - c_r w₀| + |((1 - s_sq) / s_sq) * (v1 * (d0 * v1 - v0 * d1) / (Real.sqrt (v0 ^ 2 + v1 ^ 2)) ^ 3)| := by
      have heq : d0 / s_sq - ((1 - s_sq) / s_sq) * (v1 * (d0 * v1 - v0 * d1) / (Real.sqrt (v0 ^ 2 + v1 ^ 2)) ^ 3) - c_r w₀ =
          (d0 / s_sq - c_r w₀) - ((1 - s_sq) / s_sq) * (v1 * (d0 * v1 - v0 * d1) / (Real.sqrt (v0 ^ 2 + v1 ^ 2)) ^ 3) := by ring
      rw [heq]; exact abs_sub _ _
    have hsum : c_min / (16 * (M_b1 * R_ext + 1)) + c_min / (16 * (M_b1 * R_ext + 1)) = c_min / (8 * (M_b1 * R_ext + 1)) := by
      have hp : (M_b1 * R_ext + 1 : ℝ) ≠ 0 := by linarith [mul_pos hMb10 hRext0]
      field_simp [hp]; ring
    linarith
  have hW_val0 (w₀ : ℝ) (hw : |w₀| ≤ 5 / 32 + 1 / 128) : W_raw w₀ 0 = 1 := by
    have hG := hBox w₀ 0 hw (by linarith [hδτ0]) hRext0.le
    have hr : 1 - s_sq * (0 : ℝ) = 1 := by ring
    have hs : u_of (w₀, 1 - s_sq * 0) = w₀ := by rw [hr]; exact hu_bdy w₀ (hw.trans (by norm_num))
    have hb : h_core (mk2 (u_of (w₀, 1 - s_sq * 0)) (1 - s_sq * 0)) = WithLp.toLp 2 ![w₀, c₁, 1, 0] := by
      rw [hs, hr]; exact h_bdy w₀ (hw.trans_lt (by norm_num))
    have hW := hG.2.2.2.2.2.2.2.2.1; rw [hb] at hW
    have hn1 : ‖euc4SndCLM (WithLp.toLp 2 ![w₀, c₁, 1, 0])‖ = 1 := by
      have hsq := s1sg_snd_norm_sq (WithLp.toLp 2 ![w₀, c₁, 1, 0])
      change ‖euc4SndCLM (WithLp.toLp 2 ![w₀, c₁, 1, 0])‖ ^ 2 = (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 at hsq
      nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![w₀, c₁, 1, 0]))]
    rw [hn1] at hW; change W_raw w₀ 0 = ((1 + (1 - 1) / s_sq) / 1) * 1 at hW; simpa using hW
  intro w₀ τ hw hτ1 hτ2
  have hG := hBox w₀ τ hw hτ1 hτ2
  have hD := hW_deriv w₀ τ hw hτ1 hτ2
  have hDiff : |W_raw w₀ τ - (1 + c_r w₀ * τ)| ≤ c_min / (8 * (M_b1 * R_ext + 1)) * |τ| := by
    let Δ (t : ℝ) : ℝ := W_raw w₀ t - (1 + c_r w₀ * t)
    have hDm : ∀ t ∈ Set.uIcc 0 τ, DifferentiableAt ℝ Δ t ∧ |deriv Δ t| ≤ c_min / (8 * (M_b1 * R_ext + 1)) := fun t ht => by
      have ht_in : -δ_τ ≤ t ∧ t ≤ R_ext := by
        rw [Set.mem_uIcc] at ht; rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hδτ0], by linarith [hRext0]⟩
      have hdW := hW_deriv w₀ t hw ht_in.1 ht_in.2
      have hdL : HasDerivAt (fun x : ℝ => 1 + c_r w₀ * x) (c_r w₀) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (c_r w₀))
        have heq : ((fun _ : ℝ => (1 : ℝ)) + fun y : ℝ => c_r w₀ * id y) = fun x : ℝ => 1 + c_r w₀ * x := rfl
        rw [heq] at h; convert h using 1; ring
      have hdΔ : HasDerivAt Δ (deriv (W_raw w₀) t - c_r w₀) t := hdW.1.sub hdL
      exact ⟨hdΔ.differentiableAt, by rw [hdΔ.deriv]; exact hdW.2⟩
    have hmvt := s1sg_mvt_diff (fun t ht => (hDm t ht).1) (fun t ht => (hDm t ht).2)
    have hΔ0 : Δ 0 = 0 := by dsimp only [Δ]; rw [hW_val0 w₀ hw]; ring
    rw [hΔ0, sub_zero, sub_zero] at hmvt; exact hmvt
  exact ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.2, hD.1, hD.2, hDiff⟩

end SigmaGraphEucB1

#print axioms Poincare4DModern.Core.s1sg_2d_Wraw_deriv_bounds

end Poincare4DModern.Core
