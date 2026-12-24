/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphA2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1 Slice A3b0: Radial-Squeeze Calculus & Box Bounds (`SwFinal_99B_Step1SigmaGraphB0_4D`)
Zero-`SwFinal_99B`-dependency calculus lemmas and `W_raw` box bounds for `Step1SigmaGraphB1_4D`. -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SigmaGraphEucB0

lemma s1sg_rho_symm_formula {s_sq : ℝ} (hs0 : 0 < s_sq) (hs1 : s_sq < 1)
    {ρ : SmoothEucDiffeo 2}
    (hρ_lin : ∀ (r : ℝ) (u : Euc 2), 3 / 4 ≤ r → ‖u‖ = 1 →
      ρ.toEquiv (r • u) = (1 + s_sq * (r - 1)) • u)
    {v : Euc 2} (hv : 1 - s_sq / 4 ≤ ‖v‖) :
    ρ.toEquiv.symm v = ((1 + (‖v‖ - 1) / s_sq) / ‖v‖) • v := by
  have hnv : 0 < ‖v‖ := by linarith
  let r : ℝ := 1 + (‖v‖ - 1) / s_sq
  have hr : 3 / 4 ≤ r := by
    dsimp only [r]; have : -(1 / 4 : ℝ) ≤ (‖v‖ - 1) / s_sq := by rw [le_div_iff₀ hs0]; linarith
    linarith
  let u : Euc 2 := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hnv, inv_mul_cancel₀ hnv.ne']
  have h1 := hρ_lin r u hr hu
  have hfac : 1 + s_sq * (r - 1) = ‖v‖ := by dsimp only [r]; field_simp [hs0.ne']; ring
  rw [hfac, show ‖v‖ • u = v by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]] at h1
  have h2 := congrArg ρ.toEquiv.symm h1
  rw [ρ.toEquiv.symm_apply_apply] at h2
  rw [← h2]; dsimp only [r, u]; rw [smul_smul, ← div_eq_mul_inv]

lemma s1sg_deriv_quot_norm {v₀ v₁ : ℝ → ℝ} {t₀ d₀ d₁ : ℝ}
    (h0 : HasDerivAt v₀ d₀ t₀) (h1 : HasDerivAt v₁ d₁ t₀)
    (hpos : 0 < (v₀ t₀) ^ 2 + (v₁ t₀) ^ 2) :
    HasDerivAt (fun t => v₀ t / Real.sqrt ((v₀ t) ^ 2 + (v₁ t) ^ 2))
      (v₁ t₀ * (d₀ * v₁ t₀ - v₀ t₀ * d₁) / (Real.sqrt ((v₀ t₀) ^ 2 + (v₁ t₀) ^ 2)) ^ 3) t₀ := by
  have hsq : HasDerivAt (fun t => (v₀ t) ^ 2 + (v₁ t) ^ 2) (2 * v₀ t₀ * d₀ + 2 * v₁ t₀ * d₁) t₀ := by
    have ha : HasDerivAt (fun t => (v₀ t) ^ 2) (2 * v₀ t₀ * d₀) t₀ := by
      have h := h0.pow 2; convert h using 1; ring
    have hb : HasDerivAt (fun t => (v₁ t) ^ 2) (2 * v₁ t₀ * d₁) t₀ := by
      have h := h1.pow 2; convert h using 1; ring
    exact ha.add hb
  have hn : HasDerivAt (fun t => Real.sqrt ((v₀ t) ^ 2 + (v₁ t) ^ 2))
      ((2 * v₀ t₀ * d₀ + 2 * v₁ t₀ * d₁) / (2 * Real.sqrt ((v₀ t₀) ^ 2 + (v₁ t₀) ^ 2))) t₀ :=
    hsq.sqrt hpos.ne'
  convert h0.div hn (Real.sqrt_ne_zero'.mpr hpos) using 1
  set n := Real.sqrt ((v₀ t₀) ^ 2 + (v₁ t₀) ^ 2)
  have hn0 : n ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hnsq : n ^ 2 = (v₀ t₀) ^ 2 + (v₁ t₀) ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hn0]; rw [hnsq]; ring

lemma s1sg_mvt_diff {f : ℝ → ℝ} {a b M : ℝ}
    (hf : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ f t)
    (hM : ∀ t ∈ Set.uIcc a b, |deriv f t| ≤ M) :
    |f b - f a| ≤ M * |b - a| := by
  rcases le_total a b with hab | hba
  · have hsub : Set.Icc a b = Set.uIcc a b := (Set.uIcc_of_le hab).symm
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f hlt
        (fun t ht => (hf t (hsub ▸ ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hf t (hsub ▸ Set.Ioo_subset_Icc_self ht)).differentiableWithinAt)
      have hbd := hM c (hsub ▸ Set.Ioo_subset_Icc_self hc)
      rw [hce, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hbd
      rwa [abs_of_pos (sub_pos.mpr hlt)]
  · have hsub : Set.Icc b a = Set.uIcc a b := (Set.uIcc_of_ge hba).symm
    rcases eq_or_lt_of_le hba with rfl | hlt
    · simp
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f hlt
        (fun t ht => (hf t (hsub ▸ ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hf t (hsub ▸ Set.Ioo_subset_Icc_self ht)).differentiableWithinAt)
      have hbd := hM c (hsub ▸ Set.Ioo_subset_Icc_self hc)
      rw [hce, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hbd
      rw [abs_sub_comm b a, abs_sub_comm (f b) (f a), abs_of_pos (sub_pos.mpr hlt)]; exact hbd

lemma s1sg_core_r_hasDeriv {δ_r : ℝ} {h_core : Euc 2 → Euc4}
    (h_cd : ContDiffOn ℝ ∞ h_core {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r})
    (k : Fin 4) {s t : ℝ} (hs : |s| < 3 / 16) (ht : |t - 1| < δ_r) :
    HasDerivAt (fun ρ : ℝ => h_core (WithLp.toLp 2 ![s, ρ]) k)
      (fderiv ℝ (fun x : Euc 2 => h_core x k) (WithLp.toLp 2 ![s, t]) (EuclideanSpace.single 1 (1 : ℝ))) t := by
  have hΩ : IsOpen {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r} :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const)
  have hda : DifferentiableAt ℝ (fun x : Euc 2 => h_core x k) (WithLp.toLp 2 ![s, t]) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn.comp h_cd (fun _ _ => Set.mem_univ _)).differentiableOn
      (by simp)).differentiableAt (hΩ.mem_nhds ⟨hs, ht⟩)
  have h1 : HasDerivAt (fun ρ : ℝ => (WithLp.toLp 2 ![s, ρ] : Euc 2)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
    have hE : (fun ρ : ℝ => (WithLp.toLp 2 ![s, ρ] : Euc 2)) =
        fun ρ : ℝ => (WithLp.toLp 2 ![s, 0] : Euc 2) + ρ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext ρ; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hE]; simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
      (WithLp.toLp 2 ![s, 0] : Euc 2)
  exact hda.hasFDerivAt.comp_hasDerivAt t h1

/-- Elementary `v`-norm and `ρ_sh⁻¹` box estimate (isolated from outer context for fast elaboration). -/
lemma s1sg_box_v_estimates {c_max M_all R_ext s_sq ε_g K_v3 : ℝ}
    (hcmax1 : 1 ≤ c_max) (hMall1 : 1 ≤ M_all) (hRext0 : 0 < R_ext) (hsq0 : 0 < s_sq) (hsq_half : s_sq ≤ 1 / 2)
    (hKv3_eq : K_v3 = 2 * (1 + (2 * c_max + M_all) * R_ext) * M_all * R_ext)
    (hsq_eg : (K_v3 + M_all * R_ext) * s_sq ≤ ε_g)
    (hsq_n : (2 * c_max + M_all) * R_ext * s_sq ≤ 1 / 8)
    {ρ_sh : SmoothEucDiffeo 2}
    (hρ_lin : ∀ (r : ℝ) (u : Euc 2), 3 / 4 ≤ r → ‖u‖ = 1 → ρ_sh.toEquiv (r • u) = (1 + s_sq * (r - 1)) • u)
    {v : Euc 2} {τ : ℝ} (hτ_abs : |τ| ≤ R_ext)
    (hV2_diff : |v 0 - 1| ≤ 2 * c_max * s_sq * |τ|)
    (hV3_diff : |v 1| ≤ M_all * s_sq * R_ext)
    (hv0_ge : 1 - s_sq / 8 ≤ v 0) :
    1 - s_sq / 8 ≤ ‖v‖ ∧ 7 / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 9 / 8 ∧
    (ρ_sh.toEquiv.symm v) 0 = ((1 + (‖v‖ - 1) / s_sq) / ‖v‖) * v 0 ∧
    |(ρ_sh.toEquiv.symm v) 1| ≤ ε_g := by
  have hsq1 : s_sq < 1 := hsq_half.trans_lt (by norm_num)
  have hsq_v : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hnv_ge : 1 - s_sq / 8 ≤ ‖v‖ := by
    have h0nn : 0 ≤ 1 - s_sq / 8 := by linarith
    have hsq1' : (1 - s_sq / 8) ^ 2 ≤ ‖v‖ ^ 2 := by rw [hsq_v]; nlinarith [sq_nonneg (v 1)]
    nlinarith [norm_nonneg v]
  have hv0_hi : v 0 ≤ 1 + 2 * c_max * s_sq * R_ext := by
    have h1 : v 0 - 1 ≤ 2 * c_max * s_sq * |τ| := (abs_le.mp hV2_diff).2
    have h2 : 2 * c_max * s_sq * |τ| ≤ 2 * c_max * s_sq * R_ext :=
      mul_le_mul_of_nonneg_left hτ_abs (by positivity)
    linarith
  have hnv_le' : ‖v‖ ≤ 1 + (2 * c_max + M_all) * s_sq * R_ext := by
    have h0nn : 0 ≤ v 0 := by linarith
    have h1sq : (v 1) ^ 2 ≤ (M_all * s_sq * R_ext) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hV3_diff 2
    have h0sq : (v 0) ^ 2 ≤ (1 + 2 * c_max * s_sq * R_ext) ^ 2 := pow_le_pow_left₀ h0nn hv0_hi 2
    have hrhs_nn : 0 ≤ 1 + (2 * c_max + M_all) * s_sq * R_ext := by positivity
    have hsq_le : ‖v‖ ^ 2 ≤ (1 + (2 * c_max + M_all) * s_sq * R_ext) ^ 2 := by
      rw [hsq_v]
      have hcross : 0 ≤ 2 * (1 + 2 * c_max * s_sq * R_ext) * (M_all * s_sq * R_ext) := by positivity
      linarith [show (1 + (2 * c_max + M_all) * s_sq * R_ext) ^ 2 =
        (1 + 2 * c_max * s_sq * R_ext) ^ 2 + 2 * (1 + 2 * c_max * s_sq * R_ext) * (M_all * s_sq * R_ext) +
        (M_all * s_sq * R_ext) ^ 2 by ring]
    nlinarith [norm_nonneg v]
  have hnv_le : ‖v‖ ≤ 9 / 8 := by
    have : (2 * c_max + M_all) * s_sq * R_ext = (2 * c_max + M_all) * R_ext * s_sq := by ring
    linarith
  have hρ_f := s1sg_rho_symm_formula hsq0 hsq1 hρ_lin (by linarith : 1 - s_sq / 4 ≤ ‖v‖)
  refine ⟨hnv_ge, by linarith, hnv_le, by rw [hρ_f]; rfl, ?_⟩
  rw [hρ_f]; change |((1 + (‖v‖ - 1) / s_sq) / ‖v‖) * v 1| ≤ ε_g
  have hfac_lo : 0 < 1 + (‖v‖ - 1) / s_sq := by
    have : -(1 / 4 : ℝ) ≤ (‖v‖ - 1) / s_sq := by rw [le_div_iff₀ hsq0]; linarith
    linarith
  have hfac_hi : 1 + (‖v‖ - 1) / s_sq ≤ 1 + (2 * c_max + M_all) * R_ext := by
    have : (‖v‖ - 1) / s_sq ≤ (2 * c_max + M_all) * R_ext := by
      rw [div_le_iff₀ hsq0]; linarith [show (2 * c_max + M_all) * R_ext * s_sq = (2 * c_max + M_all) * s_sq * R_ext by ring]
    linarith
  have hq_hi : (1 + (‖v‖ - 1) / s_sq) / ‖v‖ ≤ 2 * (1 + (2 * c_max + M_all) * R_ext) := by
    rw [div_le_iff₀ (by linarith)]
    have h78 : (1 / 2 : ℝ) ≤ ‖v‖ := by linarith
    have h1 : 1 + (‖v‖ - 1) / s_sq ≤ (1 + (2 * c_max + M_all) * R_ext) * (2 * ‖v‖) := by
      have : 1 ≤ 2 * ‖v‖ := by linarith
      exact hfac_hi.trans (le_mul_of_one_le_right (by positivity) this)
    linarith
  rw [abs_mul, abs_of_pos (div_pos hfac_lo (by linarith))]
  have hp := mul_le_mul hq_hi hV3_diff (abs_nonneg _) (by positivity)
  have hEq : 2 * (1 + (2 * c_max + M_all) * R_ext) * (M_all * s_sq * R_ext) = K_v3 * s_sq := by rw [hKv3_eq]; ring
  have hMr0 : 0 ≤ M_all * R_ext * s_sq := by positivity
  linarith

/-- Package setup + uniform box bounds for `W_raw` (used by `Step1SigmaGraphB1_4D`). -/
theorem s1sg_2d_Wraw_setup
    {c₁ δ_r ε_g : ℝ} (hδr0 : 0 < δ_r) (hεg0 : 0 < ε_g)
    (h_core : Euc 2 → Euc4)
    (h_cd : ContDiffOn ℝ ∞ h_core {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r})
    (h_bdy : ∀ s₁ : ℝ, |s₁| < 3 / 16 → h_core (WithLp.toLp 2 ![s₁, 1]) = WithLp.toLp 2 ![s₁, c₁, 1, 0])
    (h_cr_pos : ∀ s₁ : ℝ, |s₁| ≤ 23 / 128 → 0 < -(deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1)) :
    let c_r : ℝ → ℝ := fun s₁ => -(deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1)
    ∃ (c_min c_max M_all R_τ δ_τ M_b1 ε_1 η_cr δ_col C_v3 K_v3 s_cap : ℝ)
      (u_of : ℝ × ℝ → ℝ) (c_lin : ℝ → ℝ),
      0 < c_min ∧ 1 ≤ c_max ∧ 1 ≤ M_all ∧ R_τ = 2 / c_min ∧ 0 < δ_τ ∧ δ_τ ≤ 1 / 2 ∧
      δ_τ ≤ 1 / (16 * c_max) ∧ 0 < M_b1 ∧ (∀ t, |deriv (swV3BGlue04Bump1D 0 R_τ δ_τ) t| ≤ M_b1) ∧
      0 < ε_1 ∧ ε_1 ≤ 1 / 4 ∧ ε_1 ≤ c_min / (64 * (2 * M_all + 2) * (M_b1 * (R_τ + δ_τ) + 1)) ∧
      0 < η_cr ∧ (∀ s t, |s| ≤ 23 / 128 → |t| ≤ 23 / 128 → |s - t| < η_cr → |c_r s - c_r t| ≤ ε_1) ∧
      0 < δ_col ∧ δ_col < δ_r ∧
      C_v3 = 16 * M_all ^ 2 * (2 * M_all + 1) * (R_τ + δ_τ) * (M_b1 * (R_τ + δ_τ) + 1) + 1 ∧
      K_v3 = 2 * (1 + (2 * c_max + M_all) * (R_τ + δ_τ)) * M_all * (R_τ + δ_τ) ∧
      0 < s_cap ∧ s_cap ≤ 1 / 2 ∧
      s_cap * (R_τ + δ_τ) ≤ δ_col / 2 ∧
      2 * M_all * (R_τ + δ_τ) * s_cap < η_cr ∧
      C_v3 * s_cap ≤ c_min / 16 ∧
      (K_v3 + M_all * (R_τ + δ_τ)) * s_cap ≤ ε_g ∧
      (2 * c_max + M_all) * (R_τ + δ_τ) * s_cap ≤ 1 / 8 ∧
      ContDiff ℝ ∞ u_of ∧ ContDiff ℝ ∞ c_lin ∧
      (∀ w₀, |w₀| ≤ 11 / 64 → u_of (w₀, 1) = w₀) ∧
      (∀ w₀ r, |w₀| ≤ 5 / 32 + 1 / 128 → |r - 1| ≤ δ_col →
        |u_of (w₀, r)| ≤ 11 / 64 ∧ h_core (WithLp.toLp 2 ![u_of (w₀, r), r]) 0 = w₀) ∧
      (∀ w₀, |w₀| ≤ 11 / 64 → c_lin w₀ = c_r w₀) ∧ (∀ w₀, c_min ≤ c_lin w₀) ∧
      (∀ s₁, |s₁| ≤ 23 / 128 → c_min ≤ c_r s₁ ∧ c_r s₁ ≤ c_max) ∧
      (∀ s₁ r, |s₁| ≤ 11 / 64 → |r - 1| ≤ δ_col → u_of (h_core (WithLp.toLp 2 ![s₁, r]) 0, r) = s₁) ∧
      (∀ s₁ r, |s₁| ≤ 23 / 128 → |r - 1| ≤ δ_col → ∀ (k : Fin 4) (j : Fin 2),
        |fderiv ℝ (fun x : Euc 2 => h_core x k) (WithLp.toLp 2 ![s₁, r]) (EuclideanSpace.single j (1 : ℝ))| ≤ M_all) ∧
      (∀ s r, |s| ≤ 23 / 128 → |r - 1| ≤ δ_col →
        |fderiv ℝ (fun x : Euc 2 => h_core x 0) (WithLp.toLp 2 ![s, r]) (EuclideanSpace.single 0 (1 : ℝ)) - 1| ≤ ε_1 ∧
        |fderiv ℝ (fun x : Euc 2 => h_core x 2) (WithLp.toLp 2 ![s, r]) (EuclideanSpace.single 0 (1 : ℝ))| ≤ ε_1 ∧
        |fderiv ℝ (fun x : Euc 2 => h_core x 2) (WithLp.toLp 2 ![s, r]) (EuclideanSpace.single 1 (1 : ℝ)) + c_r s| ≤ ε_1) ∧
      (∀ (k : Fin 4) (s r : ℝ), |s| ≤ 11 / 64 → |r - 1| ≤ δ_col →
        |h_core (WithLp.toLp 2 ![s, r]) k - h_core (WithLp.toLp 2 ![s, 1]) k| ≤ M_all * |r - 1|) ∧
      (∀ s₁ r, |s₁| ≤ 11 / 64 → 1 - δ_col ≤ r → r ≤ 1 →
        1 + (c_min / 2) * (1 - r) ≤ h_core (WithLp.toLp 2 ![s₁, r]) 2) := by
  classical
  intro c_r
  obtain ⟨c_min, c_max, M_all, δ_u, u_of, hcmin0, hcmax1, hMall1, hδu0, hδu_lt,
    hcr_bd, hMall_le, hUnif, hu_cd, hu_bdy, hu_inv, hu_left⟩ :=
    s1sg_T0_invert_firstCoord hδr0 (by norm_num : (0 : ℝ) < 1 / 128) h_core h_cd h_bdy h_cr_pos
  let Ω : Set (Euc 2) := {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const)
  let mk2 (s r : ℝ) : Euc 2 := WithLp.toLp 2 ![s, r]
  have hmk2_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => mk2 p.1 p.2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_fst; exact contDiff_snd)
  have hcr_cd : ContDiffOn ℝ ∞ c_r {s : ℝ | |s| < 3 / 16} := by
    have hEq : Set.EqOn c_r (fun s => -(fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s 1) (EuclideanSpace.single 1 (1 : ℝ))))
        {s : ℝ | |s| < 3 / 16} := fun s hs => by
      dsimp only [c_r]; rw [(s1sg_core_r_hasDeriv h_cd 2 hs (by simpa)).deriv]
    have hcd2 : ContDiffOn ℝ ∞ (fun q : Euc 2 => fderiv ℝ (fun x : Euc 2 => h_core x 2) q (EuclideanSpace.single 1 (1 : ℝ))) Ω :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn.comp h_cd (fun _ _ => Set.mem_univ _)).fderiv_of_isOpen
        hΩ_open (by simp)).clm_apply contDiffOn_const
    exact ((hcd2.comp (hmk2_cd.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
      (fun s hs => ⟨hs, by change |(1 : ℝ) - 1| < δ_r; simpa⟩)).neg).congr hEq
  let R_τ : ℝ := 2 / c_min
  let δ_τ : ℝ := min (1 / 2) (1 / (16 * c_max))
  have hRτ0 : 0 < R_τ := div_pos (by norm_num) hcmin0
  have hδτ0 : 0 < δ_τ := lt_min (by norm_num) (by positivity)
  obtain ⟨M_b1, hMb10, hMb1_bd⟩ := s1sg_bump1D_deriv_bound (a := 0) (b := R_τ) (δ := δ_τ) hRτ0.le hδτ0
  let R_ext : ℝ := R_τ + δ_τ
  have hRext0 : 0 < R_ext := add_pos hRτ0 hδτ0
  let ε_1 : ℝ := min (1 / 4) (c_min / (64 * (2 * M_all + 2) * (M_b1 * R_ext + 1)))
  have hε10 : 0 < ε_1 := lt_min (by norm_num) (by positivity)
  have hcr_uc : UniformContinuousOn c_r (Icc (-(23 / 128 : ℝ)) (23 / 128)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hcr_cd.continuousOn.mono fun s hs => by
      change |s| < 3 / 16; linarith [abs_le.mpr hs])
  obtain ⟨η_cr, hηcr0, hηcr_le⟩ := Metric.uniformContinuousOn_iff.mp hcr_uc ε_1 hε10
  obtain ⟨δ_1, hδ10, hδ1_u, hU1⟩ := hUnif ε_1 hε10
  let δ_col : ℝ := δ_1 / 2
  have hδcol0 : 0 < δ_col := half_pos hδ10
  have hδcol_u2 : δ_col ≤ δ_u / 2 := by dsimp only [δ_col]; linarith
  have hδcol_r : δ_col < δ_r := by dsimp only [δ_col]; linarith
  let C_v3 : ℝ := 16 * M_all ^ 2 * (2 * M_all + 1) * R_ext * (M_b1 * R_ext + 1) + 1
  let K_v3 : ℝ := 2 * (1 + (2 * c_max + M_all) * R_ext) * M_all * R_ext
  let s_cap : ℝ := min (min (1 / 2) (δ_col / (2 * R_ext)))
    (min (min (η_cr / (4 * M_all * R_ext + 1)) (c_min / (16 * C_v3)))
         (min (ε_g / (K_v3 + M_all * R_ext + 1)) (1 / (8 * (2 * c_max + M_all) * R_ext + 1))))
  have hscap0 : 0 < s_cap := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  let c_lin (w₀ : ℝ) : ℝ :=
    swBBPushPlateau1D (11 / 64) (23 / 128) w₀ * c_r w₀ + (1 - swBBPushPlateau1D (11 / 64) (23 / 128) w₀) * c_min
  have hclin_cd : ContDiff ℝ ∞ c_lin := by
    have h1 : ContDiff ℝ ∞ (fun w₀ => swBBPushPlateau1D (11 / 64) (23 / 128) w₀ * c_r w₀) := by
      rw [contDiff_iff_contDiffAt]; intro w₀
      by_cases hw : |w₀| < 3 / 16
      · exact (swBBPushPlateau1D_contDiff _ _).contDiffAt.mul
          (hcr_cd.contDiffAt ((isOpen_lt continuous_abs continuous_const).mem_nhds hw))
      · have h0 : (fun t => swBBPushPlateau1D (11 / 64) (23 / 128) t * c_r t) =ᶠ[nhds w₀] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (by
            have : 3 / 16 ≤ |w₀| := not_lt.mp hw; linarith : (23 / 128 : ℝ) < |w₀|)] with t ht
          rw [swBBPushPlateau1D_zero_of_ge (a := 11 / 64) (b := 23 / 128) (by norm_num) (by norm_num) ht.le, zero_mul]
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0
    exact h1.add ((contDiff_const.sub (swBBPushPlateau1D_contDiff _ _)).mul contDiff_const)
  have hmvt_k (k : Fin 4) (s r : ℝ) (hs : |s| ≤ 11 / 64) (hr : |r - 1| ≤ δ_col) :
      |h_core (mk2 s r) k - h_core (mk2 s 1) k| ≤ M_all * |r - 1| := by
    apply s1sg_mvt_diff (a := 1) (b := r)
    · intro t ht
      have ht_bd : |t - 1| ≤ δ_col := by
        rw [Set.mem_uIcc] at ht; rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hr).1], by linarith [(abs_le.mp hr).2]⟩
      exact (s1sg_core_r_hasDeriv h_cd k (hs.trans_lt (by norm_num)) (ht_bd.trans_lt hδcol_r)).differentiableAt
    · intro t ht
      have ht_bd : |t - 1| ≤ δ_col := by
        rw [Set.mem_uIcc] at ht; rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hr).1], by linarith [(abs_le.mp hr).2]⟩
      rw [(s1sg_core_r_hasDeriv h_cd k (hs.trans_lt (by norm_num)) (ht_bd.trans_lt hδcol_r)).deriv]
      exact hMall_le s t (hs.trans (by norm_num)) (ht_bd.trans (by linarith [hδcol_u2, hδu0])) k 1
  have h2_ge (s r : ℝ) (hs : |s| ≤ 11 / 64) (hlo : 1 - δ_col ≤ r) (hhi : r ≤ 1) :
      1 + (c_min / 2) * (1 - r) ≤ h_core (mk2 s r) 2 := by
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · have hb : h_core (mk2 s 1) 2 = 1 := by change h_core (WithLp.toLp 2 ![s, 1]) 2 = 1; rw [h_bdy s (hs.trans_lt (by norm_num))]; rfl
      linarith
    · have hD : ∀ t ∈ Set.Icc r 1, HasDerivAt (fun ρ => h_core (mk2 s ρ) 2)
          (fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s t) (EuclideanSpace.single 1 (1 : ℝ))) t ∧
          |fderiv ℝ (fun x : Euc 2 => h_core x 2) (mk2 s t) (EuclideanSpace.single 1 (1 : ℝ)) + c_r s| ≤ ε_1 := fun t ht => by
        have ht_bd : |t - 1| ≤ δ_col := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact ⟨s1sg_core_r_hasDeriv h_cd 2 (hs.trans_lt (by norm_num)) (ht_bd.trans_lt hδcol_r),
          (hU1 s t (hs.trans (by norm_num)) (ht_bd.trans (by dsimp only [δ_col]; linarith))).2.2.2.2.2.2⟩
      obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (fun ρ => h_core (mk2 s ρ) 2) hlt
        (fun t ht => (hD t ht).1.continuousAt.continuousWithinAt)
        (fun t ht => (hD t (Set.Ioo_subset_Icc_self ht)).1.differentiableAt.differentiableWithinAt)
      have hdc := hD c (Set.Ioo_subset_Icc_self hc)
      rw [hdc.1.deriv] at hce
      have hcr := (hcr_bd s (hs.trans (by norm_num))).1
      have hε_cm : ε_1 ≤ c_min / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_left hcmin0.le (by norm_num)
        (by have h1 : 1 ≤ 2 * M_all + 2 := by linarith
            have h2 : 1 ≤ M_b1 * R_ext + 1 := by linarith [mul_pos hMb10 hRext0]
            nlinarith))
      have hle : (h_core (mk2 s 1) 2 - h_core (mk2 s r) 2) / (1 - r) ≤ -(c_min / 2) := by
        rw [← hce]; linarith [(abs_le.mp hdc.2).2]
      rw [div_le_iff₀ (sub_pos.mpr hlt)] at hle
      have hb : h_core (mk2 s 1) 2 = 1 := by change h_core (WithLp.toLp 2 ![s, 1]) 2 = 1; rw [h_bdy s (hs.trans_lt (by norm_num))]; rfl
      linarith
  have hsc_dcol : s_cap * R_ext ≤ δ_col / 2 := by
    have h1 : s_cap ≤ δ_col / (2 * R_ext) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R_ext)] at h1; linarith
  have hsc_η : 2 * M_all * R_ext * s_cap < η_cr := by
    have h1 : s_cap ≤ η_cr / (4 * M_all * R_ext + 1) := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_all * R_ext + 1)] at h1
    have h0 : 0 ≤ M_all * R_ext := mul_nonneg (by linarith) hRext0.le
    have : 2 * M_all * R_ext * s_cap < (4 * M_all * R_ext + 1) * s_cap := by nlinarith [hscap0]
    linarith [show s_cap * (4 * M_all * R_ext + 1) = (4 * M_all * R_ext + 1) * s_cap by ring]
  have hsc_Cv3 : C_v3 * s_cap ≤ c_min / 16 := by
    have h1 : s_cap ≤ c_min / (16 * C_v3) := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * C_v3)] at h1; linarith
  have hsc_eg : (K_v3 + M_all * R_ext) * s_cap ≤ ε_g := by
    have h1 : s_cap ≤ ε_g / (K_v3 + M_all * R_ext + 1) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < K_v3 + M_all * R_ext + 1)] at h1
    linarith [show (K_v3 + M_all * R_ext) * s_cap ≤ s_cap * (K_v3 + M_all * R_ext + 1) by nlinarith [hscap0]]
  have hsc_n : (2 * c_max + M_all) * R_ext * s_cap ≤ 1 / 8 := by
    have h1 : s_cap ≤ 1 / (8 * (2 * c_max + M_all) * R_ext + 1) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (2 * c_max + M_all) * R_ext + 1)] at h1
    linarith [show 8 * ((2 * c_max + M_all) * R_ext * s_cap) ≤ s_cap * (8 * (2 * c_max + M_all) * R_ext + 1) by nlinarith [hscap0]]
  refine ⟨c_min, c_max, M_all, R_τ, δ_τ, M_b1, ε_1, η_cr, δ_col, C_v3, K_v3, s_cap, u_of, c_lin,
    hcmin0, hcmax1, hMall1, rfl, hδτ0, min_le_left _ _, min_le_right _ _, hMb10, hMb1_bd,
    hε10, min_le_left _ _, min_le_right _ _, hηcr0,
    fun s t hs ht hst => le_of_lt (by simpa [Real.dist_eq] using hηcr_le s (abs_le.mp hs) t (abs_le.mp ht) (by simpa [Real.dist_eq] using hst)),
    hδcol0, hδcol_r, rfl, rfl, hscap0, (min_le_left _ _).trans (min_le_left _ _),
    hsc_dcol, hsc_η, hsc_Cv3, hsc_eg, hsc_n, hu_cd, hclin_cd, hu_bdy,
    fun w₀ r hw hr => ⟨(hu_inv w₀ r hw (hr.trans hδcol_u2)).1, (hu_inv w₀ r hw (hr.trans hδcol_u2)).2.1⟩,
    fun w₀ hw => by dsimp only [c_lin]; rw [swBBPushPlateau1D_one_of_le (a := 11 / 64) (b := 23 / 128) (by norm_num) (by norm_num) hw]; ring,
    fun w₀ => by
      by_cases hw : |w₀| ≤ 23 / 128
      · have hb := swBBPushPlateau1D_bounds (11 / 64) (23 / 128) w₀; have hc := (hcr_bd w₀ hw).1; dsimp only [c_lin]; nlinarith
      · push Not at hw; dsimp only [c_lin]; rw [swBBPushPlateau1D_zero_of_ge (a := 11 / 64) (b := 23 / 128) (by norm_num) (by norm_num) hw.le]; linarith,
    hcr_bd, fun s₁ r hs hr => hu_left s₁ r hs (hr.trans hδcol_u2),
    fun s₁ r hs hr k j => hMall_le s₁ r hs (hr.trans (by linarith [hδcol_u2, hδu0])) k j,
    fun s r hs hr => let h := hU1 s r hs (hr.trans (by dsimp only [δ_col]; linarith)); ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
    hmvt_k, h2_ge⟩

end SigmaGraphEucB0

#print axioms Poincare4DModern.Core.s1sg_2d_Wraw_setup

end Poincare4DModern.Core
