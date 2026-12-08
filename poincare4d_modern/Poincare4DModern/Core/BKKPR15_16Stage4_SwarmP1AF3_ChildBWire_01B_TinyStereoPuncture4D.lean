import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_01A_StereoChartsAndCaps4D

/-!
# Frontier #3 `Sub2.5` `ChildB` — Module ChildBWire_01B: Tiny Stereographic Puncture
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_01B_TinyStereoPuncture4D`)

Split from `ChildBWire_01_StereoPunctureModel4D` for fast modular compilation.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

section GL2PosPathAndTinyPuncture

set_option maxHeartbeats 3200000 in
/-- **Tiny-Disc Stereographic Puncture (`childBWire_exists_tiny_stereo_puncture`)**:
Given `g : Euc 2 → Euc 2` smooth on `ball 0 r_dom` with `g 0 = 0` and bijective `J_g := fderiv ℝ g 0`,
builds `flipY : Bool`, `r_tiny ∈ (0, min (r_dom / 4) (1/16))`, `δ_σ ∈ (0, 1/16)`, a strictly
decreasing smooth radius function `r_rad : ℝ → ℝ` (`r_rad 1 = r_tiny`), and a smooth embedding
`σ_tiny : Euc 2 → Euc 3` on `ball 0 (1 + δ_σ)` matching:
- `childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus (4 • childBWireReflY flipY u))` on `‖u‖ ≤ 1/2`,
- `childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g (r_rad ‖u‖ • (‖u‖⁻¹ • u))))` on `7/8 ≤ ‖u‖ < 1 + δ_σ`,
and mapping `closedBall 0 1` bijectively onto `S² \ (childBWireRotZ swarmZeroAngle ∘ childBWireInvStereoMinus ∘ g '' ball 0 r_tiny)`! -/
theorem childBWire_exists_tiny_stereo_puncture
    {r_dom : ℝ} (hr_dom : 0 < r_dom)
    {g : Euc 2 → Euc 2} (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_dom))
    (hg_0 : g 0 = 0)
    (hg_bij : Function.Bijective (fderiv ℝ g 0)) :
    ∃ (flipY : Bool) (r_tiny δ_σ : ℝ) (r_rad : ℝ → ℝ) (σ_tiny : Euc 2 → Euc 3),
      0 < r_tiny ∧ 4 * r_tiny < r_dom ∧
      0 < δ_σ ∧ δ_σ ≤ 1 / 16 ∧
      ContDiffOn ℝ ∞ r_rad (Set.Ioi (0 : ℝ)) ∧
      StrictAntiOn r_rad (Set.Ioi (0 : ℝ)) ∧
      (∀ ρ, 0 < ρ → 0 < r_rad ρ) ∧
      r_rad 1 = r_tiny ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → r_rad ρ < r_dom / 2) ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → deriv r_rad ρ < 0) ∧
      ContDiffOn ℝ ∞ σ_tiny (Metric.ball (0 : Euc 2) (1 + δ_σ)) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → ‖σ_tiny u‖ = 1) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ_tiny u)) ∧
      Set.InjOn σ_tiny (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2)) ∧
      (∀ u, ‖u‖ ≤ 1 / 2 →
        σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY u))) ∧
      (∀ u, 7 / 8 ≤ ‖u‖ → ‖u‖ < 1 + δ_σ →
        σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g (r_rad ‖u‖ • (‖u‖⁻¹ • u))))) ∧
      (∀ p : Euc 3, ‖p‖ = 1 →
        (p ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 ↔
          p ∉ (fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) ''
            Metric.ball (0 : Euc 2) r_tiny)) ∧
      (∀ u, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 →
        σ_tiny u ∉ (fun z => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z))) ''
          Metric.ball (0 : Euc 2) (1 / 2)) := by
  let J_g : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ g 0
  let J_eq : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective J_g.toLinearMap hg_bij).toContinuousLinearEquiv
  have hdet_ne : LinearMap.det J_g.toLinearMap ≠ 0 := by
    have hcomp : J_eq.symm.toLinearMap.comp J_g.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => J_eq.symm_apply_apply v
    have hmul : LinearMap.det J_eq.symm.toLinearMap * LinearMap.det J_g.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one hmul
  let flipY : Bool := if 0 < LinearMap.det J_g.toLinearMap then false else true
  let R_sgn : Euc 2 →L[ℝ] Euc 2 := childBWireReflY flipY
  let M : Euc 2 →L[ℝ] Euc 2 := J_g.comp R_sgn
  have hM_det : 0 < LinearMap.det M.toLinearMap := by
    have hmul : LinearMap.det M.toLinearMap =
        LinearMap.det J_g.toLinearMap * LinearMap.det R_sgn.toLinearMap :=
      LinearMap.det_comp _ _
    rw [hmul, childBWireReflY_det]
    by_cases hp : 0 < LinearMap.det J_g.toLinearMap
    · simp [flipY, hp]
    · have hneg : LinearMap.det J_g.toLinearMap < 0 := lt_of_le_of_ne (not_lt.mp hp) hdet_ne
      simp [flipY, hp]; linarith
  obtain ⟨P⟩ := childBWire_exists_gl2_pos_path M hM_det
  -- Step 1: Smooth step `s_gl(ρ)` transitioning from `0` (`ρ ≤ 21/32`) to `1` (`ρ ≥ 23/32`).
  let s_gl (ρ : ℝ) : ℝ := Real.smoothTransition (16 * (ρ - 21 / 32))
  have hsgl_cd : ContDiff ℝ ∞ s_gl :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hst_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hst_der_cont : Continuous (deriv Real.smoothTransition) :=
    hst_cd.continuous_deriv (by simp)
  obtain ⟨M_st0, hMst0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hst_der_cont.continuousOn
  let M_st : ℝ := max 1 M_st0
  have hMst_pos : 0 < M_st := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hst_der_bd (t : ℝ) : |deriv Real.smoothTransition t| ≤ M_st := by
    by_cases h0 : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds h0] with x hx using Real.smoothTransition.zero_of_nonpos hx.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hMst_pos.le
    · by_cases h1 : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds h1] with x hx using Real.smoothTransition.one_of_one_le hx.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact hMst_pos.le
      · push Not at h0 h1
        have hle := (hMst0 t ⟨h0, h1⟩).trans (le_max_right (1 : ℝ) M_st0)
        simpa [Real.norm_eq_abs, M_st] using hle
  let L_s : ℝ := 16 * M_st
  have hLs_pos : 0 < L_s := by positivity
  have hsgl_der_bd (ρ : ℝ) : |deriv s_gl ρ| ≤ L_s := by
    have hd : HasDerivAt s_gl (deriv Real.smoothTransition (16 * (ρ - 21 / 32)) * 16) ρ := by
      have h1 : HasDerivAt (fun x : ℝ => 16 * (x - 21 / 32)) 16 ρ := by
        simpa using (hasDerivAt_id ρ |>.sub_const (21 / 32 : ℝ)).const_mul 16
      exact (hst_cd.differentiable (by simp) _).hasDerivAt.comp ρ h1
    rw [hd.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    dsimp only [L_s]; linarith [hst_der_bd (16 * (ρ - 21 / 32))]
  have hsgl_lip (ρ₁ ρ₂ : ℝ) : |s_gl ρ₂ - s_gl ρ₁| ≤ L_s * |ρ₂ - ρ₁| := by
    have hdiff : ∀ x : ℝ, HasDerivAt s_gl (deriv s_gl x) x := fun x =>
      (hsgl_cd.differentiable (by simp) x).hasDerivAt
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hdiff x).hasDerivWithinAt) (fun x _ => by simpa [Real.norm_eq_abs] using hsgl_der_bd x)
      convex_univ (mem_univ ρ₁) (mem_univ ρ₂)
    simpa [Real.norm_eq_abs] using h1
  -- Step 2: Exponential decay rate `K` & perturbation tolerance `ε_L` (both independent of `r_tiny`!)
  let K : ℝ := P.M_1 * L_s + 1
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith [mul_pos P.hM1_pos hLs_pos]
  have hK_pos : 0 < K := by linarith
  let C_H : ℝ := 2 * M_st * Real.exp (9 * K / 16) / (Real.exp (K / 2) - Real.exp (K / 4))
  have hden_CH : 0 < Real.exp (K / 2) - Real.exp (K / 4) := by
    have : K / 4 < K / 2 := by linarith
    linarith [Real.exp_strictMono this]
  have hCH_pos : 0 < C_H := div_pos (by positivity) hden_CH
  let ε_L : ℝ := min (1 / (4 * (C_H + 1) * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1))) (1 / (64 * P.C_inv))
  have hεL_pos : 0 < ε_L := lt_min (div_pos zero_lt_one (by positivity))
    (div_pos zero_lt_one (mul_pos (by norm_num) P.hCinv_pos))
  -- Step 3: Continuity of `fderiv ℝ g` at `0` yields `r_good > 0` where `‖fderiv g v - J_g‖ ≤ ε_L`
  have hg_cd0 : ContDiffAt ℝ ∞ g 0 := hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_dom))
  have hfd_cont : ContinuousAt (fderiv ℝ g) 0 := hg_cd0.continuousAt_fderiv (by simp)
  obtain ⟨r_good0, hrg0_pos, hrg0_sub⟩ := Metric.continuousAt_iff.mp hfd_cont ε_L hεL_pos
  let r_good : ℝ := min (r_dom / 2) r_good0
  have hrg_pos : 0 < r_good := lt_min (half_pos hr_dom) hrg0_pos
  -- Choose `r_tiny > 0` small enough that `R_hi := r_tiny * exp(9*K/32) < r_good` and `f_2 < f_1` on `[1/2, 5/8]`!
  let r_tiny : ℝ := min (r_good / (2 * Real.exp (K / 2))) (min (Real.exp (-K / 2 - 2)) (1 / (16 * Real.exp (K / 2))))
  have hrtiny_pos : 0 < r_tiny :=
    lt_min (div_pos hrg_pos (by positivity)) (lt_min (Real.exp_pos _) (div_pos zero_lt_one (by positivity)))
  have hrtiny_exp_rg : r_tiny * Real.exp (K / 2) ≤ r_good / 2 := by
    have h1 : r_tiny ≤ r_good / (2 * Real.exp (K / 2)) := min_le_left _ _
    have h2 : r_tiny * Real.exp (K / 2) ≤ (r_good / (2 * Real.exp (K / 2))) * Real.exp (K / 2) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : (r_good / (2 * Real.exp (K / 2))) * Real.exp (K / 2) = r_good / 2 := by
      field_simp [(Real.exp_pos _).ne']
    linarith
  have hrtiny_exp_16 : r_tiny * Real.exp (K / 2) ≤ 1 / 16 := by
    have h1 : r_tiny ≤ 1 / (16 * Real.exp (K / 2)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : r_tiny * Real.exp (K / 2) ≤ (1 / (16 * Real.exp (K / 2))) * Real.exp (K / 2) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : (1 / (16 * Real.exp (K / 2))) * Real.exp (K / 2) = 1 / 16 := by
      field_simp [(Real.exp_pos _).ne']
    linarith
  have hrtiny_log : Real.log r_tiny ≤ -K / 2 - 2 := by
    have h1 : r_tiny ≤ Real.exp (-K / 2 - 2) := (min_le_right _ _).trans (min_le_left _ _)
    calc Real.log r_tiny ≤ Real.log (Real.exp (-K / 2 - 2)) := Real.log_le_log hrtiny_pos h1
      _ = -K / 2 - 2 := Real.log_exp _
  have h4rtiny_lt : 4 * r_tiny < r_dom := by
    have he : 1 < Real.exp (K / 2) := Real.one_lt_exp_iff.mpr (by linarith)
    have h1 : r_tiny < r_good / 2 := by nlinarith [hrtiny_exp_rg, hrtiny_pos]
    have h2 : r_good ≤ r_dom / 2 := min_le_left _ _
    linarith
  -- Step 4: Single smooth strictly decreasing radial function `r_rad(ρ)` on `(0, ∞)`!
  -- Blends `f_1(ρ) = -log(4 * ρ)` (`ρ ≤ 1/2`) to `f_2(ρ) = log r_tiny + K * (1 - ρ)` (`ρ ≥ 5/8`).
  let χ_rad (ρ : ℝ) : ℝ := Real.smoothTransition (8 * (ρ - 1 / 2))
  let h_log (ρ : ℝ) : ℝ :=
    (1 - χ_rad ρ) * (-Real.log (4 * ρ)) + χ_rad ρ * (Real.log r_tiny + K * (1 - ρ))
  let r_rad (ρ : ℝ) : ℝ := Real.exp (h_log ρ)
  have hχrad_cd : ContDiff ℝ ∞ χ_rad :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hhlog_cd : ContDiffOn ℝ ∞ h_log (Set.Ioi (0 : ℝ)) := by
    have hlog_cd : ContDiffOn ℝ ∞ (fun ρ : ℝ => Real.log (4 * ρ)) (Set.Ioi (0 : ℝ)) :=
      fun ρ hρ => ((Real.contDiffAt_log (n := ∞)).mpr (by simp only [id_eq]; linarith [Set.mem_Ioi.mp hρ])).comp ρ
        (contDiff_const.mul contDiff_id).contDiffAt |>.contDiffWithinAt
    exact ((contDiff_const.sub hχrad_cd).contDiffOn.mul hlog_cd.neg).add
      (hχrad_cd.contDiffOn.mul (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))).contDiffOn)
  have hrrad_cd : ContDiffOn ℝ ∞ r_rad (Set.Ioi (0 : ℝ)) :=
    Real.contDiff_exp.comp_contDiffOn hhlog_cd
  have hrrad_pos (ρ : ℝ) : 0 < r_rad ρ := Real.exp_pos _
  have hrrad_le_half {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) : r_rad ρ = 1 / (4 * ρ) := by
    have hχ0 : χ_rad ρ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp only [r_rad, h_log]; rw [hχ0]; simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
  have hrrad_ge_58 {ρ : ℝ} (hρ : 5 / 8 ≤ ρ) : r_rad ρ = r_tiny * Real.exp (K * (1 - ρ)) := by
    have hχ1 : χ_rad ρ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    dsimp only [r_rad, h_log]; rw [hχ1]; simp only [sub_self, zero_mul, one_mul, zero_add]
    rw [Real.exp_add, Real.exp_log hrtiny_pos]
  have hrrad_1 : r_rad 1 = r_tiny := by rw [hrrad_ge_58 (by norm_num)]; simp
  -- Prove `deriv h_log ρ < 0` for all `ρ > 0` (hence `deriv r_rad ρ < 0` and `StrictAntiOn r_rad (Ioi 0)`!)
  have hhlog_deriv_neg {ρ : ℝ} (hρ : 0 < ρ) : deriv h_log ρ < 0 := by
    have hf1_hd : HasDerivAt (fun x : ℝ => -Real.log (4 * x)) (-(1 / ρ)) ρ := by
      have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 ρ := by simpa using (hasDerivAt_id ρ).const_mul 4
      have h2 := h1.log (by linarith)
      have h3 : 4 / (4 * ρ) = 1 / ρ := by field_simp [hρ.ne']
      rw [h3] at h2; exact h2.neg
    have hf2_hd : HasDerivAt (fun x : ℝ => Real.log r_tiny + K * (1 - x)) (-K) ρ := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) ρ :=
        ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).congr_deriv (by ring)
      exact ((hasDerivAt_const ρ (Real.log r_tiny)).add (h1.const_mul K)).congr_deriv (by ring)
    have hχ_hd : HasDerivAt χ_rad (deriv Real.smoothTransition (8 * (ρ - 1 / 2)) * 8) ρ := by
      have h1 : HasDerivAt (fun x : ℝ => 8 * (x - 1 / 2)) 8 ρ := by
        simpa using ((hasDerivAt_id ρ).sub_const (1 / 2 : ℝ)).const_mul 8
      exact (hst_cd.differentiable (by simp) _).hasDerivAt.comp ρ h1
    have hhd : HasDerivAt h_log
        ((- (deriv Real.smoothTransition (8 * (ρ - 1 / 2)) * 8)) * (-Real.log (4 * ρ)) +
          (1 - χ_rad ρ) * (-(1 / ρ)) +
          ((deriv Real.smoothTransition (8 * (ρ - 1 / 2)) * 8) * (Real.log r_tiny + K * (1 - ρ)) +
            χ_rad ρ * (-K))) ρ :=
      ((hasDerivAt_const ρ (1 : ℝ)).sub hχ_hd |>.congr_deriv (by ring) |>.mul hf1_hd).add
        (hχ_hd.mul hf2_hd)
    rw [hhd.deriv]
    have hχ0 : 0 ≤ χ_rad ρ := Real.smoothTransition.nonneg _
    have hχ1 : χ_rad ρ ≤ 1 := Real.smoothTransition.le_one _
    have hχd_nn : 0 ≤ deriv Real.smoothTransition (8 * (ρ - 1 / 2)) * 8 :=
      mul_nonneg (deriv_smoothTransition_nonneg _) (by norm_num)
    have hmain_neg : (1 - χ_rad ρ) * (-(1 / ρ)) + χ_rad ρ * (-K) < 0 := by
      have hinv : 0 < 1 / ρ := div_pos zero_lt_one hρ
      by_cases hc0 : χ_rad ρ = 0
      · rw [hc0]; linarith
      · have hcpos : 0 < χ_rad ρ := lt_of_le_of_ne hχ0 (Ne.symm hc0)
        nlinarith
    have hcross_le : (deriv Real.smoothTransition (8 * (ρ - 1 / 2)) * 8) *
        ((Real.log r_tiny + K * (1 - ρ)) - (-Real.log (4 * ρ))) ≤ 0 := by
      by_cases hmid : 1 / 2 < ρ ∧ ρ < 5 / 8
      · have hlog4 : Real.log (4 * ρ) < 2 := by
          have h4ρ : 4 * ρ < Real.exp 2 := by
            have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
            have he2 : (4 : ℝ) < Real.exp 2 := by
              have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              nlinarith
            linarith [hmid.2]
          calc Real.log (4 * ρ) < Real.log (Real.exp 2) := Real.log_lt_log (by linarith) h4ρ
            _ = 2 := Real.log_exp 2
        have hdiff_neg : Real.log r_tiny + K * (1 - ρ) - (-Real.log (4 * ρ)) < 0 := by
          nlinarith [hrtiny_log, hmid.1, hK_pos, hlog4]
        nlinarith
      · have hzero : deriv Real.smoothTransition (8 * (ρ - 1 / 2)) = 0 := by
          by_cases hle : ρ ≤ 1 / 2
          · by_cases hlt : ρ < 1 / 2
            · have hev : Real.smoothTransition =ᶠ[𝓝 (8 * (ρ - 1 / 2))] fun _ => (0 : ℝ) := by
                filter_upwards [isOpen_Iio.mem_nhds (by linarith : 8 * (ρ - 1 / 2) < 0)] with x hx
                exact Real.smoothTransition.zero_of_nonpos hx.le
              rw [hev.deriv_eq, deriv_const]
            · have heq : ρ = 1 / 2 := le_antisymm hle (not_lt.mp hlt)
              rw [heq]; norm_num
              -- `Real.smoothTransition` has `deriv = 0` at `0` since it's `0` on `Iic 0`!
              have hd0 := (hst_cd.differentiable (by simp) (0 : ℝ)).hasDerivAt
              have hleft : HasDerivWithinAt Real.smoothTransition 0 (Set.Iic 0) 0 :=
                (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
                  (fun x hx => Real.smoothTransition.zero_of_nonpos hx) (Real.smoothTransition.zero_of_nonpos le_rfl)
              have hu : UniqueDiffWithinAt ℝ (Set.Iic (0 : ℝ)) 0 := uniqueDiffWithinAt_Iic 0
              exact (hd0.hasDerivWithinAt.derivWithin hu).symm.trans (hleft.derivWithin hu)
          · have hge : 5 / 8 ≤ ρ := by push Not at hle; by_contra hlt; push Not at hlt; exact hmid ⟨hle, hlt⟩
            by_cases hgt : 5 / 8 < ρ
            · have hev : Real.smoothTransition =ᶠ[𝓝 (8 * (ρ - 1 / 2))] fun _ => (1 : ℝ) := by
                filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (1 : ℝ) < 8 * (ρ - 1 / 2))] with x hx
                exact Real.smoothTransition.one_of_one_le hx.le
              rw [hev.deriv_eq, deriv_const]
            · have heq : ρ = 5 / 8 := le_antisymm (not_lt.mp hgt) hge
              rw [heq]; norm_num
              have hd1 := (hst_cd.differentiable (by simp) (1 : ℝ)).hasDerivAt
              have hright : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1) 1 :=
                (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (1 : ℝ)).congr
                  (fun x hx => Real.smoothTransition.one_of_one_le hx) (Real.smoothTransition.one_of_one_le le_rfl)
              have hu : UniqueDiffWithinAt ℝ (Set.Ici (1 : ℝ)) 1 := uniqueDiffWithinAt_Ici 1
              exact (hd1.hasDerivWithinAt.derivWithin hu).symm.trans (hright.derivWithin hu)
        rw [hzero]; simp
    linarith
  have hrrad_deriv_neg {ρ : ℝ} (hρ : 0 < ρ) : deriv r_rad ρ < 0 := by
    have hhd : HasDerivAt r_rad (Real.exp (h_log ρ) * deriv h_log ρ) ρ :=
      ((hhlog_cd.contDiffAt (isOpen_Ioi.mem_nhds hρ)).differentiableAt (by simp)).hasDerivAt.exp
    rw [hhd.deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hhlog_deriv_neg hρ)
  have hrrad_strictAnti : StrictAntiOn r_rad (Set.Ioi (0 : ℝ)) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hrrad_cd.continuousOn fun x hx => by
      rw [interior_Ioi] at hx; exact hrrad_deriv_neg hx
  -- Step 5: Linear-to-`g` blend `H(v)` on `closedBall 0 R_hi` (`R_hi = r_rad (23/32)`)
  let R_mid : ℝ := r_rad (7 / 8)
  let R_34 : ℝ := r_rad (3 / 4)
  let R_hi : ℝ := r_rad (23 / 32)
  have hRmid_eq : R_mid = r_tiny * Real.exp (K / 8) := by
    dsimp only [R_mid]; rw [hrrad_ge_58 (by norm_num)]; congr 2; ring
  have hR34_eq : R_34 = r_tiny * Real.exp (K / 4) := by
    dsimp only [R_34]; rw [hrrad_ge_58 (by norm_num)]; congr 2; ring
  have hRhi_eq : R_hi = r_tiny * Real.exp (9 * K / 32) := by
    dsimp only [R_hi]; rw [hrrad_ge_58 (by norm_num)]; congr 2; ring
  have hR_ord : r_tiny < R_mid ∧ R_mid < R_34 ∧ R_34 < R_hi := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hrrad_1]; exact hrrad_strictAnti (by norm_num) (by norm_num) (by norm_num)
    · exact hrrad_strictAnti (by norm_num) (by norm_num) (by norm_num)
    · exact hrrad_strictAnti (by norm_num) (by norm_num) (by norm_num)
  have hRhi_lt_rg : R_hi < r_good := by
    have h1 : Real.exp (9 * K / 32) < Real.exp (K / 2) := Real.exp_strictMono (by linarith)
    nlinarith [hRhi_eq, hrtiny_exp_rg, hrg_pos]
  let χ_H (v : Euc 2) : ℝ := Real.smoothTransition ((R_34 ^ 2 - ‖v‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2))
  have hdenH_pos : 0 < R_34 ^ 2 - R_mid ^ 2 := by nlinarith [hR_ord.2.1, hrrad_pos (7 / 8)]
  have hχH_cd : ContDiff ℝ ∞ χ_H :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub childBWire_contDiff_norm_sq_euc2).div_const _)
  let H (v : Euc 2) : Euc 2 := J_g v + χ_H v • (g v - J_g v)
  have hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc 2) r_good) := by
    have hg_sub : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_good) :=
      hg_cd.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)))
    exact J_g.contDiff.contDiffOn.add (hχH_cd.contDiffOn.smul (hg_sub.sub J_g.contDiff.contDiffOn))
  have hH_eq_g {v : Euc 2} (hv : ‖v‖ ≤ R_mid) : H v = g v := by
    have h1 : 1 ≤ (R_34 ^ 2 - ‖v‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2) := by
      rw [one_le_div hdenH_pos]; nlinarith [norm_nonneg v, hrrad_pos (7 / 8)]
    dsimp only [H, χ_H]; rw [Real.smoothTransition.one_of_one_le h1, one_smul]; abel
  have hH_eq_Jg {v : Euc 2} (hv : R_34 ≤ ‖v‖) : H v = J_g v := by
    have h0 : (R_34 ^ 2 - ‖v‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [hrrad_pos (3 / 4)]) hdenH_pos.le
    dsimp only [H, χ_H]; rw [Real.smoothTransition.zero_of_nonpos h0, zero_smul, add_zero]
  -- `‖fderiv H v - J_g‖ ≤ (C_H + 1) * ε_L` on `closedBall 0 R_hi`!
  have hg_fderiv_bd {v : Euc 2} (hv : ‖v‖ ≤ R_hi) : ‖fderiv ℝ g v - J_g‖ ≤ ε_L := by
    have hmem : v ∈ Metric.ball (0 : Euc 2) r_good0 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hv (lt_of_lt_of_le hRhi_lt_rg (min_le_right _ _))
    have h := hrg0_sub (by simpa [Metric.mem_ball, dist_zero_right] using hmem)
    rw [dist_eq_norm] at h; exact h.le
  have hg_val_bd {v : Euc 2} (hv : ‖v‖ ≤ R_hi) : ‖g v - J_g v‖ ≤ ε_L * ‖v‖ := by
    let err (x : Euc 2) : Euc 2 := g x - J_g x
    have herr0 : err 0 = 0 := by simp [err, hg_0]
    have hsub_ball : Metric.closedBall (0 : Euc 2) R_hi ⊆ Metric.ball (0 : Euc 2) r_dom :=
      (Metric.closedBall_subset_ball hRhi_lt_rg).trans (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)))
    have hbd := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := err)
      (f' := fun x => fderiv ℝ g x - J_g) (s := Metric.closedBall 0 R_hi) (C := ε_L)
      (fun x hx => by
        have hg_at := (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_ball hx))).differentiableAt (by simp)
        exact (hg_at.hasFDerivAt.sub J_g.hasFDerivAt).hasFDerivWithinAt)
      (fun x hx => hg_fderiv_bd (mem_closedBall_zero_iff.mp hx))
      (convex_closedBall _ _) (mem_closedBall_self (hrrad_pos _).le) (mem_closedBall_zero_iff.mpr hv)
    simpa [err, herr0] using hbd
  have hH_fderiv_bd {v : Euc 2} (hv : ‖v‖ ≤ R_hi) :
      ‖fderiv ℝ H v - J_g‖ ≤ (C_H + 1) * ε_L := by
    have hv_ball : v ∈ Metric.ball (0 : Euc 2) r_dom := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt hv (lt_of_lt_of_le hRhi_lt_rg ((min_le_left _ _).trans (by linarith)))
    have hg_fd : HasFDerivAt g (fderiv ℝ g v) v :=
      ((hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_ball)).differentiableAt (by simp)).hasFDerivAt
    have herr_fd : HasFDerivAt (fun x => g x - J_g x) (fderiv ℝ g v - J_g) v :=
      hg_fd.sub J_g.hasFDerivAt
    have hsq_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
      simpa only [two_nsmul, two_smul] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    let sc : ℝ := -(deriv Real.smoothTransition ((R_34 ^ 2 - ‖v‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2)) / (R_34 ^ 2 - R_mid ^ 2))
    have hχ_fd : HasFDerivAt χ_H (sc • ((2 : ℝ) • innerSL ℝ v)) v := by
      have hlin : HasFDerivAt (fun x : Euc 2 => (R_34 ^ 2 - ‖x‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2))
          ((-(1 / (R_34 ^ 2 - R_mid ^ 2))) • ((2 : ℝ) • innerSL ℝ v)) v := by
        have h1 := ((hasFDerivAt_const (R_34 ^ 2) v).sub hsq_fd).const_smul (R_34 ^ 2 - R_mid ^ 2)⁻¹
        have hEq : (fun x : Euc 2 => (R_34 ^ 2 - ‖x‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2)) =
            fun x => (R_34 ^ 2 - R_mid ^ 2)⁻¹ • (R_34 ^ 2 - ‖x‖ ^ 2) := by
          funext x; simp [div_eq_inv_mul]
        rw [hEq]
        refine h1.congr_fderiv ?_; ext w; simp [div_eq_mul_inv]
      have hst := (hst_cd.differentiable (by simp) ((R_34 ^ 2 - ‖v‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2))).hasDerivAt.hasFDerivAt
      have hc := hst.comp v hlin
      refine hc.congr_fderiv ?_; ext w
      simp [sc, ContinuousLinearMap.comp_apply, div_eq_mul_inv]; ring
    have hH_fd : HasFDerivAt H
        (J_g + (sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v) + χ_H v • (fderiv ℝ g v - J_g)) v := by
      have h1 := J_g.hasFDerivAt.add (hχ_fd.smul herr_fd)
      refine h1.congr_fderiv ?_; ext w
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      abel
    rw [hH_fd.fderiv]
    have hsub : J_g + (sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v) + χ_H v • (fderiv ℝ g v - J_g) - J_g =
        (sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v) + χ_H v • (fderiv ℝ g v - J_g) := by abel
    rw [hsub]
    have hsc_bd : |sc| ≤ M_st / (R_34 ^ 2 - R_mid ^ 2) := by
      dsimp only [sc]; rw [abs_neg, abs_div, abs_of_pos hdenH_pos]
      exact div_le_div_of_nonneg_right (hst_der_bd _) hdenH_pos.le
    have hterm1 : ‖(sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v)‖ ≤ C_H * ε_L := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
        innerSL_apply_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hip : |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v w
      have hval := hg_val_bd hv
      have hrat : 2 * M_st * R_hi ^ 2 / (R_34 ^ 2 - R_mid ^ 2) = C_H := by
        dsimp only [C_H]
        rw [hRhi_eq, hR34_eq, hRmid_eq, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          ← Real.exp_nat_mul]
        have h1 : (2 : ℕ) * (9 * K / 32) = 9 * K / 16 := by norm_num; ring
        have h2 : (2 : ℕ) * (K / 4) = K / 2 := by norm_num; ring
        have h3 : (2 : ℕ) * (K / 8) = K / 4 := by norm_num; ring
        rw [h1, h2, h3]
        have hne : r_tiny ^ 2 ≠ 0 := pow_ne_zero 2 hrtiny_pos.ne'
        field_simp [hne, hden_CH.ne']
      have hv2 : ‖v‖ * ‖v‖ ≤ R_hi ^ 2 := by nlinarith [norm_nonneg v]
      calc |sc| * (2 * |⟪v, w⟫|) * ‖g v - J_g v‖
          ≤ (M_st / (R_34 ^ 2 - R_mid ^ 2)) * (2 * (‖v‖ * ‖w‖)) * (ε_L * ‖v‖) := by
            have h1 : |sc| * (2 * |⟪v, w⟫|) ≤ (M_st / (R_34 ^ 2 - R_mid ^ 2)) * (2 * (‖v‖ * ‖w‖)) :=
              mul_le_mul hsc_bd (by linarith) (by positivity) (by positivity)
            exact mul_le_mul h1 hval (norm_nonneg _) (by positivity)
        _ = (2 * M_st * (‖v‖ * ‖v‖) / (R_34 ^ 2 - R_mid ^ 2)) * ε_L * ‖w‖ := by ring
        _ ≤ (2 * M_st * R_hi ^ 2 / (R_34 ^ 2 - R_mid ^ 2)) * ε_L * ‖w‖ := by
            gcongr
        _ = C_H * ε_L * ‖w‖ := by rw [hrat]
    have hterm2 : ‖χ_H v • (fderiv ℝ g v - J_g)‖ ≤ ε_L := by
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      calc χ_H v * ‖fderiv ℝ g v - J_g‖ ≤ 1 * ε_L :=
            mul_le_mul (Real.smoothTransition.le_one _) (hg_fderiv_bd hv) (norm_nonneg _) zero_le_one
        _ = ε_L := one_mul _
    calc ‖(sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v) + χ_H v • (fderiv ℝ g v - J_g)‖
        ≤ ‖(sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v)‖ + ‖χ_H v • (fderiv ℝ g v - J_g)‖ :=
          norm_add_le _ _
      _ ≤ C_H * ε_L + ε_L := add_le_add hterm1 hterm2
      _ = (C_H + 1) * ε_L := by ring
  have hH_err_lt : (C_H + 1) * ε_L * ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ < 1 / 2 := by
    have h1 : ε_L ≤ 1 / (4 * (C_H + 1) * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) := min_le_left _ _
    have h2 : (C_H + 1) * ε_L ≤ 1 / (4 * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) := by
      calc (C_H + 1) * ε_L ≤ (C_H + 1) * (1 / (4 * (C_H + 1) * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / (4 * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) := by field_simp [(by positivity : (C_H + 1 : ℝ) ≠ 0)]
    have h3 : ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ / (4 * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [norm_nonneg (J_eq.symm : Euc 2 →L[ℝ] Euc 2)]
    calc (C_H + 1) * ε_L * ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖
        ≤ 1 / (4 * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) * ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ / (4 * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) := by ring
      _ < 1 / 2 := by linarith
  -- `H` is injective and has bijective `fderiv` on `closedBall 0 R_hi`!
  have hH_inj : Set.InjOn H (Metric.closedBall (0 : Euc 2) R_hi) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    by_contra hne
    have hpos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsub_ball : Metric.closedBall (0 : Euc 2) R_hi ⊆ Metric.ball (0 : Euc 2) r_good :=
      Metric.closedBall_subset_ball hRhi_lt_rg
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun x => H x - J_g x)
      (f' := fun x => fderiv ℝ H x - J_g) (s := Metric.closedBall 0 R_hi) (C := (C_H + 1) * ε_L)
      (fun x hx => ((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_ball hx))).differentiableAt (by simp)
        |>.hasFDerivAt.sub J_g.hasFDerivAt).hasFDerivWithinAt)
      (fun x hx => hH_fderiv_bd (mem_closedBall_zero_iff.mp hx))
      (convex_closedBall _ _) hv₂ hv₁
    have hdiff_eq : (H v₁ - J_g v₁) - (H v₂ - J_g v₂) = -J_g (v₁ - v₂) := by
      rw [hEq, map_sub]; abel
    rw [hdiff_eq, norm_neg] at hmv
    have hinv : ‖v₁ - v₂‖ ≤ ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖J_g (v₁ - v₂)‖ := by
      have h1 : v₁ - v₂ = (J_eq.symm : Euc 2 →L[ℝ] Euc 2) (J_g (v₁ - v₂)) := (J_eq.symm_apply_apply (v₁ - v₂)).symm
      conv_lhs => rw [h1]
      exact ContinuousLinearMap.le_opNorm (J_eq.symm : Euc 2 →L[ℝ] Euc 2) _
    nlinarith [norm_nonneg (J_eq.symm : Euc 2 →L[ℝ] Euc 2)]
  have hH_bij {v : Euc 2} (hv : ‖v‖ ≤ R_hi) : Function.Bijective (fderiv ℝ H v) := by
    have hinj : Function.Injective (fderiv ℝ H v) := by
      rw [injective_iff_map_eq_zero]; intro w hw; by_contra hw0
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have h1 : ‖w‖ = ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2) ((fderiv ℝ H v - J_g) w)‖ := by
        have : (fderiv ℝ H v - J_g) w = -J_g w := by simp [hw]
        rw [this, map_neg, norm_neg]; exact congrArg norm (J_eq.symm_apply_apply w).symm
      have h2 : ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2) ((fderiv ℝ H v - J_g) w)‖ ≤
          ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ * (‖fderiv ℝ H v - J_g‖ * ‖w‖) :=
        (ContinuousLinearMap.le_opNorm (J_eq.symm : Euc 2 →L[ℝ] Euc 2) _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      have h3 := hH_fderiv_bd hv
      have h4 := hH_err_lt
      have h23 : ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ * (‖fderiv ℝ H v - J_g‖ * ‖w‖) ≤
          ((C_H + 1) * ε_L * ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖) * ‖w‖ := by
        have hmul : ‖fderiv ℝ H v - J_g‖ * ‖w‖ ≤ ((C_H + 1) * ε_L) * ‖w‖ :=
          mul_le_mul_of_nonneg_right h3 hwpos.le
        calc ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ * (‖fderiv ℝ H v - J_g‖ * ‖w‖)
            ≤ ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ * (((C_H + 1) * ε_L) * ‖w‖) :=
              mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
          _ = ((C_H + 1) * ε_L * ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖) * ‖w‖ := by ring
      nlinarith only [h1, h2, h23, h4, hwpos]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Step 6: Assemble `σ_tiny : Euc 2 → Euc 3` on `ball 0 (1 + δ_σ)`!
  let δ_σ : ℝ := 1 / 16
  have hδσ_pos : 0 < δ_σ := by norm_num [δ_σ]
  let F_gl (u : Euc 2) : Euc 2 := r_rad ‖u‖ • P.A (s_gl ‖u‖) (R_sgn (‖u‖⁻¹ • u))
  let F_outer (u : Euc 2) : Euc 2 := H (r_rad ‖u‖ • (‖u‖⁻¹ • u))
  let σ_tiny (u : Euc 2) : Euc 3 :=
    if ‖u‖ ≤ 1 / 2 then childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn u))
    else if ‖u‖ ≤ 3 / 4 then childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_gl u))
    else childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_outer u))
  -- Exact agreement of the 3 formulas on the overlap strips!
  have hMatch_12 {u : Euc 2} (hu0 : 0 < ‖u‖) (hu : ‖u‖ ≤ 1 / 2) :
      childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn u)) =
        childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_gl u)) := by
    congr 1
    have h4ne : (4 : ℝ) • R_sgn u ≠ 0 := by
      intro h; have := congrArg norm h
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), childBWireReflY_norm, norm_zero] at this; linarith
    rw [childBWireInvStereoPlus_eq_invStereoMinus h4ne]
    congr 1
    have hs0 : s_gl ‖u‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp only [F_gl]
    rw [hrrad_le_half hu0 hu, hs0, P.hA_zero 0 le_rfl, ContinuousLinearMap.id_apply, map_smul, smul_smul,
      norm_smul, Real.norm_of_nonneg (by norm_num), childBWireReflY_norm, smul_smul]
    congr 1; field_simp [hu0.ne']
  have hMatch_23 {u : Euc 2} (hlo : 23 / 32 ≤ ‖u‖) (hhi : ‖u‖ ≤ 3 / 4) :
      F_gl u = F_outer u := by
    have hs1 : s_gl ‖u‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hr_ge : R_34 ≤ r_rad ‖u‖ := by
      rcases eq_or_lt_of_le hhi with heq | hlt
      · rw [heq]
      · exact (hrrad_strictAnti (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by norm_num)) hlt).le
    have hnorm_v : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ = r_rad ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith), mul_one]
    dsimp only [F_gl, F_outer]
    rw [hH_eq_Jg (by rw [hnorm_v]; exact hr_ge), hs1, P.hA_one 1 le_rfl]
    change r_rad ‖u‖ • J_g (R_sgn (R_sgn (‖u‖⁻¹ • u))) = J_g (r_rad ‖u‖ • (‖u‖⁻¹ • u))
    rw [childBWireReflY_invol]
    exact (map_smul J_g (r_rad ‖u‖) (‖u‖⁻¹ • u)).symm
  -- Smoothness & injective `fderiv` of `F_gl` on `0 < ‖u‖ < 1` and `F_outer` on `23/32 < ‖u‖ < 1 + δ_σ`!
  have hnorm_cdAt {u : Euc 2} (hu : 0 < ‖u‖) : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) u := by
    have h := (Real.contDiffAt_sqrt (by positivity : ‖u‖ ^ 2 ≠ 0)).comp u childBWire_contDiff_norm_sq_euc2.contDiffAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => (Real.sqrt_sq (norm_nonneg x)).symm)
  have hunit_cdAt {u : Euc 2} (hu : 0 < ‖u‖) : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖⁻¹ • x) u :=
    ((hnorm_cdAt hu).inv hu.ne').smul contDiffAt_id
  have hFgl_cdAt {u : Euc 2} (hu : 0 < ‖u‖) : ContDiffAt ℝ ∞ F_gl u := by
    have hr_at : ContDiffAt ℝ ∞ (fun x : Euc 2 => r_rad ‖x‖) u :=
      (hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).comp u (hnorm_cdAt hu)
    have hA_at : ContDiffAt ℝ ∞ (fun x : Euc 2 => P.A (s_gl ‖x‖)) u :=
      P.hA_cd.contDiffAt.comp u (hsgl_cd.contDiffAt.comp u (hnorm_cdAt hu))
    have harg_at : ContDiffAt ℝ ∞ (fun x : Euc 2 => R_sgn (‖x‖⁻¹ • x)) u :=
      R_sgn.contDiff.contDiffAt.comp u (hunit_cdAt hu)
    exact hr_at.smul (hA_at.clm_apply harg_at)
  have hFgl_bij {u : Euc 2} (hu0 : 0 < ‖u‖) (hu1 : ‖u‖ ≤ 3 / 4) :
      Function.Bijective (fderiv ℝ F_gl u) := by
    -- Compute directional derivatives along unit `θ := ‖u‖⁻¹ • u` and perpendicular unit `θ_⊥`!
    let ρ : ℝ := ‖u‖
    let θ : Euc 2 := ρ⁻¹ • u
    let θp : Euc 2 := WithLp.toLp 2 ![-θ 1, θ 0]
    have hθ_norm : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne']
    have hθp_norm : ‖θp‖ = 1 := by
      have hsq : ‖θp‖ ^ 2 = ‖θ‖ ^ 2 := by
        rw [childBWire_euc2_norm_sq, childBWire_euc2_norm_sq]; simp [θp]; ring
      nlinarith [norm_nonneg θp, hθ_norm]
    have hθ_orth : ⟪θ, θp⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [θp]; ring
    have hRsgn_orth : ⟪R_sgn θ, R_sgn θp⟫ = 0 := by
      dsimp only [R_sgn]; cases flipY
      · simpa [childBWireReflY] using hθ_orth
      · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [childBWireReflY, ↓reduceIte, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, θp, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, star_trivial]
        ring
    have hRsgn_θ : ‖R_sgn θ‖ = 1 := by rw [childBWireReflY_norm, hθ_norm]
    have hRsgn_θp : ‖R_sgn θp‖ = 1 := by rw [childBWireReflY_norm, hθp_norm]
    -- Radial curve `γ_r(t) := F_gl (u + t • θ)` = `r_rad (ρ + t) • P.A (s_gl (ρ + t)) (R_sgn θ)` near `t = 0`
    have hγr_eq : (fun t : ℝ => F_gl (u + t • θ)) =ᶠ[𝓝 0]
        fun t : ℝ => r_rad (ρ + t) • P.A (s_gl (ρ + t)) (R_sgn θ) := by
      filter_upwards [(continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (show (0 : ℝ) < ρ + 0 by linarith))] with t ht
      have ht' : 0 < ρ + t := ht
      have hpt : u + t • θ = (ρ + t) • θ := by
        have hu_eq : u = ρ • θ := by dsimp only [θ, ρ]; rw [smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
        conv_lhs => rw [hu_eq]
        rw [← add_smul]
      have hn : ‖u + t • θ‖ = ρ + t := by
        rw [hpt, norm_smul, Real.norm_of_nonneg ht'.le, hθ_norm, mul_one]
      have hdir : ‖u + t • θ‖⁻¹ • (u + t • θ) = θ := by
        rw [hn, hpt, smul_smul, inv_mul_cancel₀ ht'.ne', one_smul]
      dsimp only [F_gl]; rw [hdir, hn]
    have hγr_hd : HasDerivAt (fun t : ℝ => F_gl (u + t • θ))
        (deriv r_rad ρ • P.A (s_gl ρ) (R_sgn θ) +
          r_rad ρ • (deriv s_gl ρ • deriv P.A (s_gl ρ) (R_sgn θ))) 0 := by
      have hadd : HasDerivAt (fun t : ℝ => ρ + t) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add ρ
      have h1 : HasDerivAt (fun t : ℝ => r_rad (ρ + t)) (deriv r_rad ρ) (0 : ℝ) := by
        have hr : HasDerivAt r_rad (deriv r_rad ρ) (ρ + 0) := by
          rw [add_zero]; exact ((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu0)).differentiableAt (by simp)).hasDerivAt
        have hc := hr.comp (0 : ℝ) hadd
        rw [mul_one] at hc; exact hc
      have h2 : HasDerivAt (fun t : ℝ => P.A (s_gl (ρ + t)) (R_sgn θ))
          (deriv s_gl ρ • deriv P.A (s_gl ρ) (R_sgn θ)) (0 : ℝ) := by
        have hs_at : HasDerivAt s_gl (deriv s_gl ρ) (ρ + 0) := by
          rw [add_zero]; exact (hsgl_cd.differentiable (by simp) ρ).hasDerivAt
        have hs : HasDerivAt (fun t : ℝ => s_gl (ρ + t)) (deriv s_gl ρ) (0 : ℝ) := by
          have hc := hs_at.comp (0 : ℝ) hadd
          rw [mul_one] at hc; exact hc
        have hA : HasDerivAt (fun x : ℝ => P.A x (R_sgn θ)) (deriv P.A (s_gl ρ) (R_sgn θ)) (s_gl (ρ + 0)) := by
          rw [add_zero]
          have h := (P.hA_cd.differentiable (by simp) (s_gl ρ)).hasDerivAt.clm_apply (hasDerivAt_const (s_gl ρ) (R_sgn θ))
          simpa using h
        exact hA.scomp (0 : ℝ) hs
      have hprod := (h1.smul h2).congr_of_eventuallyEq hγr_eq
      rw [add_zero] at hprod; exact hprod.congr_deriv (add_comm _ _)
    have hfderiv_θ : fderiv ℝ F_gl u θ =
        deriv r_rad ρ • P.A (s_gl ρ) (R_sgn θ) +
          r_rad ρ • (deriv s_gl ρ • deriv P.A (s_gl ρ) (R_sgn θ)) := by
      have hcomp : HasDerivAt (fun t : ℝ => F_gl (u + t • θ)) (fderiv ℝ F_gl u θ) (0 : ℝ) := by
        have hlin : HasDerivAt (fun t : ℝ => u + t • θ) θ (0 : ℝ) := by
          have h := ((hasDerivAt_id (0 : ℝ)).smul_const θ).const_add u
          rw [one_smul] at h; exact h
        have hF : HasFDerivAt F_gl (fderiv ℝ F_gl u) (u + (0 : ℝ) • θ) := by
          simp only [zero_smul, add_zero]; exact ((hFgl_cdAt hu0).differentiableAt (by simp)).hasFDerivAt
        exact hF.comp_hasDerivAt (0 : ℝ) hlin
      exact hcomp.unique hγr_hd
    -- Tangential curve `γ_t(t) := F_gl (ρ • (cos t • θ + sin t • θp))` = `r_rad ρ • P.A (s_gl ρ) (R_sgn (cos t • θ + sin t • θp))`!
    have hγt_eq (t : ℝ) : F_gl (ρ • (Real.cos t • θ + Real.sin t • θp)) =
        r_rad ρ • P.A (s_gl ρ) (R_sgn (Real.cos t • θ + Real.sin t • θp)) := by
      have hcs := Real.cos_sq_add_sin_sq t
      have hunit : ‖Real.cos t • θ + Real.sin t • θp‖ = 1 := by
        have hnc : ‖Real.cos t • θ‖ = |Real.cos t| := by rw [norm_smul, Real.norm_eq_abs, hθ_norm, mul_one]
        have hns : ‖Real.sin t • θp‖ = |Real.sin t| := by rw [norm_smul, Real.norm_eq_abs, hθp_norm, mul_one]
        have hsq : ‖Real.cos t • θ + Real.sin t • θp‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, hnc, hns, inner_smul_left, inner_smul_right, hθ_orth]
          simp only [mul_zero, add_zero, sq_abs, hcs]
        nlinarith only [hsq, norm_nonneg (Real.cos t • θ + Real.sin t • θp)]
      have hn : ‖ρ • (Real.cos t • θ + Real.sin t • θp)‖ = ρ := by
        rw [norm_smul, Real.norm_of_nonneg hu0.le, hunit, mul_one]
      have hdir : ‖ρ • (Real.cos t • θ + Real.sin t • θp)‖⁻¹ • (ρ • (Real.cos t • θ + Real.sin t • θp)) =
          Real.cos t • θ + Real.sin t • θp := by
        rw [hn, smul_smul, inv_mul_cancel₀ hu0.ne', one_smul]
      dsimp only [F_gl]; rw [hdir, hn]
    have hγt_hd : HasDerivAt (fun t : ℝ => F_gl (ρ • (Real.cos t • θ + Real.sin t • θp)))
        (r_rad ρ • P.A (s_gl ρ) (R_sgn θp)) (0 : ℝ) := by
      simp_rw [hγt_eq]
      have hcur : HasDerivAt (fun t : ℝ => Real.cos t • θ + Real.sin t • θp) θp (0 : ℝ) := by
        have hc := (Real.hasDerivAt_cos 0).smul_const θ
        have hs := (Real.hasDerivAt_sin 0).smul_const θp
        have h := hc.add hs
        rw [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h; exact h
      let L : Euc 2 →L[ℝ] Euc 2 := (r_rad ρ • P.A (s_gl ρ)).comp R_sgn
      exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcur
    have hfderiv_θp : fderiv ℝ F_gl u θp = (r_rad ρ / ρ) • P.A (s_gl ρ) (R_sgn θp) := by
      have hcur_u : HasDerivAt (fun t : ℝ => ρ • (Real.cos t • θ + Real.sin t • θp)) (ρ • θp) (0 : ℝ) := by
        have hc := (Real.hasDerivAt_cos 0).smul_const θ
        have hs := (Real.hasDerivAt_sin 0).smul_const θp
        have h := (hc.add hs).const_smul ρ
        rw [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h; exact h
      have h0 : ρ • (Real.cos 0 • θ + Real.sin 0 • θp) = u := by
        simp [θ, ρ, smul_smul, mul_inv_cancel₀ hu0.ne']
      have hF : HasFDerivAt F_gl (fderiv ℝ F_gl u) (ρ • (Real.cos 0 • θ + Real.sin 0 • θp)) := by
        rw [h0]; exact ((hFgl_cdAt hu0).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hF.comp_hasDerivAt (0 : ℝ) hcur_u
      have heq := hcomp.unique hγt_hd
      rw [map_smul] at heq
      have hsc := congrArg (fun w : Euc 2 => ρ⁻¹ • w) heq
      rw [smul_smul, inv_mul_cancel₀ hu0.ne', one_smul, smul_smul] at hsc
      rw [hsc, div_eq_mul_inv, mul_comm]
    -- Prove `fderiv ℝ F_gl u` is injective using orthogonal decomposition `v = α • θ + β • θp`!
    have hinj : Function.Injective (fderiv ℝ F_gl u) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      let α : ℝ := ⟪v, θ⟫
      let β : ℝ := ⟪v, θp⟫
      have hv_dec : v = α • θ + β • θp := by
        ext i; fin_cases i
        · simp only [α, β, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, PiLp.add_apply,
            PiLp.smul_apply, θp, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_eq_mul, star_trivial]
          have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← childBWire_euc2_norm_sq, hθ_norm]; norm_num
          linear_combination -v 0 * hsq
        · simp only [α, β, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, PiLp.add_apply,
            PiLp.smul_apply, θp, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_eq_mul, star_trivial]
          have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← childBWire_euc2_norm_sq, hθ_norm]; norm_num
          linear_combination -v 1 * hsq
      have hv' : α • fderiv ℝ F_gl u θ + β • fderiv ℝ F_gl u θp = 0 := by
        rw [← map_smul, ← map_smul, ← map_add, ← hv_dec]; exact hv
      rw [hfderiv_θ, hfderiv_θp] at hv'
      have hinv0 : P.Ainv (s_gl ρ) (α • (deriv r_rad ρ • P.A (s_gl ρ) (R_sgn θ) +
          r_rad ρ • (deriv s_gl ρ • deriv P.A (s_gl ρ) (R_sgn θ))) +
          β • ((r_rad ρ / ρ) • P.A (s_gl ρ) (R_sgn θp))) = 0 := by rw [hv', map_zero]
      simp only [map_add, map_smul, P.hInv_left] at hinv0
      -- Take inner product with `R_sgn θ`!
      have hip := congrArg (fun w : Euc 2 => ⟪R_sgn θ, w⟫) hinv0
      simp only [inner_zero_right, inner_add_right, inner_smul_right, hRsgn_orth, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, hRsgn_θ, one_pow, mul_one] at hip
      have hcoeff_neg : deriv r_rad ρ + r_rad ρ * (deriv s_gl ρ * ⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫) < 0 := by
        by_cases hflat : ρ < 21 / 32
        · have hs0 : deriv s_gl ρ = 0 := by
            have hev : s_gl =ᶠ[𝓝 ρ] fun _ => (0 : ℝ) := by
              filter_upwards [isOpen_Iio.mem_nhds hflat] with x hx
              have hx' : x < 21 / 32 := hx
              exact Real.smoothTransition.zero_of_nonpos (by linarith only [hx'])
            rw [hev.deriv_eq, deriv_const]
          rw [hs0]; simp only [zero_mul, mul_zero, add_zero]; exact hrrad_deriv_neg hu0
        · push Not at hflat
          have hdr : deriv r_rad ρ = -K * r_rad ρ := by
            have hgt : 5 / 8 < ρ := by linarith
            have hev : r_rad =ᶠ[𝓝 ρ] fun x => r_tiny * Real.exp (K * (1 - x)) := by
              filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx using hrrad_ge_58 hx.le
            have hhd : HasDerivAt (fun x : ℝ => r_tiny * Real.exp (K * (1 - x))) (-K * (r_tiny * Real.exp (K * (1 - ρ)))) ρ := by
              have h1 : HasDerivAt (fun x : ℝ => K * (1 - x)) (-K) ρ := by
                simpa using ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul K
              have h2 := h1.exp.const_mul r_tiny
              refine h2.congr_deriv ?_; ring
            rw [hev.deriv_eq, hhd.deriv, hrrad_ge_58 hgt.le]
          have habs : |deriv s_gl ρ * ⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫| ≤ P.M_1 * L_s := by
            rw [abs_mul]
            have hip2 : |⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫| ≤ P.M_1 := by
              calc |⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫|
                  ≤ ‖R_sgn θ‖ * ‖P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))‖ := by
                    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _
                _ ≤ 1 * (P.M_1 * ‖R_sgn θ‖) := mul_le_mul hRsgn_θ.le (P.hDeriv_bd _ _) (norm_nonneg _) zero_le_one
                _ = P.M_1 := by rw [hRsgn_θ]; ring
            calc |deriv s_gl ρ| * |⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫|
                ≤ L_s * P.M_1 := mul_le_mul (hsgl_der_bd ρ) hip2 (abs_nonneg _) hLs_pos.le
              _ = P.M_1 * L_s := mul_comm _ _
          have hle := (abs_le.mp habs).2
          rw [hdr]; dsimp only [K]; nlinarith [hrrad_pos ρ]
      have hα0 : α = 0 := by
        have hprod : α * (deriv r_rad ρ + r_rad ρ * (deriv s_gl ρ * ⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫)) = 0 := by
          linarith
        exact (mul_eq_zero.mp hprod).resolve_right hcoeff_neg.ne
      rw [hα0, zero_smul, zero_add] at hinv0
      have hβ0 : β = 0 := by
        have hpos : 0 < r_rad ρ / ρ := div_pos (hrrad_pos ρ) hu0
        have hn0 := congrArg norm hinv0
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hRsgn_θp, mul_one, norm_zero] at hn0
        exact abs_eq_zero.mp ((mul_eq_zero.mp hn0).resolve_right hpos.ne')
      rw [hv_dec, hα0, hβ0]; simp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Note: fix the `ρ = 5/8` branch cleanly in `hFgl_bij`? We will split at `ρ < 21/32`!
  -- Now `F_outer` smoothness & bijective `fderiv` on `23/32 < ‖u‖ < 1 + δ_σ`:
  have hrad_map_bij {u : Euc 2} (hu : 0 < ‖u‖) :
      Function.Bijective (fderiv ℝ (fun x : Euc 2 => r_rad ‖x‖ • (‖x‖⁻¹ • x)) u) := by
    let ρ : ℝ := ‖u‖
    let θ : Euc 2 := ρ⁻¹ • u
    let θp : Euc 2 := WithLp.toLp 2 ![-θ 1, θ 0]
    have hθ_norm : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), inv_mul_cancel₀ hu.ne']
    have hθp_norm : ‖θp‖ = 1 := by
      have hsq : ‖θp‖ ^ 2 = ‖θ‖ ^ 2 := by rw [childBWire_euc2_norm_sq, childBWire_euc2_norm_sq]; simp [θp]; ring
      nlinarith [norm_nonneg θp, hθ_norm]
    have hθ_orth : ⟪θ, θp⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [θp]; ring
    let G (x : Euc 2) : Euc 2 := r_rad ‖x‖ • (‖x‖⁻¹ • x)
    have hG_cd : ContDiffAt ℝ ∞ G u :=
      ((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).comp u (hnorm_cdAt hu)).smul (hunit_cdAt hu)
    have hfd_θ : fderiv ℝ G u θ = deriv r_rad ρ • θ := by
      have hγ : (fun t : ℝ => G (u + t • θ)) =ᶠ[𝓝 0] fun t : ℝ => r_rad (ρ + t) • θ := by
        filter_upwards [(continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (isOpen_Ioi.mem_nhds (show (0 : ℝ) < ρ + 0 by linarith))] with t ht
        have ht' : 0 < ρ + t := ht
        have hpt : u + t • θ = (ρ + t) • θ := by
          have hu_eq : u = ρ • θ := by dsimp only [θ, ρ]; rw [smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
          conv_lhs => rw [hu_eq]
          rw [← add_smul]
        have hn : ‖u + t • θ‖ = ρ + t := by
          rw [hpt, norm_smul, Real.norm_of_nonneg ht'.le, hθ_norm, mul_one]
        have hdir : ‖u + t • θ‖⁻¹ • (u + t • θ) = θ := by
          rw [hn, hpt, smul_smul, inv_mul_cancel₀ ht'.ne', one_smul]
        dsimp only [G]; rw [hdir, hn]
      have h1 : HasDerivAt (fun t : ℝ => G (u + t • θ)) (deriv r_rad ρ • θ) (0 : ℝ) := by
        have hadd : HasDerivAt (fun t : ℝ => ρ + t) 1 (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add ρ
        have hr : HasDerivAt r_rad (deriv r_rad ρ) (ρ + 0) := by
          rw [add_zero]; exact ((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
        have hd : HasDerivAt (fun t : ℝ => r_rad (ρ + t)) (deriv r_rad ρ) (0 : ℝ) := by
          have hc := hr.comp (0 : ℝ) hadd
          rw [mul_one] at hc; exact hc
        exact (hd.smul_const θ).congr_of_eventuallyEq hγ
      have h2 : HasDerivAt (fun t : ℝ => G (u + t • θ)) (fderiv ℝ G u θ) (0 : ℝ) := by
        have hlin : HasDerivAt (fun t : ℝ => u + t • θ) θ (0 : ℝ) := by
          have h := ((hasDerivAt_id (0 : ℝ)).smul_const θ).const_add u
          rw [one_smul] at h; exact h
        have hG : HasFDerivAt G (fderiv ℝ G u) (u + (0 : ℝ) • θ) := by
          simp only [zero_smul, add_zero]; exact (hG_cd.differentiableAt (by simp)).hasFDerivAt
        exact hG.comp_hasDerivAt (0 : ℝ) hlin
      exact h2.unique h1
    have hfd_θp : fderiv ℝ G u θp = (r_rad ρ / ρ) • θp := by
      have hγ (t : ℝ) : G (ρ • (Real.cos t • θ + Real.sin t • θp)) =
          r_rad ρ • (Real.cos t • θ + Real.sin t • θp) := by
        have hcs := Real.cos_sq_add_sin_sq t
        have hunit : ‖Real.cos t • θ + Real.sin t • θp‖ = 1 := by
          have hnc : ‖Real.cos t • θ‖ = |Real.cos t| := by rw [norm_smul, Real.norm_eq_abs, hθ_norm, mul_one]
          have hns : ‖Real.sin t • θp‖ = |Real.sin t| := by rw [norm_smul, Real.norm_eq_abs, hθp_norm, mul_one]
          have hsq : ‖Real.cos t • θ + Real.sin t • θp‖ ^ 2 = 1 := by
            rw [norm_add_sq_real, hnc, hns, inner_smul_left, inner_smul_right, hθ_orth]
            simp only [mul_zero, add_zero, sq_abs, hcs]
          nlinarith only [hsq, norm_nonneg (Real.cos t • θ + Real.sin t • θp)]
        have hn : ‖ρ • (Real.cos t • θ + Real.sin t • θp)‖ = ρ := by
          rw [norm_smul, Real.norm_of_nonneg hu.le, hunit, mul_one]
        have hdir : ‖ρ • (Real.cos t • θ + Real.sin t • θp)‖⁻¹ • (ρ • (Real.cos t • θ + Real.sin t • θp)) =
            Real.cos t • θ + Real.sin t • θp := by
          rw [hn, smul_smul, inv_mul_cancel₀ hu.ne', one_smul]
        dsimp only [G]; rw [hdir, hn]
      have hcur : HasDerivAt (fun t : ℝ => Real.cos t • θ + Real.sin t • θp) θp (0 : ℝ) := by
        have h := ((Real.hasDerivAt_cos 0).smul_const θ).add ((Real.hasDerivAt_sin 0).smul_const θp)
        rw [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h; exact h
      have h1 : HasDerivAt (fun t : ℝ => G (ρ • (Real.cos t • θ + Real.sin t • θp))) (r_rad ρ • θp) (0 : ℝ) := by
        simp_rw [hγ]; exact hcur.const_smul (r_rad ρ)
      have h0 : ρ • (Real.cos 0 • θ + Real.sin 0 • θp) = u := by
        simp [θ, ρ, smul_smul, mul_inv_cancel₀ hu.ne']
      have h2 : HasDerivAt (fun t : ℝ => G (ρ • (Real.cos t • θ + Real.sin t • θp))) (fderiv ℝ G u (ρ • θp)) (0 : ℝ) := by
        have hF : HasFDerivAt G (fderiv ℝ G u) (ρ • (Real.cos 0 • θ + Real.sin 0 • θp)) := by
          rw [h0]; exact (hG_cd.differentiableAt (by simp)).hasFDerivAt
        exact hF.comp_hasDerivAt (0 : ℝ) (hcur.const_smul ρ)
      have heq := h2.unique h1; rw [map_smul] at heq
      have hsc := congrArg (fun w : Euc 2 => ρ⁻¹ • w) heq
      rw [smul_smul, inv_mul_cancel₀ hu.ne', one_smul, smul_smul] at hsc
      rw [hsc, div_eq_mul_inv, mul_comm]
    have hinj : Function.Injective (fderiv ℝ G u) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      let α : ℝ := ⟪v, θ⟫; let β : ℝ := ⟪v, θp⟫
      have hv_dec : v = α • θ + β • θp := by
        ext i; fin_cases i
        · simp only [α, β, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, PiLp.add_apply,
            PiLp.smul_apply, θp, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_eq_mul, star_trivial]
          have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← childBWire_euc2_norm_sq, hθ_norm]; norm_num
          linear_combination -v 0 * hsq
        · simp only [α, β, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, PiLp.add_apply,
            PiLp.smul_apply, θp, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_eq_mul, star_trivial]
          have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← childBWire_euc2_norm_sq, hθ_norm]; norm_num
          linear_combination -v 1 * hsq
      have hv' : α • fderiv ℝ G u θ + β • fderiv ℝ G u θp = 0 := by
        rw [← map_smul, ← map_smul, ← map_add, ← hv_dec]; exact hv
      rw [hfd_θ, hfd_θp] at hv'
      have hθ_orth' : ⟪θp, θ⟫ = 0 := by rw [real_inner_comm]; exact hθ_orth
      have hip1 := congrArg (fun w : Euc 2 => ⟪θ, w⟫) hv'
      have hip2 := congrArg (fun w : Euc 2 => ⟪θp, w⟫) hv'
      simp only [inner_zero_right, inner_add_right, inner_smul_right, hθ_orth, hθ_orth',
        mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq, hθ_norm, hθp_norm, one_pow, mul_one] at hip1 hip2
      have hα0 : α = 0 := (mul_eq_zero.mp hip1).resolve_right (hrrad_deriv_neg hu).ne
      have hβ0 : β = 0 := (mul_eq_zero.mp hip2).resolve_right (div_pos (hrrad_pos ρ) hu).ne'
      rw [hv_dec, hα0, hβ0]; simp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Global injectivity of `F_gl` on `0 < ‖u‖ ≤ 3/4`!
  have hFgl_inj : Set.InjOn F_gl {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ ≤ 3 / 4} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    wlog hle : ‖u₁‖ ≤ ‖u₂‖ generalizing u₁ u₂
    · exact (this hu₂ hu₁ hEq.symm (not_le.mp hle).le).symm
    have hnorm_eq : ‖u₁‖ = ‖u₂‖ := by
      by_contra hne
      have hlt : ‖u₁‖ < ‖u₂‖ := lt_of_le_of_ne hle hne
      have hinv := congrArg (P.Ainv (s_gl ‖u₁‖)) hEq
      have hLHS : P.Ainv (s_gl ‖u₁‖) (F_gl u₁) = r_rad ‖u₁‖ • R_sgn (‖u₁‖⁻¹ • u₁) := by
        dsimp only [F_gl]; rw [ContinuousLinearMap.map_smul, P.hInv_left]
      have hRHS : P.Ainv (s_gl ‖u₁‖) (F_gl u₂) =
          r_rad ‖u₂‖ • P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂))) := by
        dsimp only [F_gl]; rw [ContinuousLinearMap.map_smul]
      rw [hLHS, hRHS] at hinv
      have hnorm := congrArg norm hinv
      have hu1n : ‖R_sgn (‖u₁‖⁻¹ • u₁)‖ = 1 := by
        rw [childBWireReflY_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₁.1.le), inv_mul_cancel₀ hu₁.1.ne']
      have hu2n : ‖R_sgn (‖u₂‖⁻¹ • u₂)‖ = 1 := by
        rw [childBWireReflY_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₂.1.le), inv_mul_cancel₀ hu₂.1.ne']
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (hrrad_pos _).le,
        hu1n, mul_one] at hnorm
      -- Split on whether `‖u₂‖ ≤ 21/32`!
      by_cases h21 : ‖u₂‖ ≤ 21 / 32
      · have hs1 : s_gl ‖u₁‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        have hs2 : s_gl ‖u₂‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [hs1, hs2, P.hInv_left, hu2n, mul_one] at hnorm
        exact (hrrad_strictAnti (Set.mem_Ioi.mpr hu₁.1) (Set.mem_Ioi.mpr hu₂.1) hlt).ne' hnorm
      · push Not at h21
        let ρ_m : ℝ := max ‖u₁‖ (21 / 32)
        have hρm_le : ρ_m ≤ ‖u₂‖ := max_le hlt.le h21.le
        have hs_eq : s_gl ‖u₁‖ = s_gl ρ_m := by
          by_cases h1 : ‖u₁‖ ≤ 21 / 32
          · dsimp only [ρ_m, s_gl]; rw [max_eq_right h1,
              Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (‖u₁‖ - 21 / 32) ≤ 0),
              Real.smoothTransition.zero_of_nonpos (by norm_num : 16 * ((21 / 32 : ℝ) - 21 / 32) ≤ 0)]
          · dsimp only [ρ_m]; rw [max_eq_left (not_le.mp h1).le]
        have htri : ‖P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂)))‖ ≤
            1 + P.M_1 * L_s * (‖u₂‖ - ρ_m) := by
          have hdec : P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂))) =
              R_sgn (‖u₂‖⁻¹ • u₂) + P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂)) -
                P.A (s_gl ‖u₁‖) (R_sgn (‖u₂‖⁻¹ • u₂))) := by
            rw [map_sub, P.hInv_left]; abel
          rw [hdec]
          calc ‖R_sgn (‖u₂‖⁻¹ • u₂) + P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂)) -
                P.A (s_gl ‖u₁‖) (R_sgn (‖u₂‖⁻¹ • u₂)))‖
              ≤ ‖R_sgn (‖u₂‖⁻¹ • u₂)‖ + ‖P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂)) -
                P.A (s_gl ‖u₁‖) (R_sgn (‖u₂‖⁻¹ • u₂)))‖ := norm_add_le _ _
            _ ≤ 1 + P.M_1 * |s_gl ‖u₂‖ - s_gl ρ_m| * 1 := by
                rw [hu2n, hs_eq]
                have hlipA := P.hLip (s_gl ρ_m) (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂))
                rw [hu2n] at hlipA
                exact add_le_add le_rfl hlipA
            _ ≤ 1 + P.M_1 * (L_s * |‖u₂‖ - ρ_m|) * 1 := by
                have hlip := hsgl_lip ρ_m ‖u₂‖
                have hM1 := P.hM1_pos.le
                nlinarith only [hlip, hM1]
            _ = 1 + P.M_1 * L_s * (‖u₂‖ - ρ_m) := by rw [abs_of_nonneg (sub_nonneg.mpr hρm_le)]; ring
        have hexp_le : 1 + P.M_1 * L_s * (‖u₂‖ - ρ_m) ≤ Real.exp (P.M_1 * L_s * (‖u₂‖ - ρ_m)) := by
          linarith only [Real.add_one_le_exp (P.M_1 * L_s * (‖u₂‖ - ρ_m))]
        have hrr_ge : r_rad ρ_m ≤ r_rad ‖u₁‖ := by
          rcases eq_or_lt_of_le (le_max_left ‖u₁‖ (21 / 32 : ℝ)) with heq | hlt1
          · rw [heq]
          · exact (hrrad_strictAnti (Set.mem_Ioi.mpr hu₁.1) (Set.mem_Ioi.mpr (lt_of_lt_of_le hu₁.1 (le_max_left _ _))) hlt1).le
        have hrat : r_rad ρ_m = r_rad ‖u₂‖ * Real.exp (K * (‖u₂‖ - ρ_m)) := by
          rw [hrrad_ge_58 (le_trans (by norm_num) (le_max_right _ _)), hrrad_ge_58 (by linarith)]
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have hstrict : r_rad ‖u₂‖ * Real.exp (P.M_1 * L_s * (‖u₂‖ - ρ_m)) < r_rad ‖u₁‖ := by
          by_cases heq2 : ρ_m = ‖u₂‖
          · have hlt1 : ‖u₁‖ < ρ_m := by rw [heq2]; exact hlt
            have h1 := hrrad_strictAnti (Set.mem_Ioi.mpr hu₁.1) (Set.mem_Ioi.mpr (by rw [heq2]; exact hu₂.1)) hlt1
            rw [heq2, sub_self, mul_zero, Real.exp_zero, mul_one]; rw [heq2] at h1; exact h1
          · have hpos : 0 < ‖u₂‖ - ρ_m := sub_pos.mpr (lt_of_le_of_ne hρm_le heq2)
            have hexp_lt : Real.exp (P.M_1 * L_s * (‖u₂‖ - ρ_m)) < Real.exp (K * (‖u₂‖ - ρ_m)) :=
              Real.exp_strictMono (by dsimp only [K]; nlinarith only [hpos, P.hM1_pos, hLs_pos])
            calc r_rad ‖u₂‖ * Real.exp (P.M_1 * L_s * (‖u₂‖ - ρ_m))
                < r_rad ‖u₂‖ * Real.exp (K * (‖u₂‖ - ρ_m)) := mul_lt_mul_of_pos_left hexp_lt (hrrad_pos _)
              _ = r_rad ρ_m := hrat.symm
              _ ≤ r_rad ‖u₁‖ := hrr_ge
        nlinarith only [hnorm, htri, hexp_le, hstrict, hrrad_pos ‖u₂‖]
    have hinv := congrArg (P.Ainv (s_gl ‖u₁‖)) hEq
    dsimp only [F_gl] at hinv
    rw [hnorm_eq] at hinv
    simp only [map_smul, P.hInv_left] at hinv
    have h1 := smul_right_injective (Euc 2) (inv_ne_zero hu₂.1.ne')
      (smul_right_injective (Euc 2) (hrrad_pos ‖u₂‖).ne' hinv)
    exact childBWireReflY_injective flipY h1
  -- Disjointness between `F_gl` (`0 < ‖u₁‖ < 23/32`) and `F_outer` (`3/4 ≤ ‖u₂‖ ≤ 1 + δ_σ/2`)!
  have hGl_disj_Outer {u₁ u₂ : Euc 2} (hu10 : 0 < ‖u₁‖) (hu1 : ‖u₁‖ < 23 / 32)
      (hu2 : 3 / 4 ≤ ‖u₂‖) : F_gl u₁ ≠ F_outer u₂ := by
    intro hEq
    have hu20 : 0 < ‖u₂‖ := by linarith
    let v₂ : Euc 2 := r_rad ‖u₂‖ • (‖u₂‖⁻¹ • u₂)
    have hv2_norm : ‖v₂‖ = r_rad ‖u₂‖ := by
      dsimp only [v₂]; rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hu20.le), inv_mul_cancel₀ hu20.ne', mul_one]
    have hv2_le : ‖v₂‖ ≤ R_34 := by
      rw [hv2_norm]
      rcases eq_or_lt_of_le hu2 with heq | hlt
      · rw [← heq]
      · exact (hrrad_strictAnti (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr hu20) hlt).le
    have hinv := congrArg (fun w => ‖P.Ainv (s_gl ‖u₁‖) w‖) hEq
    have hLHS : P.Ainv (s_gl ‖u₁‖) (F_gl u₁) = r_rad ‖u₁‖ • R_sgn (‖u₁‖⁻¹ • u₁) := by
      dsimp only [F_gl]; rw [ContinuousLinearMap.map_smul, P.hInv_left]
    rw [hLHS, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, childBWireReflY_norm,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu10.le), inv_mul_cancel₀ hu10.ne', mul_one] at hinv
    dsimp only [F_outer] at hinv
    -- Bound RHS `‖P.Ainv (s_gl ‖u₁‖) (H v₂)‖`!
    have hH_split : H v₂ = P.A 1 (R_sgn v₂) + (H v₂ - J_g v₂) := by
      rw [P.hA_one 1 le_rfl]; change H v₂ = J_g (R_sgn (R_sgn v₂)) + (H v₂ - J_g v₂)
      rw [childBWireReflY_invol]; abel
    have hH_err : ‖H v₂ - J_g v₂‖ ≤ ε_L * ‖v₂‖ := by
      dsimp only [H]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      calc χ_H v₂ * ‖g v₂ - J_g v₂‖ ≤ 1 * (ε_L * ‖v₂‖) :=
            mul_le_mul (Real.smoothTransition.le_one _) (hg_val_bd (hv2_le.trans hR_ord.2.2.le)) (norm_nonneg _) zero_le_one
        _ = ε_L * ‖v₂‖ := one_mul _
    let ρ_m : ℝ := max ‖u₁‖ (21 / 32)
    have hρm_lt : ρ_m < 23 / 32 := max_lt hu1 (by norm_num)
    have hs_eq : s_gl ‖u₁‖ = s_gl ρ_m := by
      by_cases h1 : ‖u₁‖ ≤ 21 / 32
      · dsimp only [ρ_m, s_gl]; rw [max_eq_right h1,
          Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (‖u₁‖ - 21 / 32) ≤ 0),
          Real.smoothTransition.zero_of_nonpos (by norm_num : 16 * ((21 / 32 : ℝ) - 21 / 32) ≤ 0)]
      · dsimp only [ρ_m]; rw [max_eq_left (not_le.mp h1).le]
    have h1_eq : (1 : ℝ) = s_gl (23 / 32) := (Real.smoothTransition.one_of_one_le (by norm_num)).symm
    have htermA : ‖P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂))‖ ≤
        Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * R_34 := by
      have hdec : P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂)) =
          R_sgn v₂ + P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂) - P.A (s_gl ‖u₁‖) (R_sgn v₂)) := by
        rw [map_sub, P.hInv_left]; abel
      rw [hdec]
      calc ‖R_sgn v₂ + P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂) - P.A (s_gl ‖u₁‖) (R_sgn v₂))‖
          ≤ ‖R_sgn v₂‖ + ‖P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂) - P.A (s_gl ‖u₁‖) (R_sgn v₂))‖ := norm_add_le _ _
        _ ≤ ‖v₂‖ + P.M_1 * |s_gl (23 / 32) - s_gl ρ_m| * ‖v₂‖ := by
            rw [childBWireReflY_norm, hs_eq, h1_eq]
            have hlipA := P.hLip (s_gl ρ_m) (s_gl (23 / 32)) (R_sgn v₂)
            rw [childBWireReflY_norm] at hlipA
            exact add_le_add le_rfl hlipA
        _ ≤ (1 + P.M_1 * (L_s * (23 / 32 - ρ_m))) * ‖v₂‖ := by
            have hab : |(23 / 32 : ℝ) - ρ_m| = 23 / 32 - ρ_m := abs_of_nonneg (by linarith only [hρm_lt])
            have hlip := hsgl_lip ρ_m (23 / 32)
            rw [hab] at hlip
            have hmul : P.M_1 * |s_gl (23 / 32) - s_gl ρ_m| ≤ P.M_1 * (L_s * (23 / 32 - ρ_m)) :=
              mul_le_mul_of_nonneg_left hlip P.hM1_pos.le
            nlinarith only [norm_nonneg v₂, hmul]
        _ ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * R_34 := by
            have hexp : 1 + P.M_1 * L_s * (23 / 32 - ρ_m) ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) := by
              linarith only [Real.add_one_le_exp (P.M_1 * L_s * (23 / 32 - ρ_m))]
            exact mul_le_mul (by linarith only [hexp]) hv2_le (norm_nonneg _) (Real.exp_pos _).le
    have htermB : ‖P.Ainv (s_gl ‖u₁‖) (H v₂ - J_g v₂)‖ ≤ (1 / 64 : ℝ) * R_34 := by
      have hCε : P.C_inv * ε_L ≤ 1 / 64 := by
        have h1 : ε_L ≤ 1 / (64 * P.C_inv) := min_le_right _ _
        calc P.C_inv * ε_L ≤ P.C_inv * (1 / (64 * P.C_inv)) := mul_le_mul_of_nonneg_left h1 P.hCinv_pos.le
          _ = 1 / 64 := by field_simp [P.hCinv_pos.ne']
      calc ‖P.Ainv (s_gl ‖u₁‖) (H v₂ - J_g v₂)‖
          ≤ ‖P.Ainv (s_gl ‖u₁‖)‖ * ‖H v₂ - J_g v₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ P.C_inv * (ε_L * R_34) := mul_le_mul (P.hAinv_bd _) (hH_err.trans (mul_le_mul_of_nonneg_left hv2_le hεL_pos.le)) (norm_nonneg _) P.hCinv_pos.le
        _ = (P.C_inv * ε_L) * R_34 := by ring
        _ ≤ (1 / 64 : ℝ) * R_34 := mul_le_mul_of_nonneg_right hCε (hrrad_pos _).le
    have hrhs_le : ‖P.Ainv (s_gl ‖u₁‖) (H v₂)‖ ≤ (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 64) * R_34 := by
      rw [hH_split, map_add]
      linarith only [htermA, htermB, norm_add_le (P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂))) (P.Ainv (s_gl ‖u₁‖) (H v₂ - J_g v₂))]
    have hlhs_ge : (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32) * R_34 ≤ r_rad ‖u₁‖ := by
      have hrr_ge : r_rad ρ_m ≤ r_rad ‖u₁‖ := by
        rcases eq_or_lt_of_le (le_max_left ‖u₁‖ (21 / 32 : ℝ)) with heq | hlt1
        · rw [heq]
        · exact (hrrad_strictAnti (Set.mem_Ioi.mpr hu10) (Set.mem_Ioi.mpr (lt_of_lt_of_le hu10 (le_max_left _ _))) hlt1).le
      have hrat : r_rad ρ_m = R_34 * Real.exp (K * (3 / 4 - ρ_m)) := by
        rw [hrrad_ge_58 (le_trans (by norm_num) (le_max_right _ _)), hR34_eq, mul_assoc, ← Real.exp_add]
        congr 2; ring
      have he1 : 1 ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg P.hM1_pos.le hLs_pos.le) (by linarith only [hρm_lt]))
      have he2 : 1 + 1 / 32 ≤ Real.exp (K / 32) := by
        have h1 : 1 + K / 32 ≤ Real.exp (K / 32) := by linarith only [Real.add_one_le_exp (K / 32)]
        linarith only [h1, hK_ge1]
      have hmul_exp : Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * Real.exp (K / 32) ≤ Real.exp (K * (3 / 4 - ρ_m)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [K]; nlinarith only [hρm_lt, P.hM1_pos, hLs_pos])
      have h3 : Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32 ≤ Real.exp (K * (3 / 4 - ρ_m)) := by
        nlinarith only [he1, he2, hmul_exp]
      calc (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32) * R_34
          ≤ Real.exp (K * (3 / 4 - ρ_m)) * R_34 := mul_le_mul_of_nonneg_right h3 (hrrad_pos _).le
        _ = r_rad ρ_m := by rw [hrat, mul_comm]
        _ ≤ r_rad ‖u₁‖ := hrr_ge
    nlinarith only [hinv, hrhs_le, hlhs_ge, hrrad_pos (3 / 4)]
  -- Cleanly verify all properties of `σ_tiny`!
  have hσ_cd : ContDiffOn ℝ ∞ σ_tiny (Metric.ball (0 : Euc 2) (1 + δ_σ)) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    apply ContDiffAt.contDiffWithinAt
    by_cases h1 : ‖u‖ < 1 / 2
    · have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn x)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with x hx
        dsimp only [σ_tiny]; simp only [le_of_lt hx, ↓reduceIte]
      have hcd_in : ContDiffAt ℝ ∞
          (fun x : Euc 2 => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn x))) u :=
        (childBWireRotZ swarmZeroAngle).contDiff.contDiffAt.comp u
          (contDiff_childBWireInvStereoPlus.contDiffAt.comp u
            ((contDiffAt_const (c := (4 : ℝ))).smul R_sgn.contDiff.contDiffAt))
      exact hcd_in.congr_of_eventuallyEq hev
    · push Not at h1
      by_cases h2 : ‖u‖ < 3 / 4
      · have hu0 : 0 < ‖u‖ := by linarith
        have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_gl x)) := by
          filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hu0, h2⟩] with x ⟨hx0, hx2⟩
          dsimp only [σ_tiny]
          by_cases hx1 : ‖x‖ ≤ 1 / 2
          · rw [if_pos hx1]; exact hMatch_12 hx0 hx1
          · rw [if_neg hx1, if_pos hx2.le]
        exact ((childBWireRotZ swarmZeroAngle).contDiff.contDiffAt.comp u
          (contDiff_childBWireInvStereoMinus.contDiffAt.comp u (hFgl_cdAt hu0))).congr_of_eventuallyEq hev
      · push Not at h2
        have hlo : 23 / 32 < ‖u‖ := by linarith
        have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_outer x)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlo] with x hx
          dsimp only [σ_tiny]
          have hx1 : ¬ ‖x‖ ≤ 1 / 2 := by linarith
          rw [if_neg hx1]
          by_cases hx2 : ‖x‖ ≤ 3 / 4
          · rw [if_pos hx2, hMatch_23 hx.le hx2]
          · rw [if_neg hx2]
        have hv_mem : r_rad ‖u‖ • (‖u‖⁻¹ • u) ∈ Metric.ball (0 : Euc 2) r_good := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le,
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith), mul_one]
          exact lt_of_le_of_lt (hrrad_strictAnti (by norm_num) (by linarith) hlo).le hRhi_lt_rg
        have hFout_cd : ContDiffAt ℝ ∞ F_outer u :=
          (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).comp u
            (((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds (by linarith))).comp u (hnorm_cdAt (by linarith))).smul
              (hunit_cdAt (by linarith)))
        exact ((childBWireRotZ swarmZeroAngle).contDiff.contDiffAt.comp u
          (contDiff_childBWireInvStereoMinus.contDiffAt.comp u hFout_cd)).congr_of_eventuallyEq hev
  have hσ_norm (u : Euc 2) : ‖σ_tiny u‖ = 1 := by
    dsimp only [σ_tiny]; split_ifs <;> rw [childBWireRotZ_norm]
    · exact childBWireInvStereoPlus_norm _
    · exact childBWireInvStereoMinus_norm _
    · exact childBWireInvStereoMinus_norm _
  have hσ_imm : ∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ_tiny u) := by
    intro u hu
    by_cases h1 : ‖u‖ < 1 / 2
    · have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn x)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with x hx
        dsimp only [σ_tiny]; rw [if_pos (le_of_lt hx)]
      rw [hev.fderiv_eq]
      have hfd : HasFDerivAt (fun x : Euc 2 => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn x)))
          ((childBWireRotZ swarmZeroAngle).comp ((fderiv ℝ childBWireInvStereoPlus ((4 : ℝ) • R_sgn u)).comp ((4 : ℝ) • R_sgn))) u :=
        (childBWireRotZ swarmZeroAngle).hasFDerivAt.comp u
          ((contDiff_childBWireInvStereoPlus.differentiable (by simp) _).hasFDerivAt.comp u ((4 : ℝ) • R_sgn).hasFDerivAt)
      rw [hfd.fderiv]
      exact (childBWireRotZ_injective _).comp ((childBWireInvStereoPlus_fderiv_inj _).comp
        ((smul_right_injective (Euc 2) (by norm_num)).comp (childBWireReflY_injective flipY)))
    · push Not at h1
      by_cases h2 : ‖u‖ < 3 / 4
      · have hu0 : 0 < ‖u‖ := by linarith
        have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_gl x)) := by
          filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hu0, h2⟩] with x ⟨hx0, hx2⟩
          dsimp only [σ_tiny]
          by_cases hx1 : ‖x‖ ≤ 1 / 2
          · rw [if_pos hx1]; exact hMatch_12 hx0 hx1
          · rw [if_neg hx1, if_pos hx2.le]
        rw [hev.fderiv_eq]
        have hfd : HasFDerivAt (fun x : Euc 2 => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_gl x)))
            ((childBWireRotZ swarmZeroAngle).comp ((fderiv ℝ childBWireInvStereoMinus (F_gl u)).comp (fderiv ℝ F_gl u))) u :=
          (childBWireRotZ swarmZeroAngle).hasFDerivAt.comp u
            ((contDiff_childBWireInvStereoMinus.differentiable (by simp) _).hasFDerivAt.comp u
              ((hFgl_cdAt hu0).differentiableAt (by simp)).hasFDerivAt)
        rw [hfd.fderiv]
        exact (childBWireRotZ_injective _).comp ((childBWireInvStereoMinus_fderiv_inj _).comp (hFgl_bij hu0 h2.le).1)
      · push Not at h2
        have hlo : 23 / 32 < ‖u‖ := by linarith
        have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_outer x)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlo] with x hx
          dsimp only [σ_tiny]
          have hx1 : ¬ ‖x‖ ≤ 1 / 2 := by linarith
          rw [if_neg hx1]
          by_cases hx2 : ‖x‖ ≤ 3 / 4
          · rw [if_pos hx2, hMatch_23 hx.le hx2]
          · rw [if_neg hx2]
        rw [hev.fderiv_eq]
        have hv_norm : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ ≤ R_hi := by
          rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith), mul_one]
          exact (hrrad_strictAnti (by norm_num) (by linarith) hlo).le
        have hv_mem : r_rad ‖u‖ • (‖u‖⁻¹ • u) ∈ Metric.ball (0 : Euc 2) r_good := by
          rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hv_norm hRhi_lt_rg
        have hG_fd := (((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds (by linarith))).comp u
          (hnorm_cdAt (by linarith))).smul (hunit_cdAt (by linarith))).differentiableAt (by simp) |>.hasFDerivAt
        have hH_fd := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).differentiableAt (by simp) |>.hasFDerivAt
        have hFout_fd : HasFDerivAt F_outer ((fderiv ℝ H (r_rad ‖u‖ • (‖u‖⁻¹ • u))).comp
            (fderiv ℝ (fun x : Euc 2 => r_rad ‖x‖ • (‖x‖⁻¹ • x)) u)) u := hH_fd.comp u hG_fd
        have hfd : HasFDerivAt (fun x : Euc 2 => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_outer x)))
            ((childBWireRotZ swarmZeroAngle).comp ((fderiv ℝ childBWireInvStereoMinus (F_outer u)).comp
              ((fderiv ℝ H (r_rad ‖u‖ • (‖u‖⁻¹ • u))).comp
                (fderiv ℝ (fun x : Euc 2 => r_rad ‖x‖ • (‖x‖⁻¹ • x)) u)))) u :=
          (childBWireRotZ swarmZeroAngle).hasFDerivAt.comp u
            ((contDiff_childBWireInvStereoMinus.differentiable (by simp) _).hasFDerivAt.comp u hFout_fd)
        rw [hfd.fderiv]
        exact (childBWireRotZ_injective _).comp ((childBWireInvStereoMinus_fderiv_inj _).comp
          ((hH_bij hv_norm).1.comp (hrad_map_bij (by linarith)).1))
  -- Global injectivity of `σ_tiny` on `closedBall 0 (1 + δ_σ/2)`!
  have hσ_inj : Set.InjOn σ_tiny (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2)) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    -- Handle `u₁ = 0` or `u₂ = 0` first (`σ_tiny 0 = childBWireRotZ (-1, 0, 0)`, which is NEVER in `childBWireInvStereoMinus`!)
    by_cases h01 : u₁ = 0
    · subst h01
      by_contra h02
      have h2pos : 0 < ‖u₂‖ := norm_pos_iff.mpr (Ne.symm h02)
      have hEq' : childBWireInvStereoPlus (0 : Euc 2) = childBWireInvStereoMinus (if ‖u₂‖ ≤ 3 / 4 then F_gl u₂ else F_outer u₂) := by
        apply childBWireRotZ_injective swarmZeroAngle
        have h1 : σ_tiny 0 = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus 0) := by
          dsimp only [σ_tiny]; rw [if_pos (by rw [norm_zero]; norm_num), map_zero, smul_zero]
        have h2 : σ_tiny u₂ = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (if ‖u₂‖ ≤ 3 / 4 then F_gl u₂ else F_outer u₂)) := by
          dsimp only [σ_tiny]
          by_cases hle : ‖u₂‖ ≤ 1 / 2
          · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 h2pos hle
          · rw [if_neg hle]; split_ifs <;> rfl
        rw [← h1, ← h2, hEq]
      have h0 := congrArg (fun p : Euc 3 => p 0) hEq'
      have hgt := childBWireInvStereoMinus_fst_gt_neg_one (if ‖u₂‖ ≤ 3 / 4 then F_gl u₂ else F_outer u₂)
      simp [childBWireInvStereoPlus] at h0; linarith
    · by_cases h02 : u₂ = 0
      · subst h02
        have h1pos : 0 < ‖u₁‖ := norm_pos_iff.mpr h01
        have hEq' : childBWireInvStereoPlus (0 : Euc 2) = childBWireInvStereoMinus (if ‖u₁‖ ≤ 3 / 4 then F_gl u₁ else F_outer u₁) := by
          apply childBWireRotZ_injective swarmZeroAngle
          have h1 : σ_tiny 0 = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus 0) := by
          dsimp only [σ_tiny]; rw [if_pos (by rw [norm_zero]; norm_num), map_zero, smul_zero]
          have h2 : σ_tiny u₁ = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (if ‖u₁‖ ≤ 3 / 4 then F_gl u₁ else F_outer u₁)) := by
            dsimp only [σ_tiny]
            by_cases hle : ‖u₁‖ ≤ 1 / 2
            · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 h1pos hle
            · rw [if_neg hle]; split_ifs <;> rfl
          rw [← h1, ← h2, ← hEq]
        have h0 := congrArg (fun p : Euc 3 => p 0) hEq'
        have hgt := childBWireInvStereoMinus_fst_gt_neg_one (if ‖u₁‖ ≤ 3 / 4 then F_gl u₁ else F_outer u₁)
        simp [childBWireInvStereoPlus] at h0; linarith
      · -- Both `u₁ ≠ 0` and `u₂ ≠ 0`, so both land in `childBWireRotZ ∘ childBWireInvStereoMinus`!
        have h1pos : 0 < ‖u₁‖ := norm_pos_iff.mpr h01
        have h2pos : 0 < ‖u₂‖ := norm_pos_iff.mpr h02
        have hM (u : Euc 2) (hpos : 0 < ‖u‖) :
            σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (if ‖u‖ ≤ 3 / 4 then F_gl u else F_outer u)) := by
          dsimp only [σ_tiny]
          by_cases hle : ‖u‖ ≤ 1 / 2
          · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 hpos hle
          · rw [if_neg hle]; split_ifs <;> rfl
        rw [hM u₁ h1pos, hM u₂ h2pos] at hEq
        have hFeq : (if ‖u₁‖ ≤ 3 / 4 then F_gl u₁ else F_outer u₁) =
            (if ‖u₂‖ ≤ 3 / 4 then F_gl u₂ else F_outer u₂) :=
          childBWireInvStereoMinus_injective (childBWireRotZ_injective swarmZeroAngle hEq)
        by_cases ha : ‖u₁‖ ≤ 3 / 4 <;> by_cases hb : ‖u₂‖ ≤ 3 / 4
        · simp only [if_pos ha, if_pos hb] at hFeq
          exact hFgl_inj ⟨h1pos, ha⟩ ⟨h2pos, hb⟩ hFeq
        · simp only [if_pos ha, if_neg hb] at hFeq
          by_cases h23 : ‖u₁‖ < 23 / 32
          · exact False.elim (hGl_disj_Outer h1pos h23 (not_le.mp hb).le hFeq)
          · push Not at h23
            rw [hMatch_23 h23 ha] at hFeq
            have hv1 : ‖r_rad ‖u₁‖ • (‖u₁‖⁻¹ • u₁)‖ ≤ R_hi := by
              rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le), inv_mul_cancel₀ h1pos.ne', mul_one]
              rcases eq_or_lt_of_le h23 with heq | hlt
              · rw [← heq]
              · exact (hrrad_strictAnti (by norm_num) h1pos hlt).le
            have hv2 : ‖r_rad ‖u₂‖ • (‖u₂‖⁻¹ • u₂)‖ ≤ R_hi := by
              rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h2pos.ne', mul_one]
              exact (hrrad_strictAnti (by norm_num) h2pos (by linarith [not_le.mp hb])).le
            have hveq := hH_inj (mem_closedBall_zero_iff.mpr hv1) (mem_closedBall_zero_iff.mpr hv2) hFeq
            have hnr : r_rad ‖u₁‖ = r_rad ‖u₂‖ := by
              have h := congrArg norm hveq
              simpa [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le),
                Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h1pos.ne', inv_mul_cancel₀ h2pos.ne'] using h
            have hne := hrrad_strictAnti.injOn h1pos h2pos hnr
            rw [hne] at hveq
            exact smul_right_injective (Euc 2) (inv_ne_zero h2pos.ne')
              (smul_right_injective (Euc 2) (hrrad_pos ‖u₂‖).ne' hveq)
        · simp only [if_neg ha, if_pos hb] at hFeq
          by_cases h23 : ‖u₂‖ < 23 / 32
          · exact False.elim (hGl_disj_Outer h2pos h23 (not_le.mp ha).le hFeq.symm)
          · push Not at h23
            rw [hMatch_23 h23 hb] at hFeq
            have hv1 : ‖r_rad ‖u₁‖ • (‖u₁‖⁻¹ • u₁)‖ ≤ R_hi := by
              rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le), inv_mul_cancel₀ h1pos.ne', mul_one]
              exact (hrrad_strictAnti (by norm_num) h1pos (by linarith [not_le.mp ha])).le
            have hv2 : ‖r_rad ‖u₂‖ • (‖u₂‖⁻¹ • u₂)‖ ≤ R_hi := by
              rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h2pos.ne', mul_one]
              rcases eq_or_lt_of_le h23 with heq | hlt
              · rw [← heq]
              · exact (hrrad_strictAnti (by norm_num) h2pos hlt).le
            have hveq := hH_inj (mem_closedBall_zero_iff.mpr hv1) (mem_closedBall_zero_iff.mpr hv2) hFeq
            have hnr : r_rad ‖u₁‖ = r_rad ‖u₂‖ := by
              have h := congrArg norm hveq
              simpa [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le),
                Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h1pos.ne', inv_mul_cancel₀ h2pos.ne'] using h
            have hne := hrrad_strictAnti.injOn h1pos h2pos hnr
            rw [hne] at hveq
            exact smul_right_injective (Euc 2) (inv_ne_zero h2pos.ne')
              (smul_right_injective (Euc 2) (hrrad_pos ‖u₂‖).ne' hveq)
        · simp only [if_neg ha, if_neg hb] at hFeq
          have hv1 : ‖r_rad ‖u₁‖ • (‖u₁‖⁻¹ • u₁)‖ ≤ R_hi := by
            rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le), inv_mul_cancel₀ h1pos.ne', mul_one]
            exact (hrrad_strictAnti (by norm_num) h1pos (by linarith [not_le.mp ha])).le
          have hv2 : ‖r_rad ‖u₂‖ • (‖u₂‖⁻¹ • u₂)‖ ≤ R_hi := by
            rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h2pos.ne', mul_one]
            exact (hrrad_strictAnti (by norm_num) h2pos (by linarith [not_le.mp hb])).le
          have hveq := hH_inj (mem_closedBall_zero_iff.mpr hv1) (mem_closedBall_zero_iff.mpr hv2) hFeq
          have hnr : r_rad ‖u₁‖ = r_rad ‖u₂‖ := by
            have h := congrArg norm hveq
            simpa [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le),
              Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h1pos.ne', inv_mul_cancel₀ h2pos.ne'] using h
          have hne := hrrad_strictAnti.injOn h1pos h2pos hnr
          rw [hne] at hveq
          exact smul_right_injective (Euc 2) (inv_ne_zero h2pos.ne')
            (smul_right_injective (Euc 2) (hrrad_pos ‖u₂‖).ne' hveq)
  -- Exact range `σ_tiny '' closedBall 0 1 = S² \ (R_z ∘ π_-⁻¹ ∘ g '' ball 0 r_tiny)` via connectedness of `Euc 2`!
  -- Define `Φ_plane : Euc 2 → Euc 2` = `childBWireStereoMinus (childBWireRotZ (-φ_*) (σ_tiny u))` on `u ≠ 0` and on `ball 0 r_tiny` = `g`!
  -- Wait: even simpler! In `π_-`-plane, the union `A := (σ_tiny '' closedBall 0 1) ∪ (R_z ∘ π_-⁻¹ ∘ g '' ball 0 r_tiny)`
  -- is BOTH closed AND open in `SphereS2` (since `σ_tiny '' ball 0 (1 + δ_σ/2)` and `R_z ∘ π_-⁻¹ ∘ g '' ball 0 r_tiny` are open in `S²` and match seamlessly along `‖u‖ = 1`!) — AND `SphereS2` is connected!
  have hRange_iff : ∀ p : Euc 3, ‖p‖ = 1 →
      (p ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 ↔
        p ∉ (fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) ''
          Metric.ball (0 : Euc 2) r_tiny) := by
    -- First show `σ_tiny '' closedBall 0 1` and `R_z ∘ π_-⁻¹ ∘ g '' ball 0 r_tiny` are DISJOINT!
    have hDisj : Disjoint (σ_tiny '' Metric.closedBall (0 : Euc 2) 1)
        ((fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) '' Metric.ball (0 : Euc 2) r_tiny) := by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
      rw [mem_closedBall_zero_iff] at hu; rw [Metric.mem_ball, dist_zero_right] at hv
      have hu0 : u ≠ 0 := by
        intro h0; subst h0
        have hEq' : childBWireInvStereoPlus (0 : Euc 2) = childBWireInvStereoMinus (g v) := by
          apply childBWireRotZ_injective swarmZeroAngle
          have h1 : σ_tiny 0 = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus 0) := by
            dsimp only [σ_tiny]; rw [if_pos (by rw [norm_zero]; norm_num), map_zero, smul_zero]
          exact h1.symm.trans hEq.symm
        have h0' := congrArg (fun p : Euc 3 => p 0) hEq'
        have hgt := childBWireInvStereoMinus_fst_gt_neg_one (g v)
        simp [childBWireInvStereoPlus] at h0'; linarith
      have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hM : σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (if ‖u‖ ≤ 3 / 4 then F_gl u else F_outer u)) := by
        dsimp only [σ_tiny]
        by_cases hle : ‖u‖ ≤ 1 / 2
        · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 hupos hle
        · rw [if_neg hle]; split_ifs <;> rfl
      rw [hM] at hEq
      have hFeq : g v = (if ‖u‖ ≤ 3 / 4 then F_gl u else F_outer u) :=
        childBWireInvStereoMinus_injective (childBWireRotZ_injective swarmZeroAngle hEq)
      have hv_lt_Rmid : ‖v‖ ≤ R_mid := hv.le.trans hR_ord.1.le
      have hgv_H : g v = H v := (hH_eq_g hv_lt_Rmid).symm
      by_cases ha : ‖u‖ ≤ 3 / 4
      · rw [if_pos ha] at hFeq
        by_cases h23 : ‖u‖ < 23 / 32
        · -- `‖v‖ < r_tiny = r_rad 1`: express `v` via `u₂` or bound `‖Ainv (s_gl ‖u‖) (H v)‖`!
          -- Wait: pick `ρ₂ := 1`, `‖v‖ < r_tiny < R_34`, exact same bound as `hGl_disj_Outer`!
          have hinv := congrArg (fun w => ‖P.Ainv (s_gl ‖u‖) w‖) hFeq.symm
          dsimp only [F_gl] at hinv
          rw [map_smul, P.hInv_left, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, childBWireReflY_norm,
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne', mul_one,
            hgv_H] at hinv
          have hv_le34 : ‖v‖ ≤ R_34 := hv_lt_Rmid.trans hR_ord.2.1.le
          have hH_split : H v = P.A 1 (R_sgn v) + (H v - J_g v) := by
            rw [P.hA_one 1 le_rfl]; change H v = J_g (R_sgn (R_sgn v)) + (H v - J_g v)
            rw [childBWireReflY_invol]; abel
          have hH_err : ‖H v - J_g v‖ ≤ ε_L * ‖v‖ := by
            rw [← hgv_H]; exact hg_val_bd (hv_le34.trans hR_ord.2.2.le)
          let ρ_m : ℝ := max ‖u‖ (21 / 32)
          have hρm_lt : ρ_m < 23 / 32 := max_lt h23 (by norm_num)
          have hs_eq : s_gl ‖u‖ = s_gl ρ_m := by
            by_cases h1 : ‖u‖ ≤ 21 / 32
            · dsimp only [ρ_m]; rw [max_eq_right h1,
                Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (‖u‖ - 21 / 32) ≤ 0),
                Real.smoothTransition.zero_of_nonpos (by norm_num : 16 * ((21 / 32 : ℝ) - 21 / 32) ≤ 0)]
            · dsimp only [ρ_m]; rw [max_eq_left (not_le.mp h1).le]
          have h1_eq : (1 : ℝ) = s_gl (23 / 32) := (Real.smoothTransition.one_of_one_le (by norm_num)).symm
          have htermA : ‖P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v))‖ ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * R_34 := by
            have hdec : P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v)) =
                R_sgn v + P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v) - P.A (s_gl ‖u‖) (R_sgn v)) := by
              rw [map_sub, P.hInv_left]; abel
            rw [hdec]
            calc ‖R_sgn v + P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v) - P.A (s_gl ‖u‖) (R_sgn v))‖
                ≤ ‖R_sgn v‖ + ‖P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v) - P.A (s_gl ‖u‖) (R_sgn v))‖ := norm_add_le _ _
              _ ≤ ‖v‖ + P.M_1 * |s_gl (23 / 32) - s_gl ρ_m| * ‖v‖ := by
                  rw [childBWireReflY_norm, hs_eq, h1_eq]
                  exact add_le_add le_rfl (by simpa [childBWireReflY_norm] using P.hLip (s_gl ρ_m) (s_gl (23 / 32)) (R_sgn v))
              _ ≤ (1 + P.M_1 * (L_s * (23 / 32 - ρ_m))) * ‖v‖ := by
                  have hab : |(23 / 32 : ℝ) - ρ_m| = 23 / 32 - ρ_m := abs_of_nonneg (by linarith only [hρm_lt])
                  have hlip := hsgl_lip ρ_m (23 / 32)
                  rw [hab] at hlip
                  have hmul : P.M_1 * |s_gl (23 / 32) - s_gl ρ_m| ≤ P.M_1 * (L_s * (23 / 32 - ρ_m)) :=
                    mul_le_mul_of_nonneg_left hlip P.hM1_pos.le
                  nlinarith only [norm_nonneg v, hmul]
              _ ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * R_34 := by
                  have hexp : 1 + P.M_1 * L_s * (23 / 32 - ρ_m) ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) := by
                    linarith only [Real.add_one_le_exp (P.M_1 * L_s * (23 / 32 - ρ_m))]
                  exact mul_le_mul (by linarith only [hexp]) hv_le34 (norm_nonneg _) (Real.exp_pos _).le
          have htermB : ‖P.Ainv (s_gl ‖u‖) (H v - J_g v)‖ ≤ (1 / 64 : ℝ) * R_34 := by
            have hCε : P.C_inv * ε_L ≤ 1 / 64 := by
              have h1 : ε_L ≤ 1 / (64 * P.C_inv) := min_le_right _ _
              calc P.C_inv * ε_L ≤ P.C_inv * (1 / (64 * P.C_inv)) := mul_le_mul_of_nonneg_left h1 P.hCinv_pos.le
                _ = 1 / 64 := by field_simp [P.hCinv_pos.ne']
            calc ‖P.Ainv (s_gl ‖u‖) (H v - J_g v)‖
                ≤ ‖P.Ainv (s_gl ‖u‖)‖ * ‖H v - J_g v‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ P.C_inv * (ε_L * R_34) := mul_le_mul (P.hAinv_bd _) (hH_err.trans (mul_le_mul_of_nonneg_left hv_le34 hεL_pos.le)) (norm_nonneg _) P.hCinv_pos.le
              _ = (P.C_inv * ε_L) * R_34 := by ring
              _ ≤ (1 / 64 : ℝ) * R_34 := mul_le_mul_of_nonneg_right hCε (hrrad_pos _).le
          have hrhs_le : ‖P.Ainv (s_gl ‖u‖) (H v)‖ ≤ (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 64) * R_34 := by
            rw [hH_split, map_add]
            linarith only [htermA, htermB, norm_add_le (P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v))) (P.Ainv (s_gl ‖u‖) (H v - J_g v))]
          have hlhs_ge : (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32) * R_34 ≤ r_rad ‖u‖ := by
            have hrr_ge : r_rad ρ_m ≤ r_rad ‖u‖ := by
              rcases eq_or_lt_of_le (le_max_left ‖u‖ (21 / 32 : ℝ)) with heq | hlt1
              · rw [heq]
              · exact (hrrad_strictAnti hupos (lt_of_lt_of_le hupos (le_max_left _ _)) hlt1).le
            have hrat : r_rad ρ_m = R_34 * Real.exp (K * (3 / 4 - ρ_m)) := by
              rw [hrrad_ge_58 (le_trans (by norm_num) (le_max_right _ _)), hR34_eq, mul_assoc, ← Real.exp_add]
              congr 2; ring
            have he1 : 1 ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg P.hM1_pos.le hLs_pos.le) (by linarith only [hρm_lt]))
            have he2 : 1 + 1 / 32 ≤ Real.exp (K / 32) := by
              have h1 : 1 + K / 32 ≤ Real.exp (K / 32) := by linarith only [Real.add_one_le_exp (K / 32)]
              linarith only [h1, hK_ge1]
            have hmul_exp : Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * Real.exp (K / 32) ≤ Real.exp (K * (3 / 4 - ρ_m)) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [K]; nlinarith only [hρm_lt, P.hM1_pos, hLs_pos])
            have h3 : Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32 ≤ Real.exp (K * (3 / 4 - ρ_m)) := by
              nlinarith only [he1, he2, hmul_exp]
            calc (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32) * R_34
                ≤ Real.exp (K * (3 / 4 - ρ_m)) * R_34 := mul_le_mul_of_nonneg_right h3 (hrrad_pos _).le
              _ = r_rad ρ_m := by rw [hrat, mul_comm]
              _ ≤ r_rad ‖u‖ := hrr_ge
          nlinarith only [hinv, hrhs_le, hlhs_ge, hrrad_pos (3 / 4)]
        · push Not at h23
          rw [hMatch_23 h23 ha, hgv_H] at hFeq
          have hv1 : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ ≤ R_hi := by
            rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne', mul_one]
            rcases eq_or_lt_of_le h23 with heq | hlt
            · rw [← heq]
            · exact (hrrad_strictAnti (by norm_num) hupos hlt).le
          have hveq := hH_inj (mem_closedBall_zero_iff.mpr (hv_lt_Rmid.trans (hR_ord.2.1.le.trans hR_ord.2.2.le)))
            (mem_closedBall_zero_iff.mpr hv1) hFeq
          have hnr : ‖v‖ = r_rad ‖u‖ := by
            have h := congrArg norm hveq
            simpa [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le),
              inv_mul_cancel₀ hupos.ne'] using h
          have hge : r_tiny ≤ r_rad ‖u‖ := by
            rw [← hrrad_1]; rcases eq_or_lt_of_le hu with heq | hlt
            · rw [heq]
            · exact (hrrad_strictAnti hupos zero_lt_one hlt).le
          linarith
      · rw [if_neg ha, hgv_H] at hFeq
        have hv1 : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ ≤ R_hi := by
          rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne', mul_one]
          exact (hrrad_strictAnti (by norm_num) hupos (by linarith [not_le.mp ha])).le
        have hveq := hH_inj (mem_closedBall_zero_iff.mpr (hv_lt_Rmid.trans (hR_ord.2.1.le.trans hR_ord.2.2.le)))
          (mem_closedBall_zero_iff.mpr hv1) hFeq
        have hnr : ‖v‖ = r_rad ‖u‖ := by
          have h := congrArg norm hveq
          simpa [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le),
            inv_mul_cancel₀ hupos.ne'] using h
        have hge : r_tiny ≤ r_rad ‖u‖ := by
          rw [← hrrad_1]; rcases eq_or_lt_of_le hu with heq | hlt
          · rw [heq]
          · exact (hrrad_strictAnti hupos zero_lt_one hlt).le
        linarith
    -- Second, show EVERY `p ∈ S²` lies in the union `U_tot := (σ_tiny '' closedBall 0 1) ∪ (R_z ∘ π_-⁻¹ ∘ g '' ball 0 r_tiny)`
    -- via `IsPreconnected` on `Euc 2` in `π_-`-coordinates!
    have hCover : ∀ p : Euc 3, ‖p‖ = 1 →
        p ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 ∨
          p ∈ (fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) '' Metric.ball (0 : Euc 2) r_tiny := by
      intro p hp
      let p' : Euc 3 := childBWireRotZ (-swarmZeroAngle) p
      have hp'_norm : ‖p'‖ = 1 := by rw [childBWireRotZ_norm, hp]
      by_cases hp0 : p' 0 = -1
      · left
        have hp'eq : p' = childBWireInvStereoPlus (0 : Euc 2) := by
          have hsq : p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 = 1 := by rw [← childBWire_euc3_norm_sq, hp'_norm]; norm_num
          have h1 : p' 1 = 0 := by nlinarith only [hsq, hp0, sq_nonneg (p' 1), sq_nonneg (p' 2)]
          have h2 : p' 2 = 0 := by nlinarith only [hsq, hp0, sq_nonneg (p' 1), sq_nonneg (p' 2)]
          ext i; fin_cases i <;> simp [childBWireInvStereoPlus, hp0, h1, h2]
        refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
        dsimp only [σ_tiny]; rw [if_pos (by rw [norm_zero]; norm_num), map_zero, smul_zero, ← hp'eq]
        exact childBWireRotZ_inv_right _ _
      · have hp0_gt : -1 < p' 0 := by
          have hsq : p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 = 1 := by rw [← childBWire_euc3_norm_sq, hp'_norm]; norm_num
          have hle : -1 ≤ p' 0 := by nlinarith only [hsq, sq_nonneg (p' 1), sq_nonneg (p' 2)]
          exact lt_of_le_of_ne hle (Ne.symm hp0)
        -- Map `p' ↦ w := childBWireStereoMinus p' ∈ Euc 2` and show `S_plane := (π_- ∘ R_z⁻¹ '' σ_tiny(D² \ {0})) ∪ (g '' ball 0 r_tiny) = univ`!
        let w_tgt : Euc 2 := childBWireStereoMinus p'
        have hp_from_w : p = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus w_tgt) := by
          dsimp only [w_tgt]; rw [childBWireInvStereoMinus_stereo hp'_norm hp0_gt, childBWireRotZ_inv_right]
        let F_plane (u : Euc 2) : Euc 2 := if ‖u‖ ≤ 3 / 4 then F_gl u else F_outer u
        let S_cov : Set (Euc 2) := (F_plane '' {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ ≤ 1}) ∪ (g '' Metric.ball (0 : Euc 2) r_tiny)
        -- Show `S_cov` is BOTH open and closed in `Euc 2`, and `0 ∈ S_cov`, hence `S_cov = univ`!
        have hScov_eq_open : S_cov =
            (F_plane '' {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ < 1 + δ_σ / 2}) ∪ (g '' Metric.ball (0 : Euc 2) R_mid) := by
          ext w; constructor
          · rintro (⟨u, ⟨hu0, hu1⟩, rfl⟩ | ⟨v, hv, rfl⟩)
            · exact Or.inl ⟨u, ⟨hu0, by linarith [hδσ_pos]⟩, rfl⟩
            · exact Or.inr ⟨v, Metric.ball_subset_ball hR_ord.1.le hv, rfl⟩
          · rintro (⟨u, ⟨hu0, hult⟩, rfl⟩ | ⟨v, hv, rfl⟩)
            · by_cases hu1 : ‖u‖ ≤ 1
              · exact Or.inl ⟨u, ⟨hu0, hu1⟩, rfl⟩
              · push Not at hu1
                right
                have hgt : 3 / 4 < ‖u‖ := by linarith
                have hv_lt : r_rad ‖u‖ < r_tiny := by
                  rw [← hrrad_1]; exact hrrad_strictAnti zero_lt_one hu0 hu1
                have hF : F_plane u = g (r_rad ‖u‖ • (‖u‖⁻¹ • u)) := by
                  dsimp only [F_plane, F_outer]; rw [if_neg (not_le.mpr hgt)]
                  apply hH_eq_g
                  rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]
                  exact hv_lt.le.trans hR_ord.1.le
                rw [hF]
                exact ⟨r_rad ‖u‖ • (‖u‖⁻¹ • u), by
                  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]; exact hv_lt, rfl⟩
            · rw [Metric.mem_ball, dist_zero_right] at hv
              by_cases hlt : ‖v‖ < r_tiny
              · exact Or.inr ⟨v, by rwa [Metric.mem_ball, dist_zero_right], rfl⟩
              · push Not at hlt
                left
                have hv0 : 0 < ‖v‖ := lt_of_lt_of_le hrtiny_pos hlt
                -- Solve `r_rad ρ = ‖v‖` on `[7/8, 1]` by IVT!
                have h78 : ‖v‖ ≤ r_rad (7 / 8) := hv.le
                have h1 : r_rad 1 ≤ ‖v‖ := by rwa [hrrad_1]
                have hcont : ContinuousOn r_rad (Set.Icc (7 / 8 : ℝ) 1) :=
                  hrrad_cd.continuousOn.mono fun x hx => by linarith [hx.1]
                obtain ⟨ρ, ⟨hρlo, hρhi⟩, hρeq⟩ := intermediate_value_Icc' (by norm_num : (7 / 8 : ℝ) ≤ 1) hcont ⟨h1, h78⟩
                let u : Euc 2 := (ρ / ‖v‖) • v
                have hun : ‖u‖ = ρ := by
                  dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le),
                    div_mul_cancel₀ _ hv0.ne']
                have hu_dir : r_rad ‖u‖ • (‖u‖⁻¹ • u) = v := by
                  rw [hun, hρeq]; dsimp only [u]
                  rw [smul_smul, smul_smul]
                  have hcoef : ‖v‖ * (ρ⁻¹ * (ρ / ‖v‖)) = 1 := by
                    field_simp [hv0.ne', (by linarith only [hρlo] : ρ ≠ 0)]
                  rw [hcoef, one_smul]
                refine ⟨u, ⟨by linarith, by linarith⟩, ?_⟩
                dsimp only [F_plane, F_outer]
                rw [if_neg (by linarith : ¬ ‖u‖ ≤ 3 / 4), hu_dir, hH_eq_g hv.le]
        have hScov_open : IsOpen S_cov := by
          rw [hScov_eq_open]
          apply IsOpen.union
          · -- `F_plane` is an immersion on the open annulus `{0 < ‖u‖ < 1 + δ_σ/2}` → open image by IFT!
            rw [isOpen_iff_mem_nhds]; rintro _ ⟨u, ⟨hu0, hult⟩, rfl⟩
            have hF_cdAt : ContDiffAt ℝ ∞ F_plane u := by
              by_cases h2 : ‖u‖ < 3 / 4
              · have hev : F_plane =ᶠ[𝓝 u] F_gl := by
                  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h2] with x hx
                  dsimp only [F_plane]; rw [if_pos (le_of_lt hx)]
                exact (hFgl_cdAt hu0).congr_of_eventuallyEq hev
              · push Not at h2
                have hlo : 23 / 32 < ‖u‖ := by linarith
                have hev : F_plane =ᶠ[𝓝 u] F_outer := by
                  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlo] with x hx
                  dsimp only [F_plane]
                  by_cases hx2 : ‖x‖ ≤ 3 / 4
                  · rw [if_pos hx2, hMatch_23 hx.le hx2]
                  · rw [if_neg hx2]
                have hv_mem : r_rad ‖u‖ • (‖u‖⁻¹ • u) ∈ Metric.ball (0 : Euc 2) r_good := by
                  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]
                  exact lt_of_le_of_lt (hrrad_strictAnti (by norm_num) hu0 hlo).le hRhi_lt_rg
                have hFout_cd : ContDiffAt ℝ ∞ F_outer u :=
                  (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).comp u
                    (((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu0)).comp u (hnorm_cdAt hu0)).smul (hunit_cdAt hu0))
                exact hFout_cd.congr_of_eventuallyEq hev
            have hF_bij : Function.Bijective (fderiv ℝ F_plane u) := by
              by_cases h2 : ‖u‖ < 3 / 4
              · have hev : F_plane =ᶠ[𝓝 u] F_gl := by
                  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h2] with x hx
                  dsimp only [F_plane]; rw [if_pos (le_of_lt hx)]
                rw [hev.fderiv_eq]; exact hFgl_bij hu0 h2.le
              · push Not at h2
                have hlo : 23 / 32 < ‖u‖ := by linarith
                have hev : F_plane =ᶠ[𝓝 u] F_outer := by
                  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlo] with x hx
                  dsimp only [F_plane]
                  by_cases hx2 : ‖x‖ ≤ 3 / 4
                  · rw [if_pos hx2, hMatch_23 hx.le hx2]
                  · rw [if_neg hx2]
                rw [hev.fderiv_eq]
                have hv_norm : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ ≤ R_hi := by
                  rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]
                  exact (hrrad_strictAnti (by norm_num) hu0 hlo).le
                have hv_mem : r_rad ‖u‖ • (‖u‖⁻¹ • u) ∈ Metric.ball (0 : Euc 2) r_good := by
                  rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hv_norm hRhi_lt_rg
                have hG_fd := (((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu0)).comp u
                  (hnorm_cdAt hu0)).smul (hunit_cdAt hu0)).differentiableAt (by simp) |>.hasFDerivAt
                have hH_fd := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).differentiableAt (by simp) |>.hasFDerivAt
                rw [(hH_fd.comp u hG_fd).fderiv]
                exact (hH_bij hv_norm).comp (hrad_map_bij hu0)
            let L : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ F_plane u).toLinearMap hF_bij).toContinuousLinearEquiv
            have hfd : HasFDerivAt F_plane (L : Euc 2 →L[ℝ] Euc 2) u := by
              have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ F_plane u := ContinuousLinearMap.ext fun _ => rfl
              rw [this]; exact (hF_cdAt.differentiableAt (by simp)).hasFDerivAt
            let ph := hF_cdAt.toOpenPartialHomeomorph F_plane hfd (by simp)
            have hop_ann : IsOpen {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 1 + δ_σ / 2} :=
              (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
            have hnhds : ph.source ∩ {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 1 + δ_σ / 2} ∈ 𝓝 u :=
              (ph.open_source.inter hop_ann).mem_nhds ⟨hF_cdAt.mem_toOpenPartialHomeomorph_source hfd (by simp), hu0, hult⟩
            have himg_open : IsOpen (ph '' (ph.source ∩ {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 1 + δ_σ / 2})) :=
              ph.isOpen_image_of_subset_source (ph.open_source.inter hop_ann) inter_subset_left
            refine mem_of_superset (himg_open.mem_nhds ⟨u, ⟨hF_cdAt.mem_toOpenPartialHomeomorph_source hfd (by simp), hu0, hult⟩, rfl⟩) ?_
            rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
          · -- `g` is an immersion on `ball 0 R_mid` → open image by IFT!
            rw [isOpen_iff_mem_nhds]; rintro _ ⟨v, hv, rfl⟩
            have hv_hi : ‖v‖ ≤ R_hi := (Metric.mem_ball.mp hv |> fun h => by rw [dist_zero_right] at h; exact h.le).trans
              (hR_ord.2.1.le.trans hR_ord.2.2.le)
            have hgv_cd : ContDiffAt ℝ ∞ g v := hg_cd.contDiffAt
              (Metric.isOpen_ball.mem_nhds (lt_of_le_of_lt hv_hi (lt_of_lt_of_le hRhi_lt_rg ((min_le_left _ _).trans (by linarith)))))
            have hev_gH : g =ᶠ[𝓝 v] H := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hv] with x hx
              exact (hH_eq_g (by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le)).symm
            have hgv_bij : Function.Bijective (fderiv ℝ g v) := by
              rw [hev_gH.fderiv_eq]; exact hH_bij hv_hi
            let L : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ g v).toLinearMap hgv_bij).toContinuousLinearEquiv
            have hfd : HasFDerivAt g (L : Euc 2 →L[ℝ] Euc 2) v := by
              have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ g v := ContinuousLinearMap.ext fun _ => rfl
              rw [this]; exact (hgv_cd.differentiableAt (by simp)).hasFDerivAt
            let ph := hgv_cd.toOpenPartialHomeomorph g hfd (by simp)
            have himg_open : IsOpen (ph '' (ph.source ∩ Metric.ball (0 : Euc 2) R_mid)) :=
              ph.isOpen_image_of_subset_source (ph.open_source.inter Metric.isOpen_ball) inter_subset_left
            refine mem_of_superset (himg_open.mem_nhds ⟨v, ⟨hgv_cd.mem_toOpenPartialHomeomorph_source hfd (by simp), hv⟩, rfl⟩) ?_
            rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        -- Show `S_cov` is CLOSED in `Euc 2`!
        -- Notice `F_plane '' {0 < ‖u‖ ≤ 1/2} = {w : Euc 2 | 1/2 ≤ ‖w‖}` (exact!) and the rest is compact!
        have hScov_eq_closed : S_cov =
            {w : Euc 2 | 1 / 2 ≤ ‖w‖} ∪
            (F_plane '' {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) ∪
            (g '' Metric.closedBall (0 : Euc 2) r_tiny) := by
          ext w; constructor
          · rintro (⟨u, ⟨hu0, hu1⟩, rfl⟩ | ⟨v, hv, rfl⟩)
            · by_cases hhalf : ‖u‖ ≤ 1 / 2
              · left; left
                dsimp only [F_plane, F_gl]
                rw [if_pos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (‖u‖ - 21 / 32) ≤ 0),
                  P.hA_zero 0 le_rfl, ContinuousLinearMap.id_apply, hrrad_le_half hu0 hhalf, norm_smul,
                  Real.norm_of_nonneg (by positivity), childBWireReflY_norm, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]
                rw [one_div, le_inv_comm₀ (by norm_num) (by positivity)]; linarith
              · left; right; exact ⟨u, ⟨(not_le.mp hhalf).le, hu1⟩, rfl⟩
            · right; exact ⟨v, Metric.ball_subset_closedBall hv, rfl⟩
          · rintro ((hw | ⟨u, ⟨hu1, hu2⟩, rfl⟩) | ⟨v, hv, rfl⟩)
            · left
              have hwn : 0 < ‖w‖ := by linarith
              let u : Euc 2 := (1 / (4 * ‖w‖ ^ 2)) • R_sgn w
              have hun : ‖u‖ = 1 / (4 * ‖w‖) := by
                dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), childBWireReflY_norm, sq]
                field_simp [hwn.ne']
              have hu0 : 0 < ‖u‖ := by rw [hun]; positivity
              have hu_le : ‖u‖ ≤ 1 / 2 := by
                rw [hun, div_le_iff₀ (by positivity)]; linarith
              refine ⟨u, ⟨hu0, by linarith⟩, ?_⟩
              dsimp only [F_plane, F_gl]
              rw [if_pos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (‖u‖ - 21 / 32) ≤ 0),
                P.hA_zero 0 le_rfl, ContinuousLinearMap.id_apply, hrrad_le_half hu0 hu_le, map_smul, map_smul,
                childBWireReflY_invol, smul_smul, smul_smul, hun]
              have hcoef : 1 / (4 * (1 / (4 * ‖w‖))) * ((1 / (4 * ‖w‖))⁻¹ * (1 / (4 * ‖w‖ ^ 2))) = 1 := by
                field_simp [hwn.ne']
              rw [hcoef, one_smul]
            · left; exact ⟨u, ⟨by linarith, hu2⟩, rfl⟩
            · rw [mem_closedBall_zero_iff] at hv
              rcases lt_or_eq_of_le hv with hlt | heq
              · exact Or.inr ⟨v, by rwa [Metric.mem_ball, dist_zero_right], rfl⟩
              · left
                let u : Euc 2 := r_tiny⁻¹ • v
                have hun : ‖u‖ = 1 := by
                  dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrtiny_pos.le), heq,
                    inv_mul_cancel₀ hrtiny_pos.ne']
                refine ⟨u, ⟨by linarith, hun.le⟩, ?_⟩
                dsimp only [F_plane, F_outer]
                rw [if_neg (by linarith : ¬ ‖u‖ ≤ 3 / 4), hun, hrrad_1, inv_one, one_smul]
                have hru : r_tiny • u = v := by
                  dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hrtiny_pos.ne', one_smul]
                rw [hru, hH_eq_g (heq.le.trans hR_ord.1.le)]
        have hScov_closed : IsClosed S_cov := by
          rw [hScov_eq_closed]
          refine ((isClosed_le continuous_const continuous_norm).union ?_).union ?_
          · have hcpt : IsCompact {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
              (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
                ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
                fun _ h => mem_closedBall_zero_iff.mpr h.2
            have hF_cont : ContinuousOn F_plane {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
              intro u hu
              have hEq : F_plane =ᶠ[𝓝 u] (childBWireStereoMinus ∘ childBWireRotZ (-swarmZeroAngle) ∘ σ_tiny) := by
                filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show (0 : ℝ) < ‖u‖ by linarith [hu.1])] with x hx
                change F_plane x = childBWireStereoMinus (childBWireRotZ (-swarmZeroAngle) (σ_tiny x))
                have hM : σ_tiny x = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_plane x)) := by
                  dsimp only [σ_tiny, F_plane]
                  by_cases hle : ‖x‖ ≤ 1 / 2
                  · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 hx hle
                  · rw [if_neg hle]; split_ifs <;> rfl
                rw [hM, childBWireRotZ_inv_left, childBWireStereoMinus_inv]
              have hσ_at : ContinuousAt σ_tiny u :=
                (hσ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith [hu.2, hδσ_pos]))).continuousAt
              have hst_at : ContinuousAt childBWireStereoMinus (childBWireRotZ (-swarmZeroAngle) (σ_tiny u)) := by
                have hM : σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_plane u)) := by
                  dsimp only [σ_tiny, F_plane]
                  by_cases hle : ‖u‖ ≤ 1 / 2
                  · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 (by linarith [hu.1]) hle
                  · rw [if_neg hle]; split_ifs <;> rfl
                have hgt : -1 < (childBWireRotZ (-swarmZeroAngle) (σ_tiny u)) 0 := by
                  rw [hM, childBWireRotZ_inv_left]; exact childBWireInvStereoMinus_fst_gt_neg_one _
                exact (contDiffOn_childBWireStereoMinus.contDiffAt
                  ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mem_nhds hgt)).continuousAt
              exact ((hst_at.comp ((childBWireRotZ (-swarmZeroAngle)).continuous.continuousAt.comp hσ_at)).congr hEq.symm).continuousWithinAt
            exact (hcpt.image_of_continuousOn hF_cont).isClosed
          · have hsub : Metric.closedBall (0 : Euc 2) r_tiny ⊆ Metric.ball (0 : Euc 2) r_dom :=
              Metric.closedBall_subset_ball (by linarith)
            exact ((isCompact_closedBall (0 : Euc 2) r_tiny).image_of_continuousOn (hg_cd.continuousOn.mono hsub)).isClosed
        have hScov_ne : S_cov.Nonempty := ⟨0, Or.inr ⟨0, Metric.mem_ball_self hrtiny_pos, hg_0⟩⟩
        have hScov_univ : S_cov = Set.univ := isClopen_iff.mp ⟨hScov_closed, hScov_open⟩ |>.resolve_left hScov_ne.ne_empty
        have hw_mem : w_tgt ∈ S_cov := by rw [hScov_univ]; trivial
        rcases hw_mem with ⟨u, ⟨hu0, hu1⟩, huEq⟩ | ⟨v, hv, hvEq⟩
        · left
          refine ⟨u, mem_closedBall_zero_iff.mpr hu1, ?_⟩
          have hM : σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_plane u)) := by
            dsimp only [σ_tiny, F_plane]
            by_cases hle : ‖u‖ ≤ 1 / 2
            · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 hu0 hle
            · rw [if_neg hle]; split_ifs <;> rfl
          rw [hM, huEq, ← hp_from_w]
        · right; exact ⟨v, hv, by rw [hvEq, ← hp_from_w]⟩
    intro p hp
    constructor
    · exact fun h => Set.disjoint_left.mp hDisj h
    · exact fun h => (hCover p hp).resolve_right h
  -- Package all outputs cleanly!
  refine ⟨flipY, r_tiny, δ_σ, r_rad, σ_tiny, hrtiny_pos, h4rtiny_lt, hδσ_pos, le_rfl,
    hrrad_cd, hrrad_strictAnti, fun ρ _ => hrrad_pos ρ, hrrad_1, ?_, ?_, hσ_cd, fun u _ => hσ_norm u,
    hσ_imm, hσ_inj, ?_, ?_, hRange_iff, ?_⟩
  · intro ρ hlo _
    have hle : r_rad ρ ≤ R_mid := by
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · exact le_rfl
      · exact (hrrad_strictAnti (by norm_num) (by linarith) hlt).le
    have hRmid_lt : R_mid < r_dom / 2 :=
      lt_of_lt_of_le (hR_ord.2.1.trans (hR_ord.2.2.trans hRhi_lt_rg)) (min_le_left _ _)
    linarith
  · intro ρ hlo _; exact hrrad_deriv_neg (by linarith)
  · intro u hu; dsimp only [σ_tiny]; rw [if_pos hu]
  · intro u hlo _
    dsimp only [σ_tiny, F_outer]
    rw [if_neg (by linarith : ¬ ‖u‖ ≤ 1 / 2), if_neg (by linarith : ¬ ‖u‖ ≤ 3 / 4)]
    have hle : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ ≤ R_mid := by
      rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith), mul_one]
      rcases eq_or_lt_of_le hlo with heq | hlt
      · rw [← heq]
      · exact (hrrad_strictAnti (by norm_num) (by linarith) hlt).le
    rw [hH_eq_g hle]
  · -- `σ_tiny u` for `1/2 ≤ ‖u‖ ≤ 1` avoids the inner half-ball `childBWireRotZ ∘ childBWireInvStereoPlus (4 • R_sgn '' ball 0 (1/2))`!
    rintro u hu1 hu2 ⟨z, hz, hEq⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h1 : σ_tiny z = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn z)) := by
      dsimp only [σ_tiny]; rw [if_pos (le_of_lt hz)]
    rw [← h1] at hEq
    have hzu := hσ_inj (mem_closedBall_zero_iff.mpr (by linarith [hδσ_pos]))
      (mem_closedBall_zero_iff.mpr (by linarith [hδσ_pos])) hEq
    rw [hzu] at hz; linarith

end GL2PosPathAndTinyPuncture

#print axioms childBWire_exists_tiny_stereo_puncture

end Poincare4DModern.Core
