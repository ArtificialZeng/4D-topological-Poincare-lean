import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Cap7GenPos4D
import Submission.P4D.Poincare4DModern.Core.OAI_A9_IntrinsicStageGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 4A1: Smooth Inverse `turnBridge_A9`, Pinched Lift & Inverse Torus Chart

Pure Euclidean circle/torus bridge primitives for the OAI-to-`SmoothModelSurfaceStage4D` functor:
1. **`p1bStep3_turnBridgeInv`**: global `C^∞` strictly increasing 1-periodic inverse of `turnBridge_A9`.
2. **`p1bStep3_pinchTurn` & `p1bStep3_pinchBridgeLift`**: smooth 1-periodic lift `H_lam` of
   `oaiCircleBridge_A9⁻¹ ∘ circlePinchMap lam` (`ContDiff ℝ ∞`, `0 < deriv`, `H(t+1) = H(t) + 1`).
3. **`p1bStep3_oaiTorusPinchedMap`**: maps `torusThickOpenDom ⊆ Euc4` into `twoTorus × ℂ`,
   matching `(diskInTorus z, ρ • v)` verbatim on `torusPuncturedBdry`, with smoothness,
   injectivity on `modelPuncturedTorus4D`, and bijective derivative on `torusThickOpenDom`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Smooth Periodic Inverse of `turnBridge_A9` & Pinched Circle Lift -/

section PinchBridgeLift

lemma p1bStep3_norm_torusBaseE0 : ‖torusBaseE0‖ = 1 := by
  have h : ‖torusBaseE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]
  nlinarith [norm_nonneg torusBaseE0]

lemma p1bStep3_norm_torusAntiE0 : ‖torusAntiE0‖ = 1 := by
  have h : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
  nlinarith [norm_nonneg torusAntiE0]

/-- Global bijection `turnBridge_A9 : ℝ ≃ ℝ` (strictly increasing, `deriv ≥ 1/4`, `f(t+1) = f(t)+1`). -/
def p1bStep3_turnBridgeEquiv : ℝ ≃ ℝ :=
  Equiv.ofBijective turnBridge_A9 ⟨turnBridge_A9_strictMono.injective, by
    intro y
    have hcont : Continuous turnBridge_A9 := turnBridge_A9_contDiff.continuous
    have hlo : turnBridge_A9 ((⌊y⌋ : ℤ) - 1 : ℝ) ≤ y := by
      have h := turnBridge_A9_add_int 0 (⌊y⌋ - 1)
      simp only [zero_add, turnBridge_A9_zero, Int.cast_sub, Int.cast_one] at h
      linarith [Int.floor_le y]
    have hhi : y ≤ turnBridge_A9 ((⌊y⌋ : ℤ) + 1 : ℝ) := by
      have h := turnBridge_A9_add_int 0 (⌊y⌋ + 1)
      simp only [zero_add, turnBridge_A9_zero, Int.cast_add, Int.cast_one] at h
      linarith [Int.lt_floor_add_one y]
    have hle : ((⌊y⌋ : ℤ) - 1 : ℝ) ≤ ((⌊y⌋ : ℤ) + 1 : ℝ) := by linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩⟩

/-- Global `C^∞` inverse `turnBridgeInv : ℝ → ℝ` of `turnBridge_A9`. -/
def p1bStep3_turnBridgeInv (y : ℝ) : ℝ := p1bStep3_turnBridgeEquiv.symm y

@[simp] lemma p1bStep3_turnBridge_left (t : ℝ) :
    p1bStep3_turnBridgeInv (turnBridge_A9 t) = t :=
  p1bStep3_turnBridgeEquiv.symm_apply_apply t

@[simp] lemma p1bStep3_turnBridge_right (y : ℝ) :
    turnBridge_A9 (p1bStep3_turnBridgeInv y) = y :=
  p1bStep3_turnBridgeEquiv.apply_symm_apply y

lemma p1bStep3_turnBridgeInv_strictMono : StrictMono p1bStep3_turnBridgeInv := by
  intro a b hab
  by_contra hge; push Not at hge
  have h1 := turnBridge_A9_strictMono.monotone hge
  rw [p1bStep3_turnBridge_right, p1bStep3_turnBridge_right] at h1
  linarith

lemma p1bStep3_turnBridgeInv_add_one (y : ℝ) :
    p1bStep3_turnBridgeInv (y + 1) = p1bStep3_turnBridgeInv y + 1 := by
  apply turnBridge_A9_strictMono.injective
  rw [p1bStep3_turnBridge_right, turnBridge_A9_add_one, p1bStep3_turnBridge_right]

lemma p1bStep3_turnBridgeInv_eq_self_of_quarter_le {y : ℝ} (h1 : 1 / 4 ≤ y) (h2 : y ≤ 3 / 4) :
    p1bStep3_turnBridgeInv y = y := by
  apply turnBridge_A9_strictMono.injective
  rw [p1bStep3_turnBridge_right, turnBridge_A9_eq_self_of_quarter_le h1 h2]

lemma p1bStep3_turnBridgeInv_contDiff_and_deriv :
    ContDiff ℝ ∞ p1bStep3_turnBridgeInv ∧ ∀ y : ℝ, 0 < deriv p1bStep3_turnBridgeInv y := by
  have hopen : ∀ y : ℝ, ContDiffAt ℝ ∞ p1bStep3_turnBridgeInv y ∧ 0 < deriv p1bStep3_turnBridgeInv y := by
    intro y
    let x := p1bStep3_turnBridgeInv y
    have hfx : turnBridge_A9 x = y := p1bStep3_turnBridge_right y
    have hd_pos : 0 < turnBridgeDeriv_A9 x := by linarith [turnBridgeDeriv_A9_ge x]
    have hhd : HasDerivAt turnBridge_A9 (turnBridgeDeriv_A9 x) x := turnBridge_A9_hasDerivAt x
    have hsf : HasStrictFDerivAt turnBridge_A9 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (turnBridgeDeriv_A9 x)) x := by
      have hcd1 : ContDiffAt ℝ 1 turnBridge_A9 x := turnBridge_A9_contDiff.contDiffAt.of_le (by simp)
      have hsf1 := hcd1.hasStrictFDerivAt_fderiv (by simp)
      have heq : fderiv ℝ turnBridge_A9 x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (turnBridgeDeriv_A9 x) := by
        ext; simp [hhd.hasFDerivAt.fderiv]
      rwa [heq] at hsf1
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (turnBridgeDeriv_A9 x))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (turnBridgeDeriv_A9 x)⁻¹)
      (fun t => by simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]; field_simp [hd_pos.ne'])
      (fun t => by simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]; field_simp [hd_pos.ne'])
    have hsf' : HasStrictFDerivAt turnBridge_A9 (f' : ℝ →L[ℝ] ℝ) x := hsf
    let ph := hsf'.toOpenPartialHomeomorph turnBridge_A9
    have hx_src : x ∈ ph.source := hsf'.mem_toOpenPartialHomeomorph_source
    have hy_tgt : y ∈ ph.target := hfx ▸ ph.mapsTo hx_src
    have hcd_at : ContDiffAt ℝ ∞ turnBridge_A9 x := turnBridge_A9_contDiff.contDiffAt
    have hloc_cd : ContDiffAt ℝ ∞ ph.symm y :=
      hfx ▸ hcd_at.to_localInverse hsf'.hasFDerivAt (by simp)
    have hev : p1bStep3_turnBridgeInv =ᶠ[𝓝 y] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hy_tgt] with z hz
      apply turnBridge_A9_strictMono.injective
      rw [p1bStep3_turnBridge_right]
      exact (ph.right_inv hz).symm
    have hinv_cd : ContDiffAt ℝ ∞ p1bStep3_turnBridgeInv y := hloc_cd.congr_of_eventuallyEq hev
    have hinv_diff : DifferentiableAt ℝ p1bStep3_turnBridgeInv y := hinv_cd.differentiableAt (by simp)
    have h1 : HasDerivAt (p1bStep3_turnBridgeInv ∘ turnBridge_A9) 1 x :=
      (hasDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall p1bStep3_turnBridge_left)
    have h2 : HasDerivAt (p1bStep3_turnBridgeInv ∘ turnBridge_A9)
        (deriv p1bStep3_turnBridgeInv y * turnBridgeDeriv_A9 x) x := by
      have hd_y : HasDerivAt p1bStep3_turnBridgeInv (deriv p1bStep3_turnBridgeInv y) (turnBridge_A9 x) := by
        rw [hfx]; exact hinv_diff.hasDerivAt
      exact hd_y.comp x hhd
    have hprod : deriv p1bStep3_turnBridgeInv y * turnBridgeDeriv_A9 x = 1 :=
      h2.unique h1
    have hder_pos : 0 < deriv p1bStep3_turnBridgeInv y := by
      rw [eq_inv_of_mul_eq_one_left hprod]; exact inv_pos.mpr hd_pos
    exact ⟨hinv_cd, hder_pos⟩
  exact ⟨contDiff_iff_contDiffAt.mpr fun y => (hopen y).1, fun y => (hopen y).2⟩

lemma p1bStep3_turnBridgeInv_contDiff : ContDiff ℝ ∞ p1bStep3_turnBridgeInv :=
  p1bStep3_turnBridgeInv_contDiff_and_deriv.1

lemma p1bStep3_turnBridgeInv_deriv_pos (y : ℝ) : 0 < deriv p1bStep3_turnBridgeInv y :=
  p1bStep3_turnBridgeInv_contDiff_and_deriv.2 y

/-- Smooth 1-periodic lift of `circlePinchMap lam` on `ℝ` (`t ↦ angle / (2π)`). -/
def p1bStep3_pinchTurn (lam t : ℝ) : ℝ :=
  (⌊t⌋ : ℝ) + 1 / 2 + circlePinchAngle lam (2 * Real.pi * (t - (⌊t⌋ : ℝ) - 1 / 2)) / (2 * Real.pi)

lemma p1bStep3_pinchTurn_add_one (lam t : ℝ) :
    p1bStep3_pinchTurn lam (t + 1) = p1bStep3_pinchTurn lam t + 1 := by
  unfold p1bStep3_pinchTurn
  rw [Int.floor_add_one]
  push_cast
  have hsub : t + 1 - ((⌊t⌋ : ℝ) + 1) - 1 / 2 = t - (⌊t⌋ : ℝ) - 1 / 2 := by ring
  rw [hsub]; ring

lemma p1bStep3_pinchTurn_eq_id_near_int (lam : ℝ) {t : ℝ} {k : ℤ} (h : |t - (k : ℝ)| < 1 / 4) :
    p1bStep3_pinchTurn lam t = t := by
  have hpi := Real.two_le_pi
  have hfloor : (⌊t⌋ : ℤ) = k ∨ (⌊t⌋ : ℤ) = k - 1 := by
    have hab := abs_lt.mp h
    by_cases hge : (k : ℝ) ≤ t
    · left; exact Int.floor_eq_iff.mpr ⟨hge, by linarith⟩
    · right; push Not at hge; exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hge34 : 3 / 4 ≤ |2 * Real.pi * (t - (⌊t⌋ : ℝ) - 1 / 2)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hab := abs_lt.mp h
    rcases hfloor with hf | hf
    · rw [hf]
      have hneg : t - (k : ℝ) - 1 / 2 ≤ -(1 / 4) := by linarith
      rw [abs_of_nonpos (by linarith)]; nlinarith
    · rw [hf]; push_cast
      have hpos : 1 / 4 ≤ t - ((k : ℝ) - 1) - 1 / 2 := by linarith
      rw [abs_of_nonneg (by linarith)]; nlinarith
  unfold p1bStep3_pinchTurn
  rw [circlePinchAngle_eq_self hge34, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) * Real.pi ≠ 0)]
  ring

lemma p1bStep3_pinchTurn_contDiff_and_deriv {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ContDiff ℝ ∞ (p1bStep3_pinchTurn lam) ∧ ∀ t : ℝ, 0 < deriv (p1bStep3_pinchTurn lam) t := by
  have hpt : ∀ t : ℝ, ContDiffAt ℝ ∞ (p1bStep3_pinchTurn lam) t ∧ 0 < deriv (p1bStep3_pinchTurn lam) t := by
    intro t
    by_cases hint : |t - (round t : ℝ)| < 1 / 4
    · have hopen : IsOpen {s : ℝ | |s - (round t : ℝ)| < 1 / 4} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      have hev : p1bStep3_pinchTurn lam =ᶠ[𝓝 t] id :=
        Filter.eventually_of_mem (hopen.mem_nhds hint) fun s hs => p1bStep3_pinchTurn_eq_id_near_int lam hs
      exact ⟨contDiffAt_id.congr_of_eventuallyEq hev, by rw [hev.deriv_eq, deriv_id]; norm_num⟩
    · push Not at hint
      have hlt_floor : (⌊t⌋ : ℝ) < t ∧ t < (⌊t⌋ : ℝ) + 1 := by
        refine ⟨lt_of_le_of_ne (Int.floor_le t) ?_, Int.lt_floor_add_one t⟩
        intro heq
        have hround : round t = ⌊t⌋ := by
          have : round ((⌊t⌋ : ℤ) : ℝ) = ⌊t⌋ := round_intCast ⌊t⌋
          rwa [heq] at this
        rw [hround, heq, sub_self, abs_zero] at hint; linarith
      let k : ℤ := ⌊t⌋
      let g : ℝ → ℝ := fun s => (k : ℝ) + 1 / 2 + circlePinchAngle lam (2 * Real.pi * (s - (k : ℝ) - 1 / 2)) / (2 * Real.pi)
      have hev : p1bStep3_pinchTurn lam =ᶠ[𝓝 t] g := by
        filter_upwards [(isOpen_Ioo (a := (k : ℝ)) (b := (k : ℝ) + 1)).mem_nhds hlt_floor] with s hs
        have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
        simp only [p1bStep3_pinchTurn, g, hfl]
      have harg_cd : ContDiff ℝ ∞ (fun s : ℝ => 2 * Real.pi * (s - (k : ℝ) - 1 / 2)) :=
        contDiff_const.mul ((contDiff_id.sub contDiff_const).sub contDiff_const)
      have hg_cd : ContDiff ℝ ∞ g :=
        contDiff_const.add (((contDiff_circlePinchAngle.comp (contDiff_const.prodMk harg_cd)).div_const (2 * Real.pi)))
      have hg_hd : HasDerivAt g (1 + (1 - lam) * circlePinchDeltaDeriv (2 * Real.pi * (t - (k : ℝ) - 1 / 2))) t := by
        have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * (s - (k : ℝ) - 1 / 2)) (2 * Real.pi) t := by
          have := ((hasDerivAt_id t).sub_const ((k : ℝ))).sub_const (1 / 2 : ℝ)
          simpa using this.const_mul (2 * Real.pi)
        have h2 := (hasDerivAt_circlePinchAngle lam (2 * Real.pi * (t - (k : ℝ) - 1 / 2))).comp t h1
        have h3 := (h2.div_const (2 * Real.pi)).const_add ((k : ℝ) + 1 / 2)
        have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
        simpa [g, mul_div_cancel_right₀ _ hpi] using h3
      refine ⟨hg_cd.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.deriv_eq, hg_hd.deriv]
      exact lt_of_lt_of_le hlam0 (circlePinchAngle_deriv_ge hlam1 _)
  exact ⟨contDiff_iff_contDiffAt.mpr fun t => (hpt t).1, fun t => (hpt t).2⟩

/-- `p1bStep3_pinchTurn lam` lifts `circlePinchMap lam` on `S¹`! -/
lemma p1bStep3_pinchTurn_circleParam (lam t : ℝ) :
    (unitCircleEquivBoundaryS1_A9 (circleParam (p1bStep3_pinchTurn lam t))).1 =
      circlePinchMap lam (unitCircleEquivBoundaryS1_A9 (circleParam t)).1 := by
  let k : ℤ := ⌊t⌋
  let s : ℝ := 2 * Real.pi * (t - (k : ℝ) - 1 / 2)
  have hre_im : (unitCircleEquivBoundaryS1_A9 (circleParam t)).1 =
      WithLp.toLp 2 ![-Real.cos s, -Real.sin s] := by
    have ht_eq : 2 * Real.pi * t = s + Real.pi + (k : ℝ) * (2 * Real.pi) := by dsimp [s]; ring
    ext i; fin_cases i
    · change (circleParam t).val.re = -Real.cos s
      rw [circleParam_val, Complex.exp_ofReal_mul_I_re, ht_eq, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    · change (circleParam t).val.im = -Real.sin s
      rw [circleParam_val, Complex.exp_ofReal_mul_I_im, ht_eq, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
  have hpt_eq : (unitCircleEquivBoundaryS1_A9 (circleParam (p1bStep3_pinchTurn lam t))).1 =
      WithLp.toLp 2 ![-Real.cos (circlePinchAngle lam s), -Real.sin (circlePinchAngle lam s)] := by
    have harg : 2 * Real.pi * p1bStep3_pinchTurn lam t =
        circlePinchAngle lam s + Real.pi + (k : ℝ) * (2 * Real.pi) := by
      unfold p1bStep3_pinchTurn; dsimp only [k, s]
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      field_simp [hpi]; ring
    ext i; fin_cases i
    · change (circleParam (p1bStep3_pinchTurn lam t)).val.re = -Real.cos (circlePinchAngle lam s)
      rw [circleParam_val, Complex.exp_ofReal_mul_I_re, harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    · change (circleParam (p1bStep3_pinchTurn lam t)).val.im = -Real.sin (circlePinchAngle lam s)
      rw [circleParam_val, Complex.exp_ofReal_mul_I_im, harg, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
  rw [hpt_eq, hre_im]
  have hnorm : ‖(WithLp.toLp 2 ![-Real.cos s, -Real.sin s] : Euc 2)‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![-Real.cos s, -Real.sin s] : Euc 2)‖ ^ 2 = 1 := by
      rw [euc2_norm_sq_expand]; simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.cos s, -Real.sin s] : Euc 2)]
  have hs_lo : -Real.pi ≤ s := by
    have h1 : (k : ℝ) ≤ t := Int.floor_le t
    have hpi : 0 < Real.pi := Real.pi_pos
    change -Real.pi ≤ 2 * Real.pi * (t - (k : ℝ) - 1 / 2); nlinarith
  have hs_hi : s < Real.pi := by
    have h2 : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
    have hpi : 0 < Real.pi := Real.pi_pos
    change 2 * Real.pi * (t - (k : ℝ) - 1 / 2) < Real.pi; nlinarith
  by_cases hact : -Real.cos s < 0 ∧ |-Real.sin s| < 7 / 8
  · have hcos_pos : 0 < Real.cos s := by linarith [hact.1]
    have hs_Ioo : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor
      · by_contra hle; push Not at hle
        have hnc : Real.cos (-s) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        rw [Real.cos_neg] at hnc; linarith
      · by_contra hle; push Not at hle
        have hnc : Real.cos s ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith)
        linarith
    unfold circlePinchMap
    have hcond : (WithLp.toLp 2 ![-Real.cos s, -Real.sin s] : Euc 2) 0 < 0 ∧
        |(WithLp.toLp 2 ![-Real.cos s, -Real.sin s] : Euc 2) 1| < (7 / 8 : ℝ) * ‖(WithLp.toLp 2 ![-Real.cos s, -Real.sin s] : Euc 2)‖ := by
      simpa [hnorm] using hact
    rw [ite_eq_left hcond, hnorm, one_smul]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, div_one, neg_neg,
      Real.arcsin_sin hs_Ioo.1.le hs_Ioo.2.le]
  · have hs_ge : 3 / 4 ≤ |s| := by
      by_contra hlt; push Not at hlt
      have hpi := Real.two_le_pi
      have hs_half : |s| < Real.pi / 2 := by linarith
      have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo (abs_lt.mp hs_half)
      have hsin : |-Real.sin s| < 7 / 8 := by
        rw [abs_neg]; exact lt_of_le_of_lt Real.abs_sin_le_abs (by linarith)
      exact hact ⟨by linarith, hsin⟩
    rw [circlePinchAngle_eq_self hs_ge]
    unfold circlePinchMap
    rw [ite_eq_right]
    intro hc; exact hact (by simpa [hnorm] using hc)

/-- Smooth 1-periodic circle-diffeo lift `H_lam` of `oaiCircleBridge_A9⁻¹ ∘ circlePinchMap lam`! -/
def p1bStep3_pinchBridgeLift (lam t : ℝ) : ℝ :=
  p1bStep3_turnBridgeInv (p1bStep3_pinchTurn lam t) - 1 / 2

lemma p1bStep3_pinchBridgeLift_props {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ContDiff ℝ ∞ (p1bStep3_pinchBridgeLift lam) ∧
    (∀ t : ℝ, 0 < deriv (p1bStep3_pinchBridgeLift lam) t) ∧
    (∀ t : ℝ, p1bStep3_pinchBridgeLift lam (t + 1) = p1bStep3_pinchBridgeLift lam t + 1) := by
  have hpt := p1bStep3_pinchTurn_contDiff_and_deriv hlam0 hlam1
  refine ⟨(p1bStep3_turnBridgeInv_contDiff.comp hpt.1).sub contDiff_const, fun t => ?_, fun t => ?_⟩
  · have hd1 : DifferentiableAt ℝ p1bStep3_turnBridgeInv (p1bStep3_pinchTurn lam t) :=
      p1bStep3_turnBridgeInv_contDiff.differentiable (by simp) _
    have hd2 : DifferentiableAt ℝ (p1bStep3_pinchTurn lam) t := hpt.1.differentiable (by simp) t
    have hcomp : HasDerivAt (p1bStep3_pinchBridgeLift lam)
        (deriv p1bStep3_turnBridgeInv (p1bStep3_pinchTurn lam t) * deriv (p1bStep3_pinchTurn lam) t) t := by
      have hc := hd1.hasDerivAt.comp t hd2.hasDerivAt
      exact hc.sub_const (1 / 2 : ℝ)
    rw [hcomp.deriv]
    exact mul_pos (p1bStep3_turnBridgeInv_deriv_pos _) (hpt.2 t)
  · unfold p1bStep3_pinchBridgeLift
    rw [p1bStep3_pinchTurn_add_one, p1bStep3_turnBridgeInv_add_one]; ring

private lemma p1bStep3_circlePinchMap_norm {lam : ℝ} {u : Euc 2} (hu : ‖u‖ = 1) :
    ‖circlePinchMap lam u‖ = 1 := by
  unfold circlePinchMap
  split_ifs
  · rw [hu, one_smul]
    set a := circlePinchAngle lam (Real.arcsin (-(u 1 / 1)))
    have hsq : ‖(WithLp.toLp 2 ![-Real.cos a, -Real.sin a] : Euc 2)‖ ^ 2 = 1 := by
      rw [euc2_norm_sq_expand]; simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.cos a, -Real.sin a] : Euc 2)]
  · exact hu

/-- Exact circle map `oaiCircleBridge_A9⁻¹ ∘ circlePinchMap lam` on `unitCircle`! -/
def p1bStep3_pinchBridgeCircle (lam : ℝ) (u : unitCircle) : unitCircle :=
  (Equiv.ofBijective oaiCircleBridge_A9 oaiCircleBridge_A9_bijective).symm
    (unitCircleEquivBoundaryS1_A9.symm ⟨circlePinchMap lam (unitCircleEquivBoundaryS1_A9 u).1,
      mem_sphere_zero_iff_norm.mpr (p1bStep3_circlePinchMap_norm
        (mem_sphere_zero_iff_norm.mp (unitCircleEquivBoundaryS1_A9 u).2))⟩)

@[simp] lemma p1bStep3_oaiCircleBridge_apply_pinchBridge (lam : ℝ) (u : unitCircle) :
    oaiCircleBridge_A9 (p1bStep3_pinchBridgeCircle lam u) =
      unitCircleEquivBoundaryS1_A9.symm ⟨circlePinchMap lam (unitCircleEquivBoundaryS1_A9 u).1,
        mem_sphere_zero_iff_norm.mpr (p1bStep3_circlePinchMap_norm
          (mem_sphere_zero_iff_norm.mp (unitCircleEquivBoundaryS1_A9 u).2))⟩ :=
  Equiv.ofBijective_apply_symm_apply oaiCircleBridge_A9 oaiCircleBridge_A9_bijective _

lemma p1bStep3_pinchBridgeCircle_circleParam (lam t : ℝ) :
    p1bStep3_pinchBridgeCircle lam (circleParam t) = circleParam (p1bStep3_pinchBridgeLift lam t) := by
  apply oaiCircleBridge_A9_bijective.1
  rw [p1bStep3_oaiCircleBridge_apply_pinchBridge]
  apply unitCircleEquivBoundaryS1_A9.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [oaiCircleBridge_A9_circleParam]
  have h1 : turnBridge_A9 (p1bStep3_pinchBridgeLift lam t + 1 / 2) = p1bStep3_pinchTurn lam t := by
    unfold p1bStep3_pinchBridgeLift; rw [sub_add_cancel, p1bStep3_turnBridge_right]
  rw [h1]
  exact (p1bStep3_pinchTurn_circleParam lam t).symm

lemma p1bStep3_pinchBridgeCircle_injective {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Function.Injective (p1bStep3_pinchBridgeCircle lam) := by
  intro u₁ u₂ hEq
  have h1 := congrArg (fun u => (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 u)).1) hEq
  simp only [p1bStep3_oaiCircleBridge_apply_pinchBridge, Homeomorph.apply_symm_apply] at h1
  have hinj := circlePinchMap_injOn_sphere hlam0 hlam1
    (mem_sphere_zero_iff_norm.mp (unitCircleEquivBoundaryS1_A9 u₁).2)
    (mem_sphere_zero_iff_norm.mp (unitCircleEquivBoundaryS1_A9 u₂).2) h1
  exact unitCircleEquivBoundaryS1_A9.injective (Subtype.ext hinj)

end PinchBridgeLift

/-! ## Section 2 — Pinched Inverse Torus Chart (`p1bStep3_oaiTorusPinchedMap`) -/

section PinchedTorusChart

/-- Maps `torusThickOpenDom ⊆ Euc4` into `twoTorus × ℂ` via `torusThickInv`,
`circlePinchMap lam`, `oaiCircleBridge_A9⁻¹`, and `ρ • euc2ToComplex_A9 v`! -/
def p1bStep3_oaiTorusPinchedMap (lam ρ : ℝ) (z : Euc4) : twoTorus × ℂ :=
  let θ := torusThickInvTheta z
  let φ := torusThickInvPhi z
  let v := torusThickInvV z
  let toU : Euc 2 → unitCircle := fun u =>
    if h : ‖u‖ = 1 then
      p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨u, mem_sphere_zero_iff_norm.mpr h⟩)
    else 1
  ((toU θ, toU φ), ρ • euc2ToComplex_A9 v)

lemma p1bStep3_oaiTorusPinchedMap_torusThickMap {lam ρ : ℝ} {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    p1bStep3_oaiTorusPinchedMap lam ρ (torusThickMap θ φ v) =
      ((p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩),
        p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩)),
       ρ • euc2ToComplex_A9 v) := by
  obtain ⟨h1, h2, h3⟩ := torusThickInv_leftInverse hθ hφ hv
  unfold p1bStep3_oaiTorusPinchedMap
  simp only [h1, h2, h3, hθ, hφ, ↓reduceDIte]

lemma p1bStep3_oaiTorusPinchedMap_injOn {lam ρ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hρ0 : 0 < ρ) :
    Set.InjOn (p1bStep3_oaiTorusPinchedMap lam ρ) modelPuncturedTorus4D := by
  rintro _ ⟨⟨⟨θ₁, φ₁⟩, v₁⟩, _, rfl⟩ _ ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, _, rfl⟩ hEq
  have hθ1 : ‖θ₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ₁.2
  have hφ1 : ‖φ₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ₁.2
  have hv1 : ‖v₁.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₁.2
  have hθ2 : ‖θ₂.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ₂.2
  have hφ2 : ‖φ₂.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ₂.2
  have hv2 : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
  rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ1 hφ1 hv1,
    p1bStep3_oaiTorusPinchedMap_torusThickMap hθ2 hφ2 hv2] at hEq
  have hθ_eq : θ₁ = θ₂ := unitCircleEquivBoundaryS1_A9.symm.injective
    (p1bStep3_pinchBridgeCircle_injective hlam0 hlam1 (congrArg (fun p : twoTorus × ℂ => p.1.1) hEq))
  have hφ_eq : φ₁ = φ₂ := unitCircleEquivBoundaryS1_A9.symm.injective
    (p1bStep3_pinchBridgeCircle_injective hlam0 hlam1 (congrArg (fun p : twoTorus × ℂ => p.1.2) hEq))
  have hv_eq : v₁ = v₂ := Subtype.ext (euc2ToComplex_A9.injective
    (smul_right_injective ℂ hρ0.ne' (congrArg Prod.snd hEq)))
  rw [hθ_eq, hφ_eq, hv_eq]

lemma p1bStep3_oaiTorusPinchedMap_mem_puncturedTorus {lam ρ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {q : BoundaryS1 × BoundaryS1} (hq : q ∈ torusPunctured2D) (v : ClosedD2) :
    (p1bStep3_oaiTorusPinchedMap lam ρ (torusThickMap q.1.1 q.2.1 v.1)).1 ∈ puncturedTorus := by
  have hθ : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
  have hφ : ‖q.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.2
  have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ hφ hv, oaiTorusBridge_A9_mem_puncturedTorus_iff]
  dsimp only [oaiTorusBridge_A9]
  simp only [p1bStep3_oaiCircleBridge_apply_pinchBridge, Homeomorph.apply_symm_apply]
  change (1 / 16 : ℝ) ≤ ‖circlePinchMap lam q.1.1 - torusBaseE0‖ ^ 2 + ‖circlePinchMap lam q.2.1 - torusBaseE0‖ ^ 2
  have hp1 := circlePinchMap_preserves_punctured_dist hlam0 hlam1 hθ
  have hp2 := circlePinchMap_preserves_punctured_dist hlam0 hlam1 hφ
  have hq' : (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 := hq
  by_cases h1 : 0 ≤ q.1.1 0
  · by_cases h2 : 0 ≤ q.2.1 0
    · rw [hp1.1 h1, hp2.1 h2]; exact hq'
    · linarith [hp2.2 (lt_of_not_ge h2), sq_nonneg ‖circlePinchMap lam q.1.1 - torusBaseE0‖]
  · linarith [hp1.2 (lt_of_not_ge h1), sq_nonneg ‖circlePinchMap lam q.2.1 - torusBaseE0‖]

/-- At the puncture seam `torusPuncturedBdry`, `circlePinchMap lam = id`, so
`p1bStep3_oaiTorusPinchedMap` lands VERBATIM on `(diskInTorus z, ρ • euc2ToComplex_A9 v)`! -/
lemma p1bStep3_oaiTorusPinchedMap_seam (lam ρ : ℝ) {u v : Euc 2} (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) :
    let q : Euc 2 := (1 / 4 : ℝ) • u
    have hq : ‖q‖ < 1 := by
      dsimp only [q]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), hu]; norm_num
    let sp := chordPairA3 q hq
    p1bStep3_oaiTorusPinchedMap lam ρ (torusThickMap sp.1.1 sp.2.1 v) =
      (diskInTorus (euc2ToComplex_A9 u), ρ • euc2ToComplex_A9 v) := by
  intro q hq sp
  have hθ : ‖sp.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp sp.1.2
  have hφ : ‖sp.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp sp.2.2
  rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ hφ hv]
  have hsp_bdy : sp ∈ torusPuncturedBdry := by
    have hq0 : |q 0| ≤ 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq; linarith
    have hq1 : |q 1| ≤ 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq; linarith
    change ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 = 1 / 16
    rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
    have hqn : (q 0) ^ 2 + (q 1) ^ 2 = ‖q‖ ^ 2 := (euc2_norm_sq_expand q).symm
    rw [hqn]; dsimp only [q]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), hu]; norm_num
  have hpinch := circlePinchMap_eq_id_of_torusPuncturedBdry (lam := lam) hsp_bdy
  have hbr := oaiTorusBridge_A9_diskInTorus (z := euc2ToComplex_A9 u) (by rw [LinearIsometryEquiv.norm_map, hu]; norm_num)
  have hq_eq : (1 / 4 : ℝ) • euc2ToComplex_A9.symm (euc2ToComplex_A9 u) = q := by
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hbr' : oaiTorusBridge_A9 (diskInTorus (euc2ToComplex_A9 u)) = sp := by
    convert hbr using 1; simp only [sp, hq_eq]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · apply oaiCircleBridge_A9_bijective.1
    rw [p1bStep3_oaiCircleBridge_apply_pinchBridge]
    apply unitCircleEquivBoundaryS1_A9.injective
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    apply Subtype.ext; dsimp only; rw [hpinch.1]
    exact (congrArg (fun x : BoundaryS1 × BoundaryS1 => x.1.1) hbr').symm
  · apply oaiCircleBridge_A9_bijective.1
    rw [p1bStep3_oaiCircleBridge_apply_pinchBridge]
    apply unitCircleEquivBoundaryS1_A9.injective
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    apply Subtype.ext; dsimp only; rw [hpinch.2]
    exact (congrArg (fun x : BoundaryS1 × BoundaryS1 => x.2.1) hbr').symm

end PinchedTorusChart

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_pinchBridgeLift_props
#print axioms Poincare4DModern.Core.p1bStep3_oaiTorusPinchedMap_injOn
#print axioms Poincare4DModern.Core.p1bStep3_oaiTorusPinchedMap_mem_puncturedTorus
#print axioms Poincare4DModern.Core.p1bStep3_oaiTorusPinchedMap_seam
