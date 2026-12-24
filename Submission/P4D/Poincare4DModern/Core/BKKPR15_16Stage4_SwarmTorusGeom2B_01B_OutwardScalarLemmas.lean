import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_01A_Obstruction6Audit

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Geom2B — Module 01B: Outward A-Meridian Scalar Profiles, Smoothness, Injectivity & Determinant
(`BKKPR15_16Stage4_SwarmTorusGeom2B_01B_OutwardScalarLemmas`)

Provides the explicit `C^∞` outward-bending radial profile `(outA_R1, outA_R2)` and 4D map
`swarmOutwardMeridianAExt` together with smoothness, exact boundary agreement with
`swarmMeridianAExt`, exact `(R₁, R₂)` norms, the strict outward-bend inequality
`(R₁ - 1)² + (R₂ - 1)² > 2 / 64²` on `‖p.1‖ < 1`, global handle injectivity, and strict
positivity of the radial-normal Jacobian determinant (`outA_det_pos`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section OutwardScalarProfiles

/-- Smooth cutoff transitioning from `0` on `(-∞, 1/2]` to `1` on `[11/16, ∞)`. -/
def outA_tauS (r : ℝ) : ℝ :=
  Real.smoothTransition ((r - 1 / 2) / (3 / 16))

/-- Radial scaling profile `s(r)`: `s(r) = r` for `r ≤ 1/2`, strictly increasing on `[0, 11/16]`,
and `s(r) = 1` for `r ≥ 11/16`. -/
def outA_s (r : ℝ) : ℝ :=
  r + outA_tauS r * (1 - r)

/-- Smooth quotient `s(r) / r` extended by `1` on `(-∞, 1/2]`. -/
def outA_sHat (r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then 1 else outA_s r / r

/-- Polar radius `ρ(r)` around `(1, 1)` in `(R₁, R₂)`-space: constant `1/8` on `r ≤ 5/8`,
strictly decreasing on `[5/8, ∞)`, and `ρ(1) = √2 / 64`. -/
def outA_rho (r : ℝ) : ℝ :=
  1 / 8 - (1 / 8 - Real.sqrt 2 / 64) * (expNegInvGlue (r - 5 / 8) / expNegInvGlue (3 / 8))

/-- Polar angle `θ(r)` around `(1, 1)` in `(R₁, R₂)`-space: constant `3π/4` on `r ≤ 11/16`,
smoothly rotating down to `π/4` on `r ≥ 15/16`. -/
def outA_theta (r : ℝ) : ℝ :=
  3 * Real.pi / 4 - (Real.pi / 2) * Real.smoothTransition ((r - 11 / 16) / (1 / 4))

def outA_R1 (r β : ℝ) : ℝ :=
  outA_s r * (1 + outA_rho r * Real.cos (outA_theta r - β))

def outA_R2 (r β : ℝ) : ℝ :=
  1 + outA_rho r * Real.sin (outA_theta r - β)

/-- Explicit `C^∞` outward-bending A-meridian framing map on `Euc4`. -/
def swarmOutwardMeridianAExt (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  let r := ‖u‖
  let β := w 1 / 8
  euc2ProdToEuc4
    ((outA_sHat r * (1 + outA_rho r * Real.cos (outA_theta r - β))) • swarmDiskShift2D (-u),
     outA_R2 r β • rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0)

lemma contDiff_outA_tauS : ContDiff ℝ ∞ outA_tauS :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma outA_tauS_zero {r : ℝ} (hr : r ≤ 1 / 2) : outA_tauS r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

lemma outA_tauS_one {r : ℝ} (hr : 11 / 16 ≤ r) : outA_tauS r = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith)

lemma outA_tauS_bounds (r : ℝ) : 0 ≤ outA_tauS r ∧ outA_tauS r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma outA_tauS_lt_one {r : ℝ} (hr : r < 11 / 16) : outA_tauS r < 1 := by
  unfold outA_tauS Real.smoothTransition
  have hlt : (r - 1 / 2) / (3 / 16 : ℝ) < 1 := (div_lt_one (by norm_num)).mpr (by linarith)
  have hpos : 0 < expNegInvGlue (1 - (r - 1 / 2) / (3 / 16 : ℝ)) :=
    expNegInvGlue.pos_of_pos (by linarith)
  have hnn : 0 ≤ expNegInvGlue ((r - 1 / 2) / (3 / 16 : ℝ)) := expNegInvGlue.nonneg _
  rw [div_lt_one (by linarith)]
  linarith

lemma deriv_outA_tauS_nonneg (r : ℝ) : 0 ≤ deriv outA_tauS r :=
  (show Monotone outA_tauS from fun _ _ h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))).deriv_nonneg

lemma contDiff_outA_s : ContDiff ℝ ∞ outA_s :=
  contDiff_id.add (contDiff_outA_tauS.mul (contDiff_const.sub contDiff_id))

lemma outA_s_eq_id {r : ℝ} (hr : r ≤ 1 / 2) : outA_s r = r := by
  simp [outA_s, outA_tauS_zero hr]

lemma outA_s_eq_one {r : ℝ} (hr : 11 / 16 ≤ r) : outA_s r = 1 := by
  simp [outA_s, outA_tauS_one hr]

lemma outA_s_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ outA_s r ∧ outA_s r ≤ 1 := by
  obtain ⟨h0, h1⟩ := outA_tauS_bounds r
  unfold outA_s
  constructor <;> nlinarith

lemma outA_s_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : 0 < outA_s r := by
  obtain ⟨h0, _⟩ := outA_tauS_bounds r
  unfold outA_s; nlinarith

lemma deriv_outA_s_pos {r : ℝ} (hr : r < 11 / 16) : 0 < deriv outA_s r := by
  have hd1 : HasDerivAt outA_tauS (deriv outA_tauS r) r :=
    (contDiff_outA_tauS.differentiable (by simp) r).hasDerivAt
  have hd : HasDerivAt outA_s (1 + (deriv outA_tauS r * (1 - r) + outA_tauS r * (0 - 1))) r :=
    (hasDerivAt_id r).add (hd1.mul ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)))
  rw [hd.deriv]
  have hlt := outA_tauS_lt_one hr
  have hnn := deriv_outA_tauS_nonneg r
  nlinarith

lemma outA_sHat_eq_one {r : ℝ} (hr : r ≤ 1 / 2) : outA_sHat r = 1 := by
  simp only [outA_sHat, hr, ↓reduceIte]

lemma outA_sHat_mul (r : ℝ) : outA_sHat r * r = outA_s r := by
  unfold outA_sHat
  split_ifs with h
  · rw [one_mul, outA_s_eq_id h]
  · exact div_mul_cancel₀ _ (by linarith)

lemma contDiff_outA_sHat : ContDiff ℝ ∞ outA_sHat := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r < 1 / 2
  · have hev : outA_sHat =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with t ht
      exact outA_sHat_eq_one ht.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hr
    have hev : outA_sHat =ᶠ[𝓝 r] fun t => outA_s t / t := by
      filter_upwards [Ioi_mem_nhds (by linarith : (1 / 4 : ℝ) < r)] with t ht
      have ht' : (1 / 4 : ℝ) < t := ht
      unfold outA_sHat
      split_ifs with h
      · rw [outA_s_eq_id h, div_self (by linarith)]
      · rfl
    exact (contDiff_outA_s.contDiffAt.div contDiffAt_id (by change r ≠ 0; linarith)).congr_of_eventuallyEq hev

lemma outA_sqrt2_lt_two : Real.sqrt 2 < 2 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

lemma contDiff_outA_rho : ContDiff ℝ ∞ outA_rho :=
  contDiff_const.sub (contDiff_const.mul ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _))

lemma outA_rho_eq_eighth {r : ℝ} (hr : r ≤ 5 / 8) : outA_rho r = 1 / 8 := by
  unfold outA_rho
  rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_div, mul_zero, sub_zero]

lemma outA_rho_at_one : outA_rho 1 = Real.sqrt 2 / 64 := by
  unfold outA_rho
  have hpos : 0 < expNegInvGlue (3 / 8 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [show (1 : ℝ) - 5 / 8 = 3 / 8 by norm_num, div_self hpos.ne', mul_one]
  ring

private lemma hasDerivAt_expNegInvGlue_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
  have hev : expNegInvGlue =ᶠ[𝓝 x] Real.exp ∘ fun s => -s⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with s hs
    have hs' : 0 < s := hs
    simp [expNegInvGlue, not_le.mpr hs']
  have h1 : HasDerivAt (fun s : ℝ => -s⁻¹) (x⁻¹ ^ 2) x := by
    have h := (hasDerivAt_inv hx.ne').fun_neg
    simpa [neg_neg, inv_pow] using h
  exact ((Real.hasDerivAt_exp (-x⁻¹)).comp x h1).congr_of_eventuallyEq hev

lemma deriv_outA_rho_neg {r : ℝ} (hr : 5 / 8 < r) : deriv outA_rho r < 0 := by
  have h38 : 0 < expNegInvGlue (3 / 8 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  have hdiff : (1 / 8 : ℝ) - Real.sqrt 2 / 64 > 0 := by linarith [outA_sqrt2_lt_two]
  have hd_g : HasDerivAt (expNegInvGlue ∘ fun t : ℝ => t - 5 / 8)
      (Real.exp (-(r - 5 / 8)⁻¹) * (r - 5 / 8)⁻¹ ^ 2) r := by
    have h1 : HasDerivAt (fun t : ℝ => t - 5 / 8) 1 r := by
      simpa using (hasDerivAt_id r).sub_const (5 / 8 : ℝ)
    simpa [mul_one] using (hasDerivAt_expNegInvGlue_pos (by linarith : 0 < r - 5 / 8)).comp r h1
  have hd : HasDerivAt outA_rho
      (-((1 / 8 - Real.sqrt 2 / 64) *
        ((Real.exp (-(r - 5 / 8)⁻¹) * (r - 5 / 8)⁻¹ ^ 2) / expNegInvGlue (3 / 8)))) r := by
    have hsub := ((hd_g.div_const (expNegInvGlue (3 / 8))).const_mul (1 / 8 - Real.sqrt 2 / 64)).const_sub (1 / 8 : ℝ)
    convert hsub using 1
    funext t; simp [outA_rho]
  rw [hd.deriv]
  have hexp : 0 < Real.exp (-(r - 5 / 8)⁻¹) := Real.exp_pos _
  have hsq : 0 < (r - 5 / 8)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (by linarith))
  have hpos : 0 < (1 / 8 - Real.sqrt 2 / 64) *
      ((Real.exp (-(r - 5 / 8)⁻¹) * (r - 5 / 8)⁻¹ ^ 2) / expNegInvGlue (3 / 8)) :=
    mul_pos hdiff (div_pos (mul_pos hexp hsq) h38)
  linarith

lemma deriv_outA_rho_nonpos (r : ℝ) : deriv outA_rho r ≤ 0 := by
  by_cases hr : 5 / 8 < r
  · exact (deriv_outA_rho_neg hr).le
  · push Not at hr
    rcases lt_or_eq_of_le hr with hlt | rfl
    · have hev : outA_rho =ᶠ[𝓝 r] fun _ => (1 / 8 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        exact outA_rho_eq_eighth ht.le
      rw [hev.deriv_eq, deriv_const]
    · have hcont : Continuous (deriv outA_rho) := (contDiff_outA_rho.continuous_deriv (by simp))
      have htend : Tendsto (deriv outA_rho) (𝓝[>] (5 / 8 : ℝ)) (𝓝 (deriv outA_rho (5 / 8))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht => (deriv_outA_rho_neg ht).le)

lemma outA_rho_anti : Antitone outA_rho :=
  antitone_of_deriv_nonpos (contDiff_outA_rho.differentiable (by simp)) deriv_outA_rho_nonpos

lemma outA_rho_strictAntiOn : StrictAntiOn outA_rho (Set.Ici (5 / 8 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) contDiff_outA_rho.continuous.continuousOn fun r hr => ?_
  rw [interior_Ici] at hr
  exact deriv_outA_rho_neg hr

lemma outA_rho_bounds {r : ℝ} (hr1 : r ≤ 1) :
    Real.sqrt 2 / 64 ≤ outA_rho r ∧ outA_rho r ≤ 1 / 8 := by
  refine ⟨outA_rho_at_one ▸ outA_rho_anti hr1, ?_⟩
  by_cases h58 : r ≤ 5 / 8
  · rw [outA_rho_eq_eighth h58]
  · push Not at h58
    exact (outA_rho_eq_eighth (le_refl (5 / 8 : ℝ))) ▸ outA_rho_anti h58.le

lemma outA_rho_gt_at_lt_one {r : ℝ} (hr1 : r < 1) : Real.sqrt 2 / 64 < outA_rho r := by
  rw [← outA_rho_at_one]
  by_cases h58 : r ≤ 5 / 8
  · rw [outA_rho_eq_eighth h58, ← outA_rho_eq_eighth (le_refl (5 / 8 : ℝ))]
    exact outA_rho_strictAntiOn (show (5 / 8 : ℝ) ≤ 5 / 8 by norm_num)
      (show (5 / 8 : ℝ) ≤ 1 by norm_num) (by norm_num)
  · push Not at h58
    exact outA_rho_strictAntiOn h58.le (show (5 / 8 : ℝ) ≤ 1 by norm_num) hr1

lemma contDiff_outA_theta : ContDiff ℝ ∞ outA_theta :=
  contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma outA_theta_eq_3pi4 {r : ℝ} (hr : r ≤ 11 / 16) : outA_theta r = 3 * Real.pi / 4 := by
  unfold outA_theta
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    mul_zero, sub_zero]

lemma outA_theta_eq_pi4 {r : ℝ} (hr : 15 / 16 ≤ r) : outA_theta r = Real.pi / 4 := by
  unfold outA_theta
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith), mul_one]
  ring

lemma outA_theta_bounds (r : ℝ) :
    Real.pi / 4 ≤ outA_theta r ∧ outA_theta r ≤ 3 * Real.pi / 4 := by
  have h0 := Real.smoothTransition.nonneg ((r - 11 / 16) / (1 / 4))
  have h1 := Real.smoothTransition.le_one ((r - 11 / 16) / (1 / 4))
  have hpi := Real.pi_pos
  unfold outA_theta
  constructor <;> nlinarith

lemma outA_sin_theta_sub_pos {r β : ℝ} (hβ : |β| ≤ 1 / 8) :
    0 < Real.sin (outA_theta r - β) := by
  obtain ⟨hlo, hhi⟩ := outA_theta_bounds r
  have hβ' := abs_le.mp hβ
  have hpi := Real.two_le_pi
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma outA_cos_sub_sin_pos {β : ℝ} (hβ : |β| ≤ 1 / 8) :
    (1 / 2 : ℝ) < Real.cos β - Real.sin β := by
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans hβ)).2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := β)
  have hβ2 : β ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hβ, abs_nonneg β]
  linarith

lemma outA_cos_pi4_sub (β : ℝ) :
    Real.sqrt 2 * Real.cos (Real.pi / 4 - β) = Real.cos β + Real.sin β := by
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hsq]; ring

lemma outA_sin_pi4_sub (β : ℝ) :
    Real.sqrt 2 * Real.sin (Real.pi / 4 - β) = Real.cos β - Real.sin β := by
  rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hsq]; ring

lemma outA_cos_3pi4_sub (β : ℝ) :
    Real.sqrt 2 * Real.cos (3 * Real.pi / 4 - β) = -(Real.cos β - Real.sin β) := by
  have h1 : 3 * Real.pi / 4 - β = Real.pi / 2 + (Real.pi / 4 - β) := by ring
  rw [h1, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
    mul_neg, outA_sin_pi4_sub]

lemma outA_cos_3pi4_sub_neg {β : ℝ} (hβ : |β| ≤ 1 / 8) :
    Real.cos (3 * Real.pi / 4 - β) < 0 := by
  have h1 := outA_cos_3pi4_sub β
  have h2 := outA_cos_sub_sin_pos hβ
  have h3 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

lemma contDiff_swarmOutwardMeridianAExt : ContDiff ℝ ∞ swarmOutwardMeridianAExt := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hw0 : ContDiffAt ℝ ∞ (fun q : Euc4 => euc4SndCLM q 0 / 8) z :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8).contDiffAt
  have hw1 : ContDiffAt ℝ ∞ (fun q : Euc4 => euc4SndCLM q 1 / 8) z :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8).contDiffAt
  have hrot_cd : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) =
        fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t] := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact Real.contDiff_cos; exact Real.contDiff_sin
  have hrot : ContDiffAt ℝ ∞ (fun q : Euc4 => rotAngle2D (swarmShiftAngle (euc4SndCLM q 0 / 8)) torusBaseE0) z :=
    (hrot_cd.comp contDiff_swarmShiftAngle).contDiffAt.comp z hw0
  by_cases hu : ‖euc4FstCLM z‖ < 1 / 2
  · let F_in : Euc4 → Euc4 := fun q =>
      euc2ProdToEuc4
        ((1 + (1 / 8 : ℝ) * Real.cos (3 * Real.pi / 4 - euc4SndCLM q 1 / 8)) • (-(euc4FstCLM q)),
         (1 + (1 / 8 : ℝ) * Real.sin (3 * Real.pi / 4 - euc4SndCLM q 1 / 8)) •
           rotAngle2D (swarmShiftAngle (euc4SndCLM q 0 / 8)) torusBaseE0)
    have hev : swarmOutwardMeridianAExt =ᶠ[𝓝 z] F_in := by
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hu] with q hq
      have hq' : ‖euc4FstCLM q‖ < 1 / 2 := hq
      unfold swarmOutwardMeridianAExt outA_R2 F_in
      dsimp only
      rw [outA_sHat_eq_one hq'.le, one_mul, outA_rho_eq_eighth (by linarith),
        outA_theta_eq_3pi4 (by linarith), swarmDiskShift2D_eq_self (by rw [norm_neg]; exact hq'.le)]
    have hFin : ContDiffAt ℝ ∞ F_in z := by
      have hc := Real.contDiff_cos.contDiffAt.comp z ((contDiffAt_const (c := 3 * Real.pi / 4)).sub hw1)
      have hs := Real.contDiff_sin.contDiffAt.comp z ((contDiffAt_const (c := 3 * Real.pi / 4)).sub hw1)
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
        (((contDiffAt_const.add (contDiffAt_const.mul hc)).smul euc4FstCLM.contDiff.neg.contDiffAt).prodMk
         ((contDiffAt_const.add (contDiffAt_const.mul hs)).smul hrot))
    exact hFin.congr_of_eventuallyEq hev
  · push Not at hu
    have hne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hr : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) z :=
      (contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt
    have hsHat := contDiff_outA_sHat.contDiffAt.comp z hr
    have hrho := contDiff_outA_rho.contDiffAt.comp z hr
    have hth := contDiff_outA_theta.contDiffAt.comp z hr
    have hcos := Real.contDiff_cos.contDiffAt.comp z (hth.sub hw1)
    have hsin := Real.contDiff_sin.contDiffAt.comp z (hth.sub hw1)
    have hds := contDiff_swarmDiskShift2D.contDiffAt.comp z euc4FstCLM.contDiff.neg.contDiffAt
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (((hsHat.mul (contDiffAt_const.add (hrho.mul hcos))).smul hds).prodMk
       ((contDiffAt_const.add (hrho.mul hsin)).smul hrot))

/-- Exact boundary agreement with `swarmMeridianAExt` on `attachingRegion` (`‖u‖ = 1`). -/
lemma swarmOutwardMeridianAExt_eq_on_boundary (p : attachingRegion) :
    swarmOutwardMeridianAExt (handleToEuc4 p.1) = swarmMeridianAExt (handleToEuc4 p.1) := by
  have hn : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hsHat1 : outA_sHat 1 = 1 := by
    have := outA_sHat_mul 1
    rwa [mul_one, outA_s_eq_one (by norm_num)] at this
  have hth1 : outA_theta 1 = Real.pi / 4 := outA_theta_eq_pi4 (by norm_num)
  unfold swarmOutwardMeridianAExt swarmMeridianAExt outA_R2
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hn, outA_rho_at_one, hth1, hsHat1, one_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, outA_cos_pi4_sub, outA_sin_pi4_sub]

/-- Exact norms `(R₁, R₂)` of `swarmOutwardMeridianAExt (handleToEuc4 p)`. -/
lemma swarmOutwardMeridianAExt_norms (p : StandardHandle) :
    ‖euc4FstCLM (swarmOutwardMeridianAExt (handleToEuc4 p))‖ = outA_R1 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) ∧
    ‖euc4SndCLM (swarmOutwardMeridianAExt (handleToEuc4 p))‖ = outA_R2 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) := by
  have hr1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  obtain ⟨hρ_lo, hρ_hi⟩ := outA_rho_bounds hr1
  have hρ_pos : 0 < outA_rho ‖(p.1 : Euc 2)‖ := lt_of_lt_of_le (by positivity) hρ_lo
  have hfac1 : 0 < 1 + outA_rho ‖(p.1 : Euc 2)‖ * Real.cos (outA_theta ‖(p.1 : Euc 2)‖ - (p.2 : Euc 2) 1 / 8) := by
    have hc := (abs_le.mp (Real.abs_cos_le_one (outA_theta ‖(p.1 : Euc 2)‖ - (p.2 : Euc 2) 1 / 8))).1
    nlinarith
  have hfac2 : 0 < outA_R2 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) := by
    unfold outA_R2; linarith [mul_pos hρ_pos (outA_sin_theta_sub_pos (r := ‖(p.1 : Euc 2)‖) hw1)]
  have hsHat_nn : 0 ≤ outA_sHat ‖(p.1 : Euc 2)‖ := by
    unfold outA_sHat; split_ifs with h
    · norm_num
    · exact div_nonneg (outA_s_bounds (norm_nonneg _) hr1).1 (by linarith)
  have hrot1 : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  unfold swarmOutwardMeridianAExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  constructor
  · rw [norm_smul, norm_swarmDiskShift2D, norm_neg, Real.norm_of_nonneg (mul_nonneg hsHat_nn hfac1.le),
      mul_assoc, mul_comm (1 + _) _, ← mul_assoc, outA_sHat_mul]; rfl
  · rw [norm_smul, Real.norm_of_nonneg hfac2.le, hrot1, mul_one]

/-- Radial lower bound `(outA_rho r)² ≤ (R₁ - 1)² + (R₂ - 1)²` on `0 ≤ r ≤ 11/16`. -/
private lemma outA_radial_sq_ge_rho_sq {r β : ℝ} (hr0 : 0 ≤ r) (hr11 : r ≤ 11 / 16) (hβ : |β| ≤ 1 / 8) :
    (outA_rho r) ^ 2 ≤ (outA_R1 r β - 1) ^ 2 + (outA_R2 r β - 1) ^ 2 := by
  unfold outA_R1 outA_R2
  rw [outA_theta_eq_3pi4 hr11]
  obtain ⟨hs0, hs1⟩ := outA_s_bounds hr0 (by linarith)
  obtain ⟨hρ_lo, hρ_hi⟩ := outA_rho_bounds (by linarith : r ≤ 1)
  have hρ0 : 0 < outA_rho r := lt_of_lt_of_le (by positivity) hρ_lo
  have hcos_neg := outA_cos_3pi4_sub_neg hβ
  have hcos_ge : -1 ≤ Real.cos (3 * Real.pi / 4 - β) := (abs_le.mp (Real.abs_cos_le_one _)).1
  have hfac_pos : 0 < 1 + outA_rho r * Real.cos (3 * Real.pi / 4 - β) := by nlinarith
  have hle_diff : -(outA_rho r * Real.cos (3 * Real.pi / 4 - β)) ≤
      1 - outA_s r * (1 + outA_rho r * Real.cos (3 * Real.pi / 4 - β)) := by
    have hid : 1 - outA_s r * (1 + outA_rho r * Real.cos (3 * Real.pi / 4 - β)) -
        (-(outA_rho r * Real.cos (3 * Real.pi / 4 - β))) =
        (1 - outA_s r) * (1 + outA_rho r * Real.cos (3 * Real.pi / 4 - β)) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hfac_pos.le]
  have hnn : 0 ≤ -(outA_rho r * Real.cos (3 * Real.pi / 4 - β)) := by nlinarith
  have hsq1 : (outA_rho r * Real.cos (3 * Real.pi / 4 - β)) ^ 2 ≤
      (outA_s r * (1 + outA_rho r * Real.cos (3 * Real.pi / 4 - β)) - 1) ^ 2 := by nlinarith
  have hcs := Real.cos_sq_add_sin_sq (3 * Real.pi / 4 - β)
  have hsum : (outA_rho r * Real.cos (3 * Real.pi / 4 - β)) ^ 2 +
      (1 + outA_rho r * Real.sin (3 * Real.pi / 4 - β) - 1) ^ 2 = (outA_rho r) ^ 2 := by
    calc _ = (outA_rho r) ^ 2 * (Real.cos (3 * Real.pi / 4 - β) ^ 2 + Real.sin (3 * Real.pi / 4 - β) ^ 2) := by ring
      _ = (outA_rho r) ^ 2 := by rw [hcs, mul_one]
  linarith

/-- **Core Outward-Bend Inequality**: For EVERY open handle point `‖p.1‖ < 1`,
`swarmOutwardMeridianAExt (handleToEuc4 p)` lies STRICTLY OUTSIDE `(R₁ - 1)² + (R₂ - 1)² ≤ 2/64²`! -/
theorem swarm_geom2B_outwardMeridianAExt_open_norm_sq_gt {p : StandardHandle}
    (hp : ‖(p.1 : Euc 2)‖ < 1) :
    2 / 64 ^ 2 <
      (‖euc4FstCLM (swarmOutwardMeridianAExt (handleToEuc4 p))‖ - 1) ^ 2 +
      (‖euc4SndCLM (swarmOutwardMeridianAExt (handleToEuc4 p))‖ - 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := swarmOutwardMeridianAExt_norms p
  rw [h1, h2]
  set r := ‖(p.1 : Euc 2)‖
  set β := (p.2 : Euc 2) 1 / 8
  have hw1 : |β| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hρ_gt : Real.sqrt 2 / 64 < outA_rho r := outA_rho_gt_at_lt_one hp
  have hρ_sq_gt : 2 / 64 ^ 2 < (outA_rho r) ^ 2 := by
    have hsq : (Real.sqrt 2 / 64) ^ 2 = 2 / 64 ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sqrt_nonneg 2]
  by_cases h11 : 11 / 16 ≤ r
  · unfold outA_R1 outA_R2
    rw [outA_s_eq_one h11, one_mul]
    have hcs := Real.cos_sq_add_sin_sq (outA_theta r - β)
    have heq : (1 + outA_rho r * Real.cos (outA_theta r - β) - 1) ^ 2 +
        (1 + outA_rho r * Real.sin (outA_theta r - β) - 1) ^ 2 = (outA_rho r) ^ 2 := by
      calc _ = (outA_rho r) ^ 2 * (Real.cos (outA_theta r - β) ^ 2 + Real.sin (outA_theta r - β) ^ 2) := by ring
        _ = (outA_rho r) ^ 2 := by rw [hcs, mul_one]
    rw [heq]; exact hρ_sq_gt
  · exact lt_of_lt_of_le hρ_sq_gt (outA_radial_sq_ge_rho_sq (norm_nonneg _) (le_of_not_ge h11) hw1)

private lemma outA_R1_R2_injOn :
    ∀ {r₁ r₂ β₁ β₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ 1 → 0 ≤ r₂ → r₂ ≤ 1 → |β₁| ≤ 1 / 8 → |β₂| ≤ 1 / 8 →
      outA_R1 r₁ β₁ = outA_R1 r₂ β₂ → outA_R2 r₁ β₁ = outA_R2 r₂ β₂ → r₁ = r₂ ∧ β₁ = β₂ := by
  have h11_lt : ∀ {r β : ℝ}, 11 / 16 < r → r ≤ 1 →
      (outA_R1 r β - 1) ^ 2 + (outA_R2 r β - 1) ^ 2 = (outA_rho r) ^ 2 ∧
      (outA_rho r) ^ 2 < (outA_rho (11 / 16)) ^ 2 := by
    intro r β hr11 hr1
    unfold outA_R1 outA_R2
    rw [outA_s_eq_one hr11.le, one_mul]
    have hcs := Real.cos_sq_add_sin_sq (outA_theta r - β)
    have hlt : outA_rho r < outA_rho (11 / 16) :=
      outA_rho_strictAntiOn (show (5 / 8 : ℝ) ≤ 11 / 16 by norm_num) (show (5 / 8 : ℝ) ≤ r by linarith) hr11
    have hρ_nn : 0 ≤ outA_rho r := le_trans (by positivity) (outA_rho_bounds hr1).1
    refine ⟨?_, by nlinarith⟩
    calc _ = (outA_rho r) ^ 2 * (Real.cos (outA_theta r - β) ^ 2 + Real.sin (outA_theta r - β) ^ 2) := by ring
      _ = (outA_rho r) ^ 2 := by rw [hcs, mul_one]
  have hSinAnti : StrictAntiOn Real.sin (Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) Real.continuous_sin.continuousOn fun x hx => by
      rw [interior_Icc] at hx; rw [Real.deriv_sin]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2])
  have hLow : ∀ {r₁ r₂ β₁ β₂ : ℝ}, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 11 / 16 → |β₁| ≤ 1 / 8 → |β₂| ≤ 1 / 8 →
      outA_R1 r₁ β₁ = outA_R1 r₂ β₂ → outA_R2 r₁ β₁ = outA_R2 r₂ β₂ → False := by
    intro r₁ r₂ β₁ β₂ hr10 hlt hr2 hβ1 hβ2 hE1 hE2
    unfold outA_R1 at hE1; unfold outA_R2 at hE2
    rw [outA_theta_eq_3pi4 (by linarith), outA_theta_eq_3pi4 hr2] at hE1 hE2
    have hρ_ge : outA_rho r₂ ≤ outA_rho r₁ := outA_rho_anti hlt.le
    have hρ2_pos : 0 < outA_rho r₂ := lt_of_lt_of_le (by positivity) (outA_rho_bounds (by linarith)).1
    have hsin_le : Real.sin (3 * Real.pi / 4 - β₁) ≤ Real.sin (3 * Real.pi / 4 - β₂) := by
      have hpos1 : 0 < Real.sin (3 * Real.pi / 4 - β₁) := by
        rw [← outA_theta_eq_3pi4 (by linarith : r₁ ≤ 11 / 16)]; exact outA_sin_theta_sub_pos hβ1
      nlinarith
    have hpi := Real.two_le_pi
    have hβ_le : β₁ ≤ β₂ := by
      have hmem1 : 3 * Real.pi / 4 - β₁ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) :=
        ⟨by linarith [(abs_le.mp hβ1).2], by linarith [(abs_le.mp hβ1).1]⟩
      have hmem2 : 3 * Real.pi / 4 - β₂ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) :=
        ⟨by linarith [(abs_le.mp hβ2).2], by linarith [(abs_le.mp hβ2).1]⟩
      by_contra hgt; push Not at hgt
      linarith [hSinAnti hmem1 hmem2 (by linarith)]
    have hs_lt : outA_s r₁ < outA_s r₂ := by
      have hsm : StrictMonoOn outA_s (Set.Icc 0 (11 / 16)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_outA_s.continuous.continuousOn fun x hx => by
          rw [interior_Icc] at hx; exact deriv_outA_s_pos hx.2
      exact hsm ⟨hr10, by linarith⟩ ⟨by linarith, hr2⟩ hlt
    have hcos_le : Real.cos (3 * Real.pi / 4 - β₁) ≤ Real.cos (3 * Real.pi / 4 - β₂) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [(abs_le.mp hβ2).2], by linarith [(abs_le.mp hβ2).1]⟩
        ⟨by linarith [(abs_le.mp hβ1).2], by linarith [(abs_le.mp hβ1).1]⟩ (by linarith)
    have hcos_neg2 := outA_cos_3pi4_sub_neg hβ2
    have hfac_le : 1 + outA_rho r₁ * Real.cos (3 * Real.pi / 4 - β₁) ≤
        1 + outA_rho r₂ * Real.cos (3 * Real.pi / 4 - β₂) := by nlinarith
    have hfac_pos : 0 < 1 + outA_rho r₂ * Real.cos (3 * Real.pi / 4 - β₂) := by
      have := (outA_rho_bounds (by linarith : r₂ ≤ 1)).2
      have := (abs_le.mp (Real.abs_cos_le_one (3 * Real.pi / 4 - β₂))).1; nlinarith
    have hs1_nn : 0 ≤ outA_s r₁ := (outA_s_bounds hr10 (by linarith)).1
    nlinarith
  intro r₁ r₂ β₁ β₂ hr10 hr11 hr20 hr21 hβ1 hβ2 hE1 hE2
  by_cases ha : r₁ ≤ 11 / 16 <;> by_cases hb : r₂ ≤ 11 / 16
  · have hr_eq : r₁ = r₂ := by
      rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
      · exact False.elim (hLow hr10 hlt hb hβ1 hβ2 hE1 hE2)
      · exact heq
      · exact False.elim (hLow hr20 hgt ha hβ2 hβ1 hE1.symm hE2.symm)
    subst hr_eq
    unfold outA_R2 at hE2; rw [outA_theta_eq_3pi4 ha] at hE2
    have hρ_pos : 0 < outA_rho r₁ := lt_of_lt_of_le (by positivity) (outA_rho_bounds hr11).1
    have hsin_eq : Real.sin (3 * Real.pi / 4 - β₁) = Real.sin (3 * Real.pi / 4 - β₂) :=
      mul_left_cancel₀ hρ_pos.ne' (add_left_cancel hE2)
    have hpi := Real.two_le_pi
    have harg := hSinAnti.injOn
      ⟨by linarith [(abs_le.mp hβ1).2], by linarith [(abs_le.mp hβ1).1]⟩
      ⟨by linarith [(abs_le.mp hβ2).2], by linarith [(abs_le.mp hβ2).1]⟩ hsin_eq
    exact ⟨rfl, by linarith⟩
  · push Not at hb
    have hanti : outA_rho (11 / 16) ≤ outA_rho r₁ := outA_rho_anti ha
    have hρ11_nn : 0 ≤ outA_rho (11 / 16) := le_trans (by positivity) (outA_rho_bounds (by norm_num)).1
    have hge : (outA_rho (11 / 16)) ^ 2 ≤ (outA_R1 r₁ β₁ - 1) ^ 2 + (outA_R2 r₁ β₁ - 1) ^ 2 :=
      le_trans (by nlinarith) (outA_radial_sq_ge_rho_sq hr10 ha hβ1)
    obtain ⟨heq, hlt⟩ := h11_lt hb hr21 (β := β₂)
    rw [hE1, hE2, heq] at hge; linarith
  · push Not at ha
    have hanti : outA_rho (11 / 16) ≤ outA_rho r₂ := outA_rho_anti hb
    have hρ11_nn : 0 ≤ outA_rho (11 / 16) := le_trans (by positivity) (outA_rho_bounds (by norm_num)).1
    have hge : (outA_rho (11 / 16)) ^ 2 ≤ (outA_R1 r₂ β₂ - 1) ^ 2 + (outA_R2 r₂ β₂ - 1) ^ 2 :=
      le_trans (by nlinarith) (outA_radial_sq_ge_rho_sq hr20 hb hβ2)
    obtain ⟨heq, hlt⟩ := h11_lt ha hr11 (β := β₁)
    rw [← hE1, ← hE2, heq] at hge; linarith
  · push Not at ha hb
    obtain ⟨heq1, _⟩ := h11_lt ha hr11 (β := β₁)
    obtain ⟨heq2, _⟩ := h11_lt hb hr21 (β := β₂)
    have hρ_sq : (outA_rho r₁) ^ 2 = (outA_rho r₂) ^ 2 := by rw [← heq1, hE1, hE2, heq2]
    have hρ1_pos : 0 < outA_rho r₁ := lt_of_lt_of_le (by positivity) (outA_rho_bounds hr11).1
    have hρ2_pos : 0 < outA_rho r₂ := lt_of_lt_of_le (by positivity) (outA_rho_bounds hr21).1
    have hρ_eq : outA_rho r₁ = outA_rho r₂ := by nlinarith
    have hr_eq : r₁ = r₂ := outA_rho_strictAntiOn.injOn
      (show (5 / 8 : ℝ) ≤ r₁ by linarith) (show (5 / 8 : ℝ) ≤ r₂ by linarith) hρ_eq
    subst hr_eq
    unfold outA_R1 at hE1; rw [outA_s_eq_one ha.le, one_mul, one_mul] at hE1
    have hcos_eq : Real.cos (outA_theta r₁ - β₁) = Real.cos (outA_theta r₁ - β₂) :=
      mul_left_cancel₀ hρ1_pos.ne' (add_left_cancel hE1)
    obtain ⟨htlo, hthi⟩ := outA_theta_bounds r₁
    have hpi := Real.two_le_pi
    have harg := Real.strictAntiOn_cos.injOn
      ⟨by linarith [(abs_le.mp hβ1).2], by linarith [(abs_le.mp hβ1).1]⟩
      ⟨by linarith [(abs_le.mp hβ2).2], by linarith [(abs_le.mp hβ2).1]⟩ hcos_eq
    exact ⟨rfl, by linarith⟩

/-- Global injectivity of `swarmOutwardMeridianAExt` on `StandardHandle`. -/
lemma swarmOutwardMeridianA_handle_injective :
    Function.Injective (fun p : StandardHandle => swarmOutwardMeridianAExt (handleToEuc4 p)) := by
  intro p q hEq
  dsimp only at hEq
  have hw (x : StandardHandle) (i : Fin 2) : |(x.2 : Euc 2) i / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) i).trans (mem_closedBall_zero_iff.mp x.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hnp := swarmOutwardMeridianAExt_norms p
  have hnq := swarmOutwardMeridianAExt_norms q
  have hR1 : outA_R1 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) = outA_R1 ‖(q.1 : Euc 2)‖ ((q.2 : Euc 2) 1 / 8) := by
    rw [← hnp.1, ← hnq.1, hEq]
  have hR2 : outA_R2 ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) = outA_R2 ‖(q.1 : Euc 2)‖ ((q.2 : Euc 2) 1 / 8) := by
    rw [← hnp.2, ← hnq.2, hEq]
  obtain ⟨hr_eq, hβ_eq⟩ := outA_R1_R2_injOn (norm_nonneg _) (mem_closedBall_zero_iff.mp p.1.2)
    (norm_nonneg _) (mem_closedBall_zero_iff.mp q.1.2) (hw p 1) (hw q 1) hR1 hR2
  have hw1 : (p.2 : Euc 2) 1 = (q.2 : Euc 2) 1 := by linarith
  have h2 := congrArg euc4SndCLM hEq
  unfold swarmOutwardMeridianAExt at h2
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hr_eq, hw1] at h2
  have hR2_pos : 0 < outA_R2 ‖(q.1 : Euc 2)‖ ((q.2 : Euc 2) 1 / 8) := by
    unfold outA_R2
    have hρ_pos : 0 < outA_rho ‖(q.1 : Euc 2)‖ :=
      lt_of_lt_of_le (by positivity) (outA_rho_bounds (mem_closedBall_zero_iff.mp q.1.2)).1
    linarith [mul_pos hρ_pos (outA_sin_theta_sub_pos (r := ‖(q.1 : Euc 2)‖) (hw q 1))]
  have hrot_eq := smul_right_injective Euc2 hR2_pos.ne' h2
  have hsin_w0 : Real.sin (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) =
      Real.sin (swarmShiftAngle ((q.2 : Euc 2) 0 / 8)) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 1) hrot_eq
  have hpi := Real.two_le_pi
  have hmem_s (x : StandardHandle) :
      swarmShiftAngle ((x.2 : Euc 2) 0 / 8) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨h1, h2⟩ := swarmShiftAngle_bounds_on_eighth (hw x 0); exact ⟨by linarith, by linarith⟩
  have hw0_div := strictMono_swarmShiftAngle.injective
    (Real.strictMonoOn_sin.injOn (hmem_s p) (hmem_s q) hsin_w0)
  have hw0 : (p.2 : Euc 2) 0 = (q.2 : Euc 2) 0 := by linarith
  have h1 := congrArg euc4FstCLM hEq
  unfold swarmOutwardMeridianAExt at h1
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hr_eq, hw1] at h1
  have hsHat_pos : 0 < outA_sHat ‖(q.1 : Euc 2)‖ := by
    unfold outA_sHat; split_ifs with h
    · norm_num
    · exact div_pos (outA_s_pos (by linarith) (mem_closedBall_zero_iff.mp q.1.2)) (by linarith)
  have hfac1_pos : 0 < 1 + outA_rho ‖(q.1 : Euc 2)‖ *
      Real.cos (outA_theta ‖(q.1 : Euc 2)‖ - (q.2 : Euc 2) 1 / 8) := by
    obtain ⟨hρ_lo, hρ_hi⟩ := outA_rho_bounds (mem_closedBall_zero_iff.mp q.1.2)
    have hρ0 : 0 ≤ outA_rho ‖(q.1 : Euc 2)‖ := le_trans (by positivity) hρ_lo
    have hc := (abs_le.mp (Real.abs_cos_le_one (outA_theta ‖(q.1 : Euc 2)‖ - (q.2 : Euc 2) 1 / 8))).1
    nlinarith
  have hu_eq := neg_inj.mp (swarmDiskShift2D_bijective.1
    (smul_right_injective Euc2 (mul_pos hsHat_pos hfac1_pos).ne' h1))
  exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext (by ext i; fin_cases i <;> assumption))

/-- Strict positivity of the `(r, w₁)` 2×2 Jacobian determinant on `0 < r ≤ 1`, `|β| ≤ 1/8`! -/
lemma outA_det_pos {r β : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hβ : |β| ≤ 1 / 8) :
    0 < deriv (fun s => outA_R1 s β) r * (-(outA_rho r * Real.cos (outA_theta r - β)) / 8) -
        deriv (fun s => outA_R2 s β) r * ((outA_s r * outA_rho r * Real.sin (outA_theta r - β)) / 8) := by
  have hds := (contDiff_outA_s.differentiable (by simp) r).hasDerivAt
  have hdρ := (contDiff_outA_rho.differentiable (by simp) r).hasDerivAt
  have hdθ := (contDiff_outA_theta.differentiable (by simp) r).hasDerivAt
  have hcos_d : HasDerivAt (fun s => Real.cos (outA_theta s - β))
      (-Real.sin (outA_theta r - β) * deriv outA_theta r) r :=
    (Real.hasDerivAt_cos _).comp r (hdθ.sub_const β)
  have hsin_d : HasDerivAt (fun s => Real.sin (outA_theta s - β))
      (Real.cos (outA_theta r - β) * deriv outA_theta r) r :=
    (Real.hasDerivAt_sin _).comp r (hdθ.sub_const β)
  have hR1_d : HasDerivAt (fun s => outA_R1 s β)
      (deriv outA_s r * (1 + outA_rho r * Real.cos (outA_theta r - β)) +
        outA_s r * (0 + (deriv outA_rho r * Real.cos (outA_theta r - β) +
          outA_rho r * (-Real.sin (outA_theta r - β) * deriv outA_theta r)))) r :=
    hds.mul ((hasDerivAt_const r (1 : ℝ)).add (hdρ.mul hcos_d))
  have hR2_d : HasDerivAt (fun s => outA_R2 s β)
      (0 + (deriv outA_rho r * Real.sin (outA_theta r - β) +
        outA_rho r * (Real.cos (outA_theta r - β) * deriv outA_theta r))) r :=
    (hasDerivAt_const r (1 : ℝ)).add (hdρ.mul hsin_d)
  rw [hR1_d.deriv, hR2_d.deriv]
  set c := Real.cos (outA_theta r - β)
  set sn := Real.sin (outA_theta r - β)
  have hcs : c ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq (outA_theta r - β)
  have hdet_alg :
      (deriv outA_s r * (1 + outA_rho r * c) +
        outA_s r * (0 + (deriv outA_rho r * c + outA_rho r * (-sn * deriv outA_theta r)))) *
          (-(outA_rho r * c) / 8) -
      (0 + (deriv outA_rho r * sn + outA_rho r * (c * deriv outA_theta r))) *
          (outA_s r * outA_rho r * sn / 8) =
      (deriv outA_s r * (1 + outA_rho r * c) * (-(outA_rho r * c)) -
        outA_s r * outA_rho r * deriv outA_rho r) / 8 := by
    calc _ = (deriv outA_s r * (1 + outA_rho r * c) * (-(outA_rho r * c)) -
          outA_s r * outA_rho r * deriv outA_rho r * (c ^ 2 + sn ^ 2)) / 8 := by ring
      _ = _ := by rw [hcs, mul_one]
  rw [hdet_alg]
  have hρ_pos : 0 < outA_rho r := lt_of_lt_of_le (by positivity) (outA_rho_bounds hr1).1
  have hρ_hi := (outA_rho_bounds hr1).2
  have hfac_pos : 0 < 1 + outA_rho r * c := by
    have := (abs_le.mp (Real.abs_cos_le_one (outA_theta r - β))).1; nlinarith
  by_cases h11 : r < 11 / 16
  · have hc_neg : c < 0 := by
      dsimp only [c]; rw [outA_theta_eq_3pi4 h11.le]; exact outA_cos_3pi4_sub_neg hβ
    have ht1 : 0 < deriv outA_s r * (1 + outA_rho r * c) * (-(outA_rho r * c)) :=
      mul_pos (mul_pos (deriv_outA_s_pos h11) hfac_pos) (neg_pos.mpr (mul_neg_of_pos_of_neg hρ_pos hc_neg))
    have ht2 : 0 ≤ -(outA_s r * outA_rho r * deriv outA_rho r) := by
      have hs0 := (outA_s_bounds hr0.le hr1).1
      have hd0 := deriv_outA_rho_nonpos r
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 hρ_pos.le) hd0)
    linarith
  · push Not at h11
    have hds0 : deriv outA_s r = 0 := by
      by_cases hgt : 11 / 16 < r
      · have hev : outA_s =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with t ht; exact outA_s_eq_one ht.le
        rw [hev.deriv_eq, deriv_const]
      · have hr_eq : r = 11 / 16 := le_antisymm (not_lt.mp hgt) h11
        rw [hr_eq]
        have hcont : Continuous (deriv outA_s) := contDiff_outA_s.continuous_deriv (by simp)
        have htend : Tendsto (deriv outA_s) (𝓝[>] (11 / 16 : ℝ)) (𝓝 (deriv outA_s (11 / 16))) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine tendsto_nhds_unique htend (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hev : outA_s =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht] with s hs; exact outA_s_eq_one hs.le
        rw [hev.deriv_eq, deriv_const]
    rw [hds0, zero_mul, zero_mul, zero_sub, outA_s_eq_one h11, one_mul]
    have hdρ_neg : deriv outA_rho r < 0 := deriv_outA_rho_neg (by linarith)
    have hprod_neg : outA_rho r * deriv outA_rho r < 0 := mul_neg_of_pos_of_neg hρ_pos hdρ_neg
    linarith

end OutwardScalarProfiles

section OutwardDerivHelpers

lemma outA_fderiv_single_eq {n : ℕ} {f : Euc n → Euc n} {q₀ : Euc n}
    (hdiff : DifferentiableAt ℝ f q₀) (k : Fin n) (val : Euc n)
    (hd : HasDerivAt (fun t : ℝ => f (q₀ + t • EuclideanSpace.single k 1)) val 0) :
    fderiv ℝ f q₀ (EuclideanSpace.single k 1) = val := by
  have hg : HasDerivAt (fun t : ℝ => q₀ + t • EuclideanSpace.single k 1) (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add q₀
  have hfd : HasFDerivAt f (fderiv ℝ f q₀) (q₀ + (0 : ℝ) • EuclideanSpace.single k 1) := by
    simpa using hdiff.hasFDerivAt
  exact (hfd.comp_hasDerivAt (0 : ℝ) hg).unique hd

lemma outA_hasDerivAt_euc {n : ℕ} {g : ℝ → Euc n} {v : Euc n} {t₀ : ℝ}
    (h : ∀ i : Fin n, HasDerivAt (fun t => g t i) (v i) t₀) :
    HasDerivAt g v t₀ := by
  have hpi : HasDerivAt (fun t => (EuclideanSpace.equiv (Fin n) ℝ) (g t))
      ((EuclideanSpace.equiv (Fin n) ℝ) v) t₀ := hasDerivAt_pi.mpr h
  have hcomp := (EuclideanSpace.equiv (Fin n) ℝ).symm.hasFDerivAt.comp_hasDerivAt t₀ hpi
  have hfg : ((EuclideanSpace.equiv (Fin n) ℝ).symm ∘ fun t => (EuclideanSpace.equiv (Fin n) ℝ) (g t)) = g := by
    funext t; exact (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply (g t)
  have hv : (EuclideanSpace.equiv (Fin n) ℝ).symm ((EuclideanSpace.equiv (Fin n) ℝ) v) = v :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply v
  simpa [hfg, hv] using hcomp

lemma outA_hasDerivAt_euc2 {g : ℝ → Euc 2} {a b : ℝ}
    (h0 : HasDerivAt (fun t => g t 0) a 0) (h1 : HasDerivAt (fun t => g t 1) b 0) :
    HasDerivAt g (WithLp.toLp 2 ![a, b]) 0 :=
  outA_hasDerivAt_euc fun i => by fin_cases i; exact h0; exact h1

lemma outA_hasDerivAt_euc4 {g : ℝ → Euc4} {a b c d : ℝ}
    (h0 : HasDerivAt (fun t => g t 0) a 0) (h1 : HasDerivAt (fun t => g t 1) b 0)
    (h2 : HasDerivAt (fun t => g t 2) c 0) (h3 : HasDerivAt (fun t => g t 3) d 0) :
    HasDerivAt g (WithLp.toLp 2 ![a, b, c, d]) 0 :=
  outA_hasDerivAt_euc fun i => by fin_cases i; exact h0; exact h1; exact h2; exact h3

lemma outA_hasDerivAt_const_zero {g : ℝ → ℝ} (h : ∀ t, g t = g 0) : HasDerivAt g 0 0 :=
  (hasDerivAt_const (0 : ℝ) (g 0)).congr_of_eventuallyEq (Eventually.of_forall h)

lemma contDiff_outA_polar2D :
    ContDiff ℝ ∞ (fun q : Euc 2 => q 0 • rotAngle2D (q 1) torusBaseE0) := by
  have hEq : (fun q : Euc 2 => q 0 • rotAngle2D (q 1) torusBaseE0) =
      fun q => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q 0 * Real.cos (q 1), q 0 * Real.sin (q 1)] := by
    funext q; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
      (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
      (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

lemma outA_polar2D_bij {r θ : ℝ} (hr : 0 < r) :
    Function.Bijective (fderiv ℝ (fun q : Euc 2 => q 0 • rotAngle2D (q 1) torusBaseE0)
      (WithLp.toLp 2 ![r, θ])) := by
  let P : Euc 2 → Euc 2 := fun q => q 0 • rotAngle2D (q 1) torusBaseE0
  let q₀ : Euc 2 := WithLp.toLp 2 ![r, θ]
  have hdiff := contDiff_outA_polar2D.differentiable (by simp) q₀
  have he0 : fderiv ℝ P q₀ (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
    refine outA_fderiv_single_eq hdiff 0 _ (outA_hasDerivAt_euc2 ?_ ?_)
    · have h : (fun t : ℝ => (P (q₀ + t • EuclideanSpace.single 0 1)) 0) = fun t => (r + t) * Real.cos θ := by
        funext t; simp [P, q₀, rotAngle2D, torusBaseE0, EuclideanSpace.single]
      rw [h]; simpa using ((hasDerivAt_id (0 : ℝ)).const_add r).mul_const (Real.cos θ)
    · have h : (fun t : ℝ => (P (q₀ + t • EuclideanSpace.single 0 1)) 1) = fun t => (r + t) * Real.sin θ := by
        funext t; simp [P, q₀, rotAngle2D, torusBaseE0, EuclideanSpace.single]
      rw [h]; simpa using ((hasDerivAt_id (0 : ℝ)).const_add r).mul_const (Real.sin θ)
  have he1 : fderiv ℝ P q₀ (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![-(r * Real.sin θ), r * Real.cos θ] := by
    refine outA_fderiv_single_eq hdiff 1 _ (outA_hasDerivAt_euc2 ?_ ?_)
    · have h : (fun t : ℝ => (P (q₀ + t • EuclideanSpace.single 1 1)) 0) = fun t => r * Real.cos (θ + t) := by
        funext t; simp [P, q₀, rotAngle2D, torusBaseE0, EuclideanSpace.single]
      rw [h]; simpa [mul_neg] using ((Real.hasDerivAt_cos (θ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ)).const_mul r
    · have h : (fun t : ℝ => (P (q₀ + t • EuclideanSpace.single 1 1)) 1) = fun t => r * Real.sin (θ + t) := by
        funext t; simp [P, q₀, rotAngle2D, torusBaseE0, EuclideanSpace.single]
      rw [h]; simpa using ((Real.hasDerivAt_sin (θ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ)).const_mul r
  have hinj : Function.Injective (fderiv ℝ P q₀) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hv_dec : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hv_dec, map_add, map_smul, map_smul, he0, he1] at hv
    have h0 : v 0 * Real.cos θ + v 1 * -(r * Real.sin θ) = 0 := by simpa using congrArg (fun x : Euc 2 => x 0) hv
    have h1 : v 0 * Real.sin θ + v 1 * (r * Real.cos θ) = 0 := by simpa using congrArg (fun x : Euc 2 => x 1) hv
    have hcs := Real.cos_sq_add_sin_sq θ
    have hv0 : v 0 = 0 := by linear_combination Real.cos θ * h0 + Real.sin θ * h1 - v 0 * hcs
    have hv1 : v 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination -Real.sin θ * h0 + Real.cos θ * h1 - r * v 1 * hcs : r * v 1 = 0)).resolve_left hr.ne'
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end OutwardDerivHelpers

end Poincare4DModern.Core
