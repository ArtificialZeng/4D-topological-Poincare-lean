/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04E_Collar2DFrameLinearize4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — Module `SwP1MidJ_01A`: Unit-Width Donor Normal Reparametrization & Circle Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_01A_UnitWidthNormalReparam4D`)

Eliminates donor-width (`w_don → 0`) degeneration near the transverse donor pole:
1. **`swP1MidJ_normReparam` & `swP1MidJ_parTorus_chord_eq_unitWidth`**:
   Explicit `C^∞` 2D normal reparametrization `σ_{w_don}` on `ball 0 (8 * w_don)` identifying
   ANY thin donor `T_don(α, w_don)` pointwise on `‖q‖ < 1/8, ‖u‖ < 8 * w_don` with the fixed-width
   `1/32` reference torus `T_ref(α, 1/32)` (`0` dependence on `w_don`!).
2. **`swP1MidJ_unitWidth_to_donorCircle_collar`**:
   Uses `Sub24Prot_04E.sub24Prot_04E_match_curved_2d_frames_euc4` to construct a `Cdx25B2RegularAnnulus M`
   inside `T_don` bridging `H_ref (r_1 • refl_q θ, ρ_w • refl_w ξ)` (`s = 1`) smoothly onto
   `H_don (r_2 • refl_q θ, d_thin • refl_out ξ)` (`s = 3/2`) inside `H_don '' {r_1 - δ ≤ ‖q‖ ≤ r_2 + δ, ‖w‖ ≤ 1}`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section UnitWidthReparam

/-- Explicit `C^∞` 2D normal reparametrization mapping fixed-width `1/32` normal coordinates `u`
into arbitrary thin donor width `w_don ∈ (0, 1/32]` so that `normalStripMap α w_don ((1/2) • σ u) =
normalStripMap α (1/32) ((1/2) • u)`. -/
def swP1MidJ_normReparam (w_don : ℝ) (u : Euc 2) : Euc 2 :=
  let g := Real.arcsin (u 1 / 2) / (32 * w_don)
  WithLp.toLp 2 ![u 0 * Real.cos g / Real.sqrt (1 - (u 1 / 2) ^ 2), 2 * Real.sin g]

lemma swP1MidJ_normReparam_zero (w_don : ℝ) : swP1MidJ_normReparam w_don 0 = 0 := by
  ext i; fin_cases i <;> simp [swP1MidJ_normReparam]

private lemma swP1MidJ_two_lt_pi : (2 : ℝ) < Real.pi := by
  have hcos1 : (1 / 2 : ℝ) ≤ Real.cos 1 := by
    have := Real.one_sub_sq_div_two_le_cos (x := (1 : ℝ)); linarith
  have hpi2 := Real.two_le_pi
  by_contra hle; push Not at hle
  have hmono : Real.cos 1 ≤ Real.cos (Real.pi / 2) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith)
  rw [Real.cos_pi_div_two] at hmono; linarith

private lemma swP1MidJ_abs_arcsin_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.arcsin x| ≤ 2 * |x| := by
  suffices hnn : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → Real.arcsin y ≤ 2 * y by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.arcsin_nonneg.mpr h0)]
      exact hnn x h0 (by rwa [abs_of_nonneg h0] at hx)
    · rw [abs_of_nonpos h0, abs_of_nonpos (Real.arcsin_nonpos.mpr h0), ← Real.arcsin_neg]
      exact hnn (-x) (by linarith) (by rwa [abs_of_nonpos h0] at hx)
  intro y hy0 hy2
  have hpi := swP1MidJ_two_lt_pi
  have hsin_le : Real.sin (Real.arcsin y) ≤ Real.sin (2 * y) := by
    rw [Real.sin_arcsin (by linarith) (by linarith)]
    rcases eq_or_lt_of_le hy0 with rfl | hpos
    · simp
    · have hgt : 2 * y - (2 * y) ^ 3 / 6 < Real.sin (2 * y) :=
        Real.sin_gt_sub_cube (show 0 < 2 * y by linarith)
      nlinarith only [hgt, hy0, hy2, sq_nonneg y]
  by_contra hgt; push Not at hgt
  have hlt := Real.strictMonoOn_sin
    ⟨by linarith, by linarith⟩ ⟨Real.neg_pi_div_two_le_arcsin y, Real.arcsin_le_pi_div_two y⟩ hgt
  linarith

private lemma swP1MidJ_g_bound {w_don : ℝ} (hw0 : 0 < w_don) (hw32 : w_don ≤ 1 / 32)
    {u : Euc 2} (hu : ‖u‖ < 8 * w_don) :
    |u 0| < 1 / 4 ∧ |u 1 / 2| < 1 / 8 ∧ |Real.arcsin (u 1 / 2) / (32 * w_don)| < 1 / 4 := by
  have hu0 : |u 0| < 8 * w_don := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu
  have hu1 : |u 1| < 8 * w_don := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu
  have hu1_half : |u 1 / 2| < 1 / 8 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have harc : |Real.arcsin (u 1 / 2)| ≤ |u 1| := by
    have h1 := swP1MidJ_abs_arcsin_le_two_mul (x := u 1 / 2) (by linarith)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; linarith
  have hg : |Real.arcsin (u 1 / 2) / (32 * w_don)| < 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 32 * w_don), div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨by linarith, hu1_half, hg⟩

lemma swP1MidJ_normReparam_norm_lt_one {w_don : ℝ} (hw0 : 0 < w_don) (hw32 : w_don ≤ 1 / 32)
    {u : Euc 2} (hu : ‖u‖ < 8 * w_don) :
    ‖swP1MidJ_normReparam w_don u‖ < 1 := by
  obtain ⟨hu0, hu1, hg⟩ := swP1MidJ_g_bound hw0 hw32 hu
  set g := Real.arcsin (u 1 / 2) / (32 * w_don)
  have hrad : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (u 1 / 2) ^ 2) := by
    have h1 : (1 / 4 : ℝ) ≤ 1 - (u 1 / 2) ^ 2 := by
      have : (u 1 / 2) ^ 2 < (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1 / 2)]
      linarith
    have h3 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_le_sqrt h1]
  have hc0 : |u 0 * Real.cos g / Real.sqrt (1 - (u 1 / 2) ^ 2)| < 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt (1 - (u 1 / 2) ^ 2)), div_lt_iff₀ (by linarith)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one g)) (by linarith)
  have hc1 : |2 * Real.sin g| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_sin_le_abs (x := g)]
  have hsq : ‖swP1MidJ_normReparam w_don u‖ ^ 2 < 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [swP1MidJ_normReparam, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    nlinarith [abs_nonneg (u 0 * Real.cos g / Real.sqrt (1 - (u 1 / 2) ^ 2)), abs_nonneg (2 * Real.sin g)]
  nlinarith [norm_nonneg (swP1MidJ_normReparam w_don u)]

lemma swP1MidJ_normReparam_contDiffOn {w_don : ℝ} (hw0 : 0 < w_don) (hw32 : w_don ≤ 1 / 32) :
    ContDiffOn ℝ ∞ (swP1MidJ_normReparam w_don) (Metric.ball (0 : Euc 2) (8 * w_don)) := by
  intro u hu
  obtain ⟨_, hu1, _⟩ := swP1MidJ_g_bound hw0 hw32 (mem_ball_zero_iff.mp hu)
  have hp0 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0) u := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 1 / 2) u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt).div_const 2
  have hg : ContDiffAt ℝ ∞ (fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) u :=
    ((Real.contDiffAt_arcsin (by linarith [(abs_lt.mp hu1).1]) (by linarith [(abs_lt.mp hu1).2])).comp u hp1).div_const _
  have hrad_pos : 0 < 1 - (u 1 / 2) ^ 2 := by
    have : (u 1 / 2) ^ 2 < (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1 / 2)]
    linarith
  have hsq : ContDiffAt ℝ ∞ (fun x : Euc 2 => Real.sqrt (1 - (x 1 / 2) ^ 2)) u :=
    (contDiffAt_const.sub (hp1.pow 2)).sqrt hrad_pos.ne'
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 2 => fun i : Fin 2 =>
      ![x 0 * Real.cos (Real.arcsin (x 1 / 2) / (32 * w_don)) / Real.sqrt (1 - (x 1 / 2) ^ 2),
        2 * Real.sin (Real.arcsin (x 1 / 2) / (32 * w_don))] i) u := by
    refine contDiffAt_pi.mpr fun i => ?_; fin_cases i
    · exact (hp0.mul (Real.contDiff_cos.contDiffAt.comp _ hg)).div hsq (Real.sqrt_pos.mpr hrad_pos).ne'
    · exact contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp _ hg)
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u hpi).contDiffWithinAt

lemma swP1MidJ_normReparam_fderiv_bij {w_don : ℝ} (hw0 : 0 < w_don) :
    Function.Bijective (fderiv ℝ (swP1MidJ_normReparam w_don) 0) := by
  let L : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          (1 / (32 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)])
  have hp0 : HasFDerivAt (fun x : Euc 2 => x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Euc 2 => x 1 / 2)
      ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    have h := ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := (0 : Euc 2))
    convert h using 1
    funext x; simp [div_eq_mul_inv, mul_comm]
  have hg : HasFDerivAt (fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don))
      ((1 / (64 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    have h0 : ((fun x : Euc 2 => x 1 / 2) 0) = 0 := by simp
    have hd : HasDerivAt Real.arcsin 1 ((fun x : Euc 2 => x 1 / 2) 0) := by
      rw [h0]
      have h := Real.hasDerivAt_arcsin (by norm_num : (0 : ℝ) ≠ -1) (by norm_num : (0 : ℝ) ≠ 1)
      simpa using h
    have harc : HasFDerivAt (fun x : Euc 2 => Real.arcsin (x 1 / 2))
        ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      change HasFDerivAt (Real.arcsin ∘ fun x : Euc 2 => x 1 / 2)
        ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0
      exact (hd.comp_hasFDerivAt (0 : Euc 2) hp1).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    have hdiv := harc.mul_const (1 / (32 * w_don))
    have hdiv' : HasFDerivAt (fun x : Euc 2 => Real.arcsin (x 1 / 2) * (1 / (32 * w_don)))
        ((1 / (64 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
      hdiv.congr_fderiv (ContinuousLinearMap.ext fun v => by simp; field_simp [hw0.ne']; ring)
    convert hdiv' using 1
    funext x; simp [div_eq_mul_inv]
  have hcos : HasFDerivAt (fun x : Euc 2 => Real.cos (Real.arcsin (x 1 / 2) / (32 * w_don)))
      (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have h0 : ((fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) 0) = 0 := by simp
    have hd : HasDerivAt Real.cos 0 ((fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) 0) := by
      rw [h0]; simpa using Real.hasDerivAt_cos 0
    change HasFDerivAt (Real.cos ∘ fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) (0 : Euc 2 →L[ℝ] ℝ) 0
    exact (hd.comp_hasFDerivAt (0 : Euc 2) hg).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have hsq : HasFDerivAt (fun x : Euc 2 => Real.sqrt (1 - (x 1 / 2) ^ 2))
      (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hpow : HasFDerivAt (fun x : Euc 2 => 1 - (x 1 / 2) ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 :=
      ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).sub (hp1.pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
    have h0 : ((fun x : Euc 2 => 1 - (x 1 / 2) ^ 2) 0) = 1 := by simp
    have hd : HasDerivAt Real.sqrt (1 / 2) ((fun x : Euc 2 => 1 - (x 1 / 2) ^ 2) 0) := by
      rw [h0]; simpa using Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)
    change HasFDerivAt (Real.sqrt ∘ fun x : Euc 2 => 1 - (x 1 / 2) ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0
    exact (hd.comp_hasFDerivAt (0 : Euc 2) hpow).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have hc0 : HasFDerivAt (fun x : Euc 2 =>
      x 0 * Real.cos (Real.arcsin (x 1 / 2) / (32 * w_don)) / Real.sqrt (1 - (x 1 / 2) ^ 2))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
    have hinv : HasFDerivAt (fun x : Euc 2 => (Real.sqrt (1 - (x 1 / 2) ^ 2))⁻¹) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have hd : HasDerivAt Inv.inv (-(1 : ℝ) ^ 2)⁻¹ ((fun x : Euc 2 => Real.sqrt (1 - (x 1 / 2) ^ 2)) 0) := by
        simpa using hasDerivAt_inv (by norm_num : (1 : ℝ) ≠ 0)
      change HasFDerivAt (Inv.inv ∘ fun x : Euc 2 => Real.sqrt (1 - (x 1 / 2) ^ 2)) (0 : Euc 2 →L[ℝ] ℝ) 0
      exact (hd.comp_hasFDerivAt (0 : Euc 2) hsq).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    have hprod' : HasFDerivAt (fun x : Euc 2 =>
        x 0 * Real.cos (Real.arcsin (x 1 / 2) / (32 * w_don)) * (Real.sqrt (1 - (x 1 / 2) ^ 2))⁻¹)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
      ((hp0.mul hcos).mul hinv).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    convert hprod' using 1
    funext x; simp [div_eq_mul_inv]
  have hc1 : HasFDerivAt (fun x : Euc 2 => 2 * Real.sin (Real.arcsin (x 1 / 2) / (32 * w_don)))
      ((1 / (32 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    have h0 : ((fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) 0) = 0 := by simp
    have hd : HasDerivAt Real.sin 1 ((fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) 0) := by
      rw [h0]; simpa using Real.hasDerivAt_sin 0
    have hsin : HasFDerivAt (fun x : Euc 2 => Real.sin (Real.arcsin (x 1 / 2) / (32 * w_don)))
        ((1 / (64 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      change HasFDerivAt (Real.sin ∘ fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don))
        ((1 / (64 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0
      exact (hd.comp_hasFDerivAt (0 : Euc 2) hg).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    exact (hsin.const_mul (2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp; field_simp [hw0.ne']; ring)
  have hpi : HasFDerivAt (fun x : Euc 2 => fun i : Fin 2 =>
      ![x 0 * Real.cos (Real.arcsin (x 1 / 2) / (32 * w_don)) / Real.sqrt (1 - (x 1 / 2) ^ 2),
        2 * Real.sin (Real.arcsin (x 1 / 2) / (32 * w_don))] i)
      (ContinuousLinearMap.pi
        ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          (1 / (32 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]) 0 := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> [simpa using hc0; simpa using hc1]
  have hfull : HasFDerivAt (swP1MidJ_normReparam w_don) L 0 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp (0 : Euc 2) hpi
  rw [hfull.fderiv]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have h0 : v 0 = 0 := by simpa [L] using congrArg (fun x : Euc 2 => x 0) hv
    have h1 : (1 / (32 * w_don)) * v 1 = 0 := by simpa [L] using congrArg (fun x : Euc 2 => x 1) hv
    ext i; fin_cases i <;> [exact h0; exact (mul_eq_zero.mp h1).resolve_left (by positivity)]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma swP1MidJ_normalStripMap_reparam {α w_don : ℝ} (hw0 : 0 < w_don) (hw32 : w_don ≤ 1 / 32)
    {u : Euc 2} (hu : ‖u‖ < 8 * w_don) :
    normalStripMap α w_don ((1 / 2 : ℝ) • swP1MidJ_normReparam w_don u) =
      normalStripMap α (1 / 32) ((1 / 2 : ℝ) • u) := by
  obtain ⟨_, hu1, hg⟩ := swP1MidJ_g_bound hw0 hw32 hu
  set g := Real.arcsin (u 1 / 2) / (32 * w_don)
  have hpi := swP1MidJ_two_lt_pi
  have hsin_le : |Real.sin g| ≤ 1 / 2 := (Real.abs_sin_le_abs).trans (by linarith)
  have hcos_pos : 0 < Real.cos g :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hg).1], by linarith [(abs_lt.mp hg).2]⟩
  have hv1 : ((1 / 2 : ℝ) • swP1MidJ_normReparam w_don u) 1 = Real.sin g := by
    simp [swP1MidJ_normReparam]; ring
  have hv0 : ((1 / 2 : ℝ) • swP1MidJ_normReparam w_don u) 0 =
      (u 0 / 2) * Real.cos g / Real.sqrt (1 - (u 1 / 2) ^ 2) := by
    simp [swP1MidJ_normReparam]; ring
  have hu1' : ((1 / 2 : ℝ) • u) 1 = u 1 / 2 := by simp; ring
  have hu0' : ((1 / 2 : ℝ) • u) 0 = u 0 / 2 := by simp; ring
  have hAng_eq : w_don * stripAngle (((1 / 2 : ℝ) • swP1MidJ_normReparam w_don u) 1) =
      (1 / 32 : ℝ) * stripAngle (((1 / 2 : ℝ) • u) 1) := by
    rw [hv1, hu1', stripAngle_eq_arcsin hsin_le, stripAngle_eq_arcsin (by linarith),
      Real.arcsin_sin (by linarith [(abs_lt.mp hg).1]) (by linarith [(abs_lt.mp hg).2])]
    dsimp only [g]; field_simp [hw0.ne']
  have hDeriv_v : stripDeriv (((1 / 2 : ℝ) • swP1MidJ_normReparam w_don u) 1) = (Real.cos g)⁻¹ := by
    rw [hv1, stripDeriv_eq_arcsin_deriv hsin_le,
      show 1 - Real.sin g ^ 2 = Real.cos g ^ 2 by linarith [Real.sin_sq_add_cos_sq g],
      Real.sqrt_sq hcos_pos.le]
  have hDeriv_u : stripDeriv (((1 / 2 : ℝ) • u) 1) = (Real.sqrt (1 - (u 1 / 2) ^ 2))⁻¹ := by
    rw [hu1', stripDeriv_eq_arcsin_deriv (by linarith)]
  ext i; fin_cases i
  · simp only [normalStripMap, hAng_eq, hDeriv_v, hDeriv_u, hv0, hu0']
    field_simp [hcos_pos.ne']
  · change Real.sin (α + w_don * stripAngle (((1 / 2 : ℝ) • swP1MidJ_normReparam w_don u) 1)) =
      Real.sin (α + (1 / 32 : ℝ) * stripAngle (((1 / 2 : ℝ) • u) 1))
    rw [hAng_eq]

private lemma swP1MidJ_chordS1_eq_rot {s : ℝ} (hs : |s| < 1 / 8) :
    chordS1 s = rotAngle2D (2 * Real.arcsin (s / 2)) torusBaseE0 ∧
    |2 * Real.arcsin (s / 2)| ≤ 63 / 250 := by
  have hs2 : |s / 2| ≤ 1 / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have harc : |2 * Real.arcsin (s / 2)| ≤ 63 / 250 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := swP1MidJ_abs_arcsin_le_two_mul hs2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; linarith
  have h1 : Real.sin (Real.arcsin (s / 2)) = s / 2 :=
    Real.sin_arcsin (by linarith [(abs_le.mp hs2).1]) (by linarith [(abs_le.mp hs2).2])
  have h2 : Real.cos (Real.arcsin (s / 2)) = Real.sqrt (1 - (s / 2) ^ 2) := Real.cos_arcsin (s / 2)
  refine ⟨?_, harc⟩
  rw [rotAngle2D_torusBaseE0]
  ext i; fin_cases i
  · change 1 - s ^ 2 / 2 = Real.cos (2 * Real.arcsin (s / 2))
    rw [Real.cos_two_mul', Real.cos_sq', h1]; ring
  · change s * Real.sqrt (1 - s ^ 2 / 4) = Real.sin (2 * Real.arcsin (s / 2))
    rw [Real.sin_two_mul, h1, h2, show (s / 2) ^ 2 = s ^ 2 / 4 by ring]; ring

/-- **Width-Independent Donor-to-UnitWidth Identity (`swP1MidJ_parTorus_chord_eq_unitWidth`)**. -/
theorem swP1MidJ_parTorus_chord_eq_unitWidth
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {l : Qv.Q.S.κ} {α w_don : ℝ} {hα : |α| ≤ 1 / 16} {hw0 : 0 < w_don} {hw32 : w_don ≤ 1 / 32}
    (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα hw0 hw32)
    (T_ref : SwarmV5.SwarmLiftedParallelTorus Qv l false α (1 / 32) hα (by norm_num) le_rfl)
    {q u : Euc 2} (hq : ‖q‖ < 1 / 8) (hu : ‖u‖ < 8 * w_don) :
    (T_don.torusMap ∘ torusNormalScale (1 / 2))
      (torusChordMap (euc2ProdToEuc4 (q, swP1MidJ_normReparam w_don u))) =
    (T_ref.torusMap ∘ torusNormalScale (1 / 2))
      (torusChordMap (euc2ProdToEuc4 (q, u))) := by
  have hq0 : |q 0| < 1 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq
  have hq1 : |q 1| < 1 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq
  obtain ⟨hr0, ht0⟩ := swP1MidJ_chordS1_eq_rot hq0
  obtain ⟨hr1, ht1⟩ := swP1MidJ_chordS1_eq_rot hq1
  have hθ : ‖chordS1 (q 0)‖ = 1 := norm_chordS1 (by linarith)
  have hφ : ‖chordS1 (q 1)‖ = 1 := norm_chordS1 (by linarith)
  have hσ_le : ‖swP1MidJ_normReparam w_don u‖ ≤ 1 := (swP1MidJ_normReparam_norm_lt_one hw0 hw32 hu).le
  have hu_le : ‖u‖ ≤ 1 := hu.le.trans (by linarith)
  have hv1 : ‖(1 / 2 : ℝ) • swP1MidJ_normReparam w_don u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
  have hv2 : ‖(1 / 2 : ℝ) • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
  have hT_arg : ∀ u' : Euc 2, torusChordMap (euc2ProdToEuc4 (q, u')) =
      torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) u' := fun u' => by
    simp only [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hstrip :
      swarmParStrip4D false α w_don
        (torusNormalScale (1 / 2) (torusChordMap (euc2ProdToEuc4 (q, swP1MidJ_normReparam w_don u)))) =
      swarmParStrip4D false α (1 / 32)
        (torusNormalScale (1 / 2) (torusChordMap (euc2ProdToEuc4 (q, u)))) := by
    rw [hT_arg, hT_arg, torusNormalScale_torusThickMap hθ hφ hσ_le, torusNormalScale_torusThickMap hθ hφ hu_le,
      swarmParStrip4D_on_thick false α w_don hθ hφ hv1,
      swarmParStrip4D_on_thick false α (1 / 32) hθ hφ hv2]
    have hfl0 : swarmParFlipV1 false ((1 / 2 : ℝ) • swP1MidJ_normReparam w_don u) =
        (1 / 2 : ℝ) • swP1MidJ_normReparam w_don u := rfl
    have hfl1 : swarmParFlipV1 false ((1 / 2 : ℝ) • u) = (1 / 2 : ℝ) • u := rfl
    rw [hfl0, hfl1, hr0, hr1,
      swarmNarrowPinchMap_eq_id_on_punc_image _ ht0, swarmNarrowPinchMap_eq_id_on_punc_image _ ht1,
      swarmNarrowPinchMap_eq_id_on_punc_image _ ht0, swarmNarrowPinchMap_eq_id_on_punc_image _ ht1,
      swP1MidJ_normalStripMap_reparam hw0 hw32 hu]
  change T_don.torusMap (torusNormalScale (1 / 2) (torusChordMap (euc2ProdToEuc4 (q, swP1MidJ_normReparam w_don u)))) =
    T_ref.torusMap (torusNormalScale (1 / 2) (torusChordMap (euc2ProdToEuc4 (q, u))))
  rw [T_don.torusMap_eq, T_ref.torusMap_eq]
  exact congrArg (Qv.Q.cornerChart l).chart.scaledEmbed
    (congrArg swarmPsiShift (congrArg a4CliffordTwist hstrip))

/-- **Unit-Width to Donor-Circle Collar Inside `T_don` (`swP1MidJ_unitWidth_to_donorCircle_collar`)**:
Bridges the fixed-width `1/32` reference rim `H_ref (r_1 • refl_q θ, ρ_w • refl_w ξ)` directly to
the thin donor's circle rim `H_don (r_2 • refl_q θ, d_thin • refl_out ξ)` inside `T_don` via
`Sub24Prot_04E.sub24Prot_04E_match_curved_2d_frames_euc4`, staying inside `{r_lo ≤ ‖q‖ ≤ r_hi, ‖w‖ ≤ 1}`! -/
theorem swP1MidJ_unitWidth_to_donorCircle_collar
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {l : Qv.Q.S.κ} {α w_don : ℝ} {hα : |α| ≤ 1 / 16} {hw0 : 0 < w_don} {hw32 : w_don ≤ 1 / 32}
    (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα hw0 hw32)
    (T_ref : SwarmV5.SwarmLiftedParallelTorus Qv l false α (1 / 32) hα (by norm_num) le_rfl)
    {r_lo r_1 r_2 r_hi : ℝ} (hlo0 : 0 < r_lo) (hlo1 : r_lo < r_1) (hr1_8 : r_1 < 1 / 8)
    (hr12 : r_1 < r_2) (hr2hi : r_2 < r_hi) (hhi4 : r_hi < 1 / 4) (b_q b_w : Bool) :
    let H_ref := (T_ref.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
    let H_don := (T_don.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
    ∃ (b_out : Bool) (ρ_max d_max : ℝ), 0 < ρ_max ∧ ρ_max ≤ 8 * w_don ∧ 0 < d_max ∧ d_max ≤ 1 ∧
      ∀ {ρ_w d_thin : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max → 0 < d_thin → d_thin ≤ d_max →
        ∃ A : Cdx25B2RegularAnnulus M,
          (∀ q : attachingRegion,
            A.F (handleToEuc4 q.1) =
              H_ref (euc2ProdToEuc4 (r_1 • tgReflX2D b_q q.1.1.1, ρ_w • tgReflX2D b_w q.1.2.1))) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              H_don (euc2ProdToEuc4 (r_2 • tgReflX2D b_q q.1.1.1, d_thin • tgReflX2D b_out q.1.2.1))) ∧
          A.F '' cdx25B_annulus ⊆
            H_don '' {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧
              ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
          A.F '' cdx25B_annulus ⊆ T_don.torusMap '' swarmFullThickTorus4D ∧
          Disjoint (A.F '' cdx25B_annulus) ((T_don.torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) := by
  intro H_ref H_don
  let ψ₁ : Euc 2 → Euc 2 := fun x => swP1MidJ_normReparam w_don (tgReflX2D b_w x)
  have hψ₁_cd : ContDiffOn ℝ ∞ ψ₁ (Metric.ball (0 : Euc 2) (8 * w_don)) :=
    (swP1MidJ_normReparam_contDiffOn hw0 hw32).comp (tgReflX2D b_w).contDiff.contDiffOn
      fun x hx => by rw [mem_ball_zero_iff, tgReflX2D_norm]; exact mem_ball_zero_iff.mp hx
  have hψ₁_bij : Function.Bijective (fderiv ℝ ψ₁ 0) := by
    have h1 : HasFDerivAt (swP1MidJ_normReparam w_don)
        (fderiv ℝ (swP1MidJ_normReparam w_don) 0) (tgReflX2D b_w 0) := by
      rw [map_zero]
      exact ((swP1MidJ_normReparam_contDiffOn hw0 hw32).contDiffAt
        (Metric.isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).differentiableAt (by simp) |>.hasFDerivAt
    have hfd_eq : fderiv ℝ ψ₁ 0 = (fderiv ℝ (swP1MidJ_normReparam w_don) 0).comp (tgReflX2D b_w) :=
      (h1.comp (0 : Euc 2) (tgReflX2D b_w).hasFDerivAt).fderiv
    rw [hfd_eq]
    exact (swP1MidJ_normReparam_fderiv_bij hw0).comp
      ⟨fun x y h => by
        have h' : tgReflX2D b_w (tgReflX2D b_w x) = tgReflX2D b_w (tgReflX2D b_w y) :=
          congrArg (fun v => tgReflX2D b_w v) h
        rwa [tgReflX2D_invol, tgReflX2D_invol] at h',
       fun y => ⟨tgReflX2D b_w y, tgReflX2D_invol b_w y⟩⟩
  have hψ₁_0 : ψ₁ 0 = 0 := by dsimp only [ψ₁]; rw [map_zero, swP1MidJ_normReparam_zero]
  obtain ⟨b_out, ε₁_max, ε₂_max, C₁, C₂, hε₁0, hε₂0, hC₁0, hC₂0, hMatch⟩ :=
    sub24Prot_04E_match_curved_2d_frames_euc4 Metric.isOpen_ball isOpen_univ
      (mem_ball_self (by positivity)) (mem_univ _) hψ₁_cd contDiffOn_id hψ₁_bij
      (by rw [fderiv_id]; exact Function.bijective_id) hψ₁_0
  let δ_box : ℝ := min (min (r_1 - r_lo) (r_hi - r_2)) (1 / 4)
  have hδ0 : 0 < δ_box := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  let ρ_max : ℝ := min (min ε₁_max (4 * w_don)) (1 / (2 * C₁))
  let d_max : ℝ := min (min ε₂_max 1) (1 / (2 * C₂))
  refine ⟨b_out, ρ_max, d_max, lt_min (lt_min hε₁0 (by positivity)) (by positivity),
    ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith),
    lt_min (lt_min hε₂0 one_pos) (by positivity), (min_le_left _ _).trans (min_le_right _ _),
    fun {ρ_w d_thin} hρ0 hρle hd0 hdle => ?_⟩
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_bd⟩ := hMatch hρ0 (hρle.trans ((min_le_left _ _).trans (min_le_left _ _)))
    hd0 (hdle.trans ((min_le_left _ _).trans (min_le_left _ _))) (by linarith) hr12 hδ0
  let SwapRefl : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((tgReflX2D b_q).comp euc4SndCLM).prod euc4FstCLM)
  have hSR_apply : ∀ z : Euc4, SwapRefl z = euc2ProdToEuc4 (tgReflX2D b_q (euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1) :=
    fun _ => rfl
  have hSR_bij : Function.Bijective SwapRefl := by
    have hinj : Function.Injective SwapRefl := fun x y h => by
      rw [hSR_apply, hSR_apply] at h
      have hp := congrArg euc4ToEuc2Prod h
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
      have h1 : tgReflX2D b_q (euc4ToEuc2Prod x).2 = tgReflX2D b_q (euc4ToEuc2Prod y).2 := congrArg Prod.fst hp
      have h2 : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 := congrArg Prod.snd hp
      have h1' : (euc4ToEuc2Prod x).2 = (euc4ToEuc2Prod y).2 := by
        have := congrArg (tgReflX2D b_q) h1; rwa [tgReflX2D_invol, tgReflX2D_invol] at this
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
      congr 1; exact Prod.ext h2 h1'
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let A_sw : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_euc isOpen_univ (SwapRefl.contDiff (n := ∞)).contMDiff.contMDiffOn
      (fun z _ => by simpa [chartAt, Function.comp_def, SwapRefl.fderiv] using hSR_bij)
      hSR_bij.1.injOn (subset_univ _)
  have hC1ρ : C₁ * ρ_w ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₁)).mp (hρle.trans (min_le_right _ _)); linarith
  have hC2d : C₂ * d_thin ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp (hdle.trans (min_le_right _ _)); linarith
  have hAsw_box : ∀ z ∈ cdx25B_annulus,
      r_lo ≤ ‖(euc4ToEuc2Prod (A_sw.F z)).1‖ ∧ ‖(euc4ToEuc2Prod (A_sw.F z)).1‖ ≤ r_hi ∧
      ‖(euc4ToEuc2Prod (A_sw.F z)).2‖ ≤ 1 := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hAe_bd z hz; rw [hψ₁_0, sub_zero] at h1
    have hδ1 : δ_box ≤ r_1 - r_lo := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ_box ≤ r_hi - r_2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ_box ≤ 1 / 4 := min_le_right _ _
    change r_lo ≤ ‖tgReflX2D b_q (euc4ToEuc2Prod (A_euc.F z)).2‖ ∧
      ‖tgReflX2D b_q (euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ r_hi ∧ ‖(euc4ToEuc2Prod (A_euc.F z)).1‖ ≤ 1
    rw [tgReflX2D_norm]
    exact ⟨by linarith, by linarith, by linarith [max_le hC1ρ hC2d]⟩
  let U₀ := torusThickOpenDom ∩ torusNormalScale (1 / 2) ⁻¹' T_don.torusOpenDom
  obtain ⟨hU₀, hFcd, hFbij⟩ := cdx25B2_precomp_regular isOpen_torusThickOpenDom T_don.htor_open
    T_don.htor_cd T_don.htor_bij (contDiffOn_torusNormalScale (1 / 2))
    (fun _ hz => torusNormalScale_bijective_fderiv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hz)
  let U₁ := chordDomA3 ∩ torusChordMap ⁻¹' U₀
  obtain ⟨hU₁, hHcd, hHbij⟩ := cdx25B2_precomp_regular isOpen_chordDomA3 hU₀
    hFcd hFbij chordMap_smooth_A3 chordMap_bijective_fderiv_A3
  have hHalf : ∀ {z : Euc4}, z ∈ swarmFullThickTorus4D → torusNormalScale (1 / 2) z ∈ swarmFullThickTorus4D := by
    rintro _ ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
    rw [torusNormalScale_torusThickMap hθ hφ hv]
    exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith, rfl⟩
  have hmem_U₁ : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 → ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
      w ∈ U₁ ∧ torusChordMap w ∈ swarmFullThickTorus4D := fun w hq hv => by
    have hfull : torusChordMap w ∈ swarmFullThickTorus4D := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by change ‖(euc4ToEuc2Prod w).1‖ ≤ 1; linarith) hv
    exact ⟨⟨⟨by change ‖(euc4ToEuc2Prod w).1‖ < 1; linarith, by change ‖(euc4ToEuc2Prod w).2‖ < 3 / 2; linarith⟩,
      ⟨(swarmFullThickTorus4D_subset_openDom hfull).1, T_don.htor_dom_full (hHalf hfull)⟩⟩, hfull⟩
  have hH_inj : Set.InjOn H_don {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hf1 := (hmem_U₁ w₁ hw₁.1 hw₁.2).2; have hf2 := (hmem_U₁ w₂ hw₂.1 hw₂.2).2
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf1).1 (swarmFullThickTorus4D_subset_openDom hf2).1
      (T_don.htor_inj_full (hHalf hf1) (hHalf hf2) hEq)
    have hc1 := (torusChordInv_torusChordMap (w := w₁) (by linarith [hw₁.1]) (by linarith [hw₁.2])).2
    have hc2 := (torusChordInv_torusChordMap (w := w₂) (by linarith [hw₂.1]) (by linarith [hw₂.2])).2
    rw [← hc1, ← hc2, hcm]
  obtain ⟨hW_open, hW_cd, hW_bij⟩ := cdx25B2_precomp_regular A_sw.hU hU₁ hHcd hHbij
    (contMDiffOn_iff_contDiffOn.mp A_sw.hcd)
    (fun z hz => by simpa [chartAt, Function.comp_def] using A_sw.hbij z hz)
  let A : Cdx25B2RegularAnnulus M := {
    U := A_sw.U ∩ A_sw.F ⁻¹' U₁, F := H_don ∘ A_sw.F, hU := hW_open,
    hSub := fun z hz => ⟨A_sw.hSub hz, (hmem_U₁ _ ((hAsw_box z hz).2.1.trans hhi4.le) (hAsw_box z hz).2.2).1⟩,
    hcd := hW_cd, hbij := hW_bij,
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => A_sw.hinj hz₁ hz₂ (hH_inj
      ⟨(hAsw_box z₁ hz₁).2.1.trans hhi4.le, (hAsw_box z₁ hz₁).2.2⟩
      ⟨(hAsw_box z₂ hz₂).2.1.trans hhi4.le, (hAsw_box z₂ hz₂).2.2⟩ hEq) }
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    change H_don (SwapRefl (A_euc.F (handleToEuc4 q.1))) = _; rw [hAe_in q]
    have hsw : SwapRefl (euc2ProdToEuc4 (ψ₁ (ρ_w • q.1.2.1), r_1 • q.1.1.1)) =
        euc2ProdToEuc4 (r_1 • tgReflX2D b_q q.1.1.1, swP1MidJ_normReparam w_don (ρ_w • tgReflX2D b_w q.1.2.1)) := by
      rw [hSR_apply, euc4ToEuc2Prod_euc2ProdToEuc4, map_smul]; dsimp only [ψ₁]; rw [map_smul]
    rw [hsw]
    have hqn : ‖r_1 • tgReflX2D b_q q.1.1.1‖ < 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hr1_8
    have hun : ‖ρ_w • tgReflX2D b_w q.1.2.1‖ < 8 * w_don := by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
      have hρ4 : ρ_w ≤ 4 * w_don := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hq12 : ‖q.1.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2.2
      nlinarith only [hρ0, hρ4, hq12, hw0]
    exact swP1MidJ_parTorus_chord_eq_unitWidth T_don T_ref hqn hun
  · intro q
    change H_don (SwapRefl (A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hAe_out q, hSR_apply, euc4ToEuc2Prod_euc2ProdToEuc4, map_smul]; rfl
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨A_sw.F z, hAsw_box z hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hHalf (hmem_U₁ _ ((hAsw_box z hz).2.1.trans hhi4.le) (hAsw_box z hz).2.2).2, rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
    have hf1 := (hmem_U₁ _ ((hAsw_box z hz).2.1.trans hhi4.le) (hAsw_box z hz).2.2).2
    have hf2 := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hw
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf2).1 (swarmFullThickTorus4D_subset_openDom hf1).1
      (T_don.htor_inj_full (hHalf hf2) (hHalf hf1) hEq)
    rcases hw with ⟨⟨⟨θ, φ⟩, vw⟩, ⟨hp, _⟩, rfl⟩
    have hcd := torusChordInv_torusChordMap (w := A_sw.F z)
      (by linarith [(hAsw_box z hz).2.1]) (by linarith [(hAsw_box z hz).2.2])
    have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp vw.2)
    have hsq := torusChordInv_fst_norm_sq (hcm.symm ▸ hcd.1)
    rw [h1.1, h1.2.1, hcm, hcd.2] at hsq
    change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hp
    have hq_hi_z : ‖(euc4ToEuc2Prod (A_sw.F z)).1‖ ≤ r_hi := (hAsw_box z hz).2.1
    nlinarith only [hp, hsq, hq_hi_z, hhi4, norm_nonneg (euc4ToEuc2Prod (A_sw.F z)).1]

end UnitWidthReparam

#print axioms swP1MidJ_normReparam_norm_lt_one
#print axioms swP1MidJ_parTorus_chord_eq_unitWidth
#print axioms swP1MidJ_unitWidth_to_donorCircle_collar

end Poincare4DModern.Core
