/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_07_ActualPartnerTubeAndTwoFlankFingerPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_02_SimultaneousTwoFlankShellBridges4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` B-Partner Actual Stage-1 Torus Zero-Wall-Hit 2-Hit Finger Push & `#235` Exit Rims (`SwV3BGlue_06`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_06_BPartnerActualTorusFingerAndExitRims4D`)

Compact (`≤ 22 KB`), zero-overlap B-partner (`isB = true`) twin of `SwAlphaBody_07` on any actual
Stage-1 `.parallelTorus` handle `T_y = (S1.t k).torusMap j`, closing the `#429` / `#432` A/B
unified `#235` architecture with **ZERO `v6StepDKbB Qv` intersections** and **ZERO `parBdry` hits**
(even on B self-hits `x = y`!):

1. **`swV3BGlue06TorusDockBModel t_p`** (`t_p ∈ [-5/4, -3/4]`, `α_θ(z₁) = -19/16 + (25/6) * z₁`,
   `φ = rotAngle2D (t_p + z₀) torusBaseE0`, `v = (-z₂, z₃)`):
   - Total `θ`-span on `|z₁| < 3/4` is `25/4 = 6.25 < 2π` → globally `Set.InjOn`, `ContDiff ℝ ∞`,
     `Bijective fderiv`, `‖φ - e₀‖² > 1/4 > 1/16` (100% outside Stage-1 puncture and `basisA`),
     and `basisB` (`θ = torusAntiE0`) lies at `z₁ = 57/200 ∈ (-3/8, 3/8)` strictly inside the
     pushed plateau!
2. **`swV3BGlue06_goodTheta_of_flank`** & **`swV3BGlue06_torusDockB_chart_and_wallClear`**:
   - On BOTH flanks & side walls `|z₁| ∈ [3/8, 5/8]`, `α_θ(z₁) ∓ π ∈ [-π + 3/8, 7/16]` clears
     `s31cParTorusBadThetaCl` via compiled `SwP1Wire_02.swP1Wire02_goodTheta_of_mem_Icc`!
   - Everywhere with `1 < ‖(z₂, z₃)‖` and `|z₃| ≤ 1/2`, `s31cParTorusStripG (v₁) = -√(1 - v₁²) ≠ v₀`
     (`v₀² + v₁² > 1`) clears `v6StepDKbB Qv` via `s31c_stage1_parTorus_hit_bB_necessity`!
3. **`swV3BGlue06_model2HitFinger_flankSafe`** & **`swV3BGlue06_parB_actual_twoHitFinger_and_exitRims`**:
   - Builds the flank-preserving 4D 2-hit finger diffeomorphism `Φ_euc` (`|z₁ ± 1/2| < 1/8`
     invariant) and lifts it to a compactly-supported global `SmoothDiffeo4D M` `Φ_pushB` on `T_y`
     pushing the front sheet (`v₀ < -1`, `capB` side) cleanly across `T_y` (`basisB` at `z₁ = 57/200`)
     to `v₀ > +1` with **ZERO `v6StepDKbB Qv` hits on the ENTIRE 4D normal-framed pushed sheet**
     (`|s₁| ≤ 1/16, |s₂| < 3/4, |dv| ≤ 1/128, |v₂| ≤ 1/16`), **ZERO `T_y` hits outside the two
     excised flank ellipses**, AND **TWO mutually-disjoint full-framed `Cdx25B2RegularAnnulus M`
     `A_plus, A_minus`** landing literally on `T_y`'s `#235` exterior exit rims (`isB = true`, both
     in `swP1Wire02_goodTheta_of_mem_Icc`), ready for compiled `SwP1Wire_02` → `Sub24Prot_04D` →
     compiled `SwRSplice_03`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: B-Partner Torus Docking Model, Good-Theta Flanks & Strip-Wall Clearance -/

section BPartnerDockModel

/-- Affine `θ`-angle parameterization placing `basisB` (`θ = torusAntiE0`) at `s = 57/200 ∈ (-3/8, 3/8)`
while keeping BOTH side walls `|s| ∈ [3/8, 5/8]` inside `swP1Wire02_goodTheta_of_mem_Icc` and span `6.25 < 2π`. -/
def swV3BGlue06ThetaAng (s : ℝ) : ℝ := -(19 / 16 : ℝ) + (25 / 6 : ℝ) * s

/-- Model 4D B-partner Stage-1 torus docking chart at `φ`-center `t_p ∈ [-5/4, -3/4]`:
`z = ![s₁, s₂, w₁, w₂] ↦ torusThickMap (rot (α_θ s₂) (-e₀)) (rot (t_p + s₁) e₀) ![-w₁, w₂]`. -/
def swV3BGlue06TorusDockBModel (t_p : ℝ) (z : Euc4) : Euc4 :=
  torusThickMap
    (rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0)
    (rotAngle2D (t_p + z 0) torusBaseE0)
    (WithLp.toLp 2 ![-(z 2), z 3])

private lemma swV3BGlue06_rot_anti_eq_sub_pi (a : ℝ) :
    rotAngle2D a torusAntiE0 = rotAngle2D (a - Real.pi) torusBaseE0 := by
  ext i; fin_cases i <;>
    simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_sub_pi, Real.sin_sub_pi]

private lemma swV3BGlue06_rot_anti_eq_add_pi (a : ℝ) :
    rotAngle2D a torusAntiE0 = rotAngle2D (a + Real.pi) torusBaseE0 := by
  ext i; fin_cases i <;>
    simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add_pi, Real.sin_add_pi]

private lemma swV3BGlue06_rot_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma swV3BGlue06_rot_det_sin (t : ℝ) {u₀ : Euc 2} (hu : ‖u₀‖ = 1) :
    u₀ 0 * (rotAngle2D t u₀) 1 - u₀ 1 * (rotAngle2D t u₀) 0 = Real.sin t := by
  simp only [rotAngle2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u₀; rw [Fin.sum_univ_two, hu, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  calc u₀ 0 * (Real.sin t * u₀ 0 + Real.cos t * u₀ 1) -
        u₀ 1 * (Real.cos t * u₀ 0 - Real.sin t * u₀ 1)
      = Real.sin t * ((u₀ 0) ^ 2 + (u₀ 1) ^ 2) := by ring
    _ = Real.sin t := by rw [hsq, mul_one]

private lemma swV3BGlue06_rot_inj_lt_two_pi {u₀ : Euc 2} (hu : ‖u₀‖ = 1) {a b : ℝ}
    (hab : |a - b| < 2 * Real.pi) (hEq : rotAngle2D a u₀ = rotAngle2D b u₀) : a = b := by
  have hsub : rotAngle2D (a - b) u₀ = u₀ := by
    have h := congrArg (rotAngle2D (-b)) hEq
    rw [swV3BGlue06_rot_add, swV3BGlue06_rot_add, neg_add_cancel] at h
    have h0 : rotAngle2D 0 u₀ = u₀ := by ext i; fin_cases i <;> simp [rotAngle2D]
    rwa [h0, neg_add_eq_sub] at h
  have hcos : Real.cos (a - b) = 1 := by
    have h1 := congrArg (fun v : Euc 2 => ⟪u₀, v⟫) hsub
    have h2 : ⟪u₀, rotAngle2D (a - b) u₀⟫ = Real.cos (a - b) * ‖u₀‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Fin.sum_univ_two, rotAngle2D, Real.norm_eq_abs, sq_abs]; ring
    rw [h2, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h1; exact h1
  have hzero : ∀ x : ℝ, 0 ≤ x → x < 2 * Real.pi → Real.cos x = 1 → x = 0 := by
    intro x hx0 hx2pi hcx
    by_contra hxne
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxne)
    by_cases hpi : x ≤ Real.pi
    · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0, hpi⟩ hxpos
      rw [Real.cos_zero, hcx] at hlt; linarith
    · push Not at hpi
      have hu0 : 0 < 2 * Real.pi - x := by linarith
      have hupi : 2 * Real.pi - x ≤ Real.pi := by linarith
      have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0.le, hupi⟩ hu0
      have hcos2 : Real.cos (2 * Real.pi - x) = Real.cos x := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      rw [Real.cos_zero, hcos2, hcx] at hlt; linarith
  have hab0 : a - b = 0 := by
    by_cases h0 : 0 ≤ a - b
    · exact hzero (a - b) h0 (by rwa [abs_of_nonneg h0] at hab) hcos
    · push Not at h0
      have hneg := hzero (-(a - b)) (by linarith) (by rwa [abs_of_neg h0] at hab) (by rwa [Real.cos_neg])
      linarith
  linarith

/-- **Both B-Partner Flanks & Side Walls Clear `s31cParTorusBadThetaCl` (`swV3BGlue06_goodTheta_of_flank`)**:
Every `s` with `3/8 ≤ |s| ≤ 5/8` maps `rotAngle2D (swV3BGlue06ThetaAng s) torusAntiE0` strictly
outside `s31cParTorusBadThetaCl` (via compiled `SwP1Wire_02.swP1Wire02_goodTheta_of_mem_Icc`)! -/
theorem swV3BGlue06_goodTheta_of_flank {s : ℝ} (hlo : 3 / 8 ≤ |s|) (hhi : |s| ≤ 5 / 8) :
    (⟨rotAngle2D (swV3BGlue06ThetaAng s) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) ∉
      s31cParTorusBadThetaCl := by
  have hpi3 := Real.pi_gt_three
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  by_cases hs0 : 0 ≤ s
  · rw [abs_of_nonneg hs0] at hlo hhi
    have hgood := swP1Wire02_goodTheta_of_mem_Icc (t := swV3BGlue06ThetaAng s - Real.pi)
      (by unfold swV3BGlue06ThetaAng; linarith) (by unfold swV3BGlue06ThetaAng; linarith)
    have hpt : (⟨rotAngle2D (swV3BGlue06ThetaAng s) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) =
        ⟨rotAngle2D (swV3BGlue06ThetaAng s - Real.pi) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ :=
      Subtype.ext (swV3BGlue06_rot_anti_eq_sub_pi _)
    rwa [hpt]
  · push Not at hs0
    rw [abs_of_neg hs0] at hlo hhi
    have hgood := swP1Wire02_goodTheta_of_mem_Icc (t := swV3BGlue06ThetaAng s + Real.pi)
      (by unfold swV3BGlue06ThetaAng; linarith) (by unfold swV3BGlue06ThetaAng; linarith)
    have hpt : (⟨rotAngle2D (swV3BGlue06ThetaAng s) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) =
        ⟨rotAngle2D (swV3BGlue06ThetaAng s + Real.pi) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ :=
      Subtype.ext (swV3BGlue06_rot_anti_eq_add_pi _)
    rwa [hpt]

/-- Any exterior normal vector `1 < ‖v‖` with `|v 1| ≤ 1/2` strictly avoids the `b_B` wall curve
`v 0 = s31cParTorusStripG (v 1)` (since `s31cParTorusStripG (v 1) = -√(1 - v 1²)` forces `‖v‖ = 1`). -/
lemma swV3BGlue06_stripG_ne_of_norm_gt_one {v : Euc 2} (hv1 : 1 < ‖v‖) (hy : |v 1| ≤ 1 / 2) :
    v 0 ≠ s31cParTorusStripG (v 1) := by
  intro hEq
  rw [s31cParTorusStripG_eq_neg_sqrt] at hEq
  have hy2 : (v 1) ^ 2 ≤ 1 / 4 := by rw [← sq_abs (v 1)]; nlinarith [abs_nonneg (v 1)]
  have hst : Real.smoothTransition (4 * (v 1) ^ 2 - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [hst, sub_zero, mul_one] at hEq
  have hv0_sq : (v 0) ^ 2 = 1 - (v 1) ^ 2 := by
    rw [hEq, neg_sq, Real.sq_sqrt (by linarith)]
  have hnorm_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; linarith
  nlinarith [norm_nonneg v]

/-- **Model B-Partner Torus Docking Chart Regularity (`swV3BGlue06_torusDockBModel_regular`)**:
Open domain `U₀ = {|z 0| < 1/2, |z 1| < 3/4, ‖(z 2, z 3)‖ < 3/2}`, global `C^∞`, `torusThickOpenDom`,
pointwise `Bijective fderiv`, and global `Set.InjOn` (via total `θ`-span `25/4 = 6.25 < 2π`)! -/
theorem swV3BGlue06_torusDockBModel_regular (t_p : ℝ) :
    let U₀ : Set Euc4 := {z : Euc4 | |z 0| < 1 / 2 ∧ |z 1| < 3 / 4 ∧ ‖euc4SndCLM z‖ < 3 / 2}
    IsOpen U₀ ∧
    ContDiffOn ℝ ∞ (swV3BGlue06TorusDockBModel t_p) U₀ ∧
    (∀ z ∈ U₀, swV3BGlue06TorusDockBModel t_p z ∈ torusThickOpenDom) ∧
    (∀ z ∈ U₀, Function.Bijective (fderiv ℝ (swV3BGlue06TorusDockBModel t_p) z)) ∧
    Set.InjOn (swV3BGlue06TorusDockBModel t_p) U₀ := by
  intro U₀
  have hU₀_open : IsOpen U₀ :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hrot_cd : ∀ (α : Euc4 → ℝ) (u₀ : Euc 2), ContDiff ℝ ∞ α →
      ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (α z) u₀) := fun α u₀ hα => by
    have hEq : (fun z : Euc4 => rotAngle2D (α z) u₀) = fun z =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![Real.cos (α z) * u₀ 0 - Real.sin (α z) * u₀ 1,
            Real.sin (α z) * u₀ 0 + Real.cos (α z) * u₀ 1] := by
      funext z; ext i; fin_cases i <;> rfl
    rw [hEq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact ((Real.contDiff_cos.comp hα).mul contDiff_const).sub
            ((Real.contDiff_sin.comp hα).mul contDiff_const)
        · exact ((Real.contDiff_sin.comp hα).mul contDiff_const).add
            ((Real.contDiff_cos.comp hα).mul contDiff_const))
  have htm_cd : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => torusThickMap p.1.1 p.1.2 p.2) := by
    unfold torusThickMap
    exact euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const.add (contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd))).smul
          (contDiff_fst.comp contDiff_fst)).prodMk
       ((contDiff_const.add (contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))).smul
          (contDiff_snd.comp contDiff_fst)))
  have hv_cd : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![-(z 2), z 3] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exact (hcoord 2).neg; exact hcoord 3)
  have hcd : ContDiff ℝ ∞ (swV3BGlue06TorusDockBModel t_p) := by
    refine htm_cd.comp (((hrot_cd _ _ (contDiff_const.add (contDiff_const.mul (hcoord 1)))).prodMk
      (hrot_cd _ _ (contDiff_const.add (hcoord 0)))).prodMk hv_cd)
  have hInvPart (z : Euc4) (hz : z ∈ U₀) :
      swV3BGlue06TorusDockBModel t_p z ∈ torusThickOpenDom ∧
      torusThickInvTheta (swV3BGlue06TorusDockBModel t_p z) =
        rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0 ∧
      torusThickInvPhi (swV3BGlue06TorusDockBModel t_p z) =
        rotAngle2D (t_p + z 0) torusBaseE0 ∧
      torusThickInvV (swV3BGlue06TorusDockBModel t_p z) = WithLp.toLp 2 ![-(z 2), z 3] := by
    have hθn : ‖rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusAntiE0]
    have hφn : ‖rotAngle2D (t_p + z 0) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    let v : Euc 2 := WithLp.toLp 2 ![-(z 2), z 3]
    have hv0 : |v 0| < 2 := by
      change |-(z 2)| < 2; rw [abs_neg]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0).trans_lt hz.2.2).trans (by norm_num)
    have hv1 : |v 1| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans_lt hz.2.2).trans (by norm_num)
    obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθn hφn hv0 hv1
    exact ⟨hdom, h1, h2, h3⟩
  have hInj : Set.InjOn (swV3BGlue06TorusDockBModel t_p) U₀ := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hp₁ := hInvPart z₁ hz₁; have hp₂ := hInvPart z₂ hz₂
    have hθ_eq : rotAngle2D (swV3BGlue06ThetaAng (z₁ 1)) torusAntiE0 =
        rotAngle2D (swV3BGlue06ThetaAng (z₂ 1)) torusAntiE0 := by
      rw [← hp₁.2.1, ← hp₂.2.1, hEq]
    have hφ_eq : rotAngle2D (t_p + z₁ 0) torusBaseE0 = rotAngle2D (t_p + z₂ 0) torusBaseE0 := by
      rw [← hp₁.2.2.1, ← hp₂.2.2.1, hEq]
    have hv_eq : (WithLp.toLp 2 ![-(z₁ 2), z₁ 3] : Euc 2) = WithLp.toLp 2 ![-(z₂ 2), z₂ 3] := by
      rw [← hp₁.2.2.2, ← hp₂.2.2.2, hEq]
    have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hθ_ang := swV3BGlue06_rot_inj_lt_two_pi norm_torusAntiE0 (by
      unfold swV3BGlue06ThetaAng
      have hdiff : -(19 / 16 : ℝ) + 25 / 6 * z₁ 1 - (-(19 / 16) + 25 / 6 * z₂ 1) =
          (25 / 6 : ℝ) * (z₁ 1 - z₂ 1) := by ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25 / 6)]
      have hsub : |z₁ 1 - z₂ 1| < 3 / 2 := by
        linarith [abs_sub (z₁ 1) (z₂ 1), hz₁.2.1, hz₂.2.1]
      nlinarith) hθ_eq
    have hφ_ang := swV3BGlue06_rot_inj_lt_two_pi norm_torusBaseE0 (by
      have hdiff : (t_p + z₁ 0) - (t_p + z₂ 0) = z₁ 0 - z₂ 0 := by ring
      rw [hdiff]; linarith [abs_sub (z₁ 0) (z₂ 0), hz₁.1, hz₂.1]) hφ_eq
    have hz0 : z₁ 0 = z₂ 0 := by linarith
    have hz1 : z₁ 1 = z₂ 1 := by unfold swV3BGlue06ThetaAng at hθ_ang; linarith
    have hz2 : z₁ 2 = z₂ 2 := by
      have h := congrArg (fun v : Euc 2 => v 0) hv_eq; simp at h; linarith
    have hz3 : z₁ 3 = z₂ 3 := by
      have h := congrArg (fun v : Euc 2 => v 1) hv_eq; simpa using h
    ext i; fin_cases i <;> assumption
  have hBij : ∀ z ∈ U₀, Function.Bijective (fderiv ℝ (swV3BGlue06TorusDockBModel t_p) z) := by
    intro z hz
    let u_θ : Euc 2 := rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0
    let u_φ : Euc 2 := rotAngle2D (t_p + z 0) torusBaseE0
    have huθ : ‖u_θ‖ = 1 := by dsimp only [u_θ]; rw [norm_rotAngle2D, norm_torusAntiE0]
    have huφ : ‖u_φ‖ = 1 := by dsimp only [u_φ]; rw [norm_rotAngle2D, norm_torusBaseE0]
    let F_inv : Euc4 → Euc4 := fun w =>
      let θ := torusThickInvTheta w
      let φ := torusThickInvPhi w
      let v := torusThickInvV w
      WithLp.toLp 2 ![
        z 0 + Real.arcsin (u_φ 0 * φ 1 - u_φ 1 * φ 0),
        z 1 + (6 / 25 : ℝ) * Real.arcsin (u_θ 0 * θ 1 - u_θ 1 * θ 0),
        -(v 0), v 1]
    let W_loc : Set Euc4 := U₀ ∩ {y : Euc4 | |y 0 - z 0| < 1 / 8 ∧ |y 1 - z 1| < 1 / 8}
    have hW_open : IsOpen W_loc :=
      hU₀_open.inter ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.sub continuous_const).abs
        continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const).abs
          continuous_const))
    have hz_W : z ∈ W_loc := ⟨hz, by simp, by simp⟩
    have hLeft_loc : ∀ y ∈ W_loc, F_inv (swV3BGlue06TorusDockBModel t_p y) = y := fun y hy => by
      have hp := hInvPart y hy.1
      have hpi := Real.pi_gt_three
      have hφ_rot : rotAngle2D (t_p + y 0) torusBaseE0 = rotAngle2D (y 0 - z 0) u_φ := by
        dsimp only [u_φ]; rw [swV3BGlue06_rot_add]; congr 1; ring
      have hθ_rot : rotAngle2D (swV3BGlue06ThetaAng (y 1)) torusAntiE0 =
          rotAngle2D ((25 / 6 : ℝ) * (y 1 - z 1)) u_θ := by
        dsimp only [u_θ]; rw [swV3BGlue06_rot_add]; unfold swV3BGlue06ThetaAng; congr 1; ring
      dsimp only [F_inv]
      rw [hp.2.1, hp.2.2.1, hp.2.2.2, hφ_rot, hθ_rot,
        swV3BGlue06_rot_det_sin _ huφ, swV3BGlue06_rot_det_sin _ huθ]
      have h0_lt := abs_lt.mp hy.2.1
      have h1_lt := abs_lt.mp hy.2.2
      rw [Real.arcsin_sin (by linarith) (by linarith), Real.arcsin_sin (by linarith) (by linarith)]
      ext i; fin_cases i
      · simp
      · simp; ring
      · simp
      · simp
    have hdom_z : swV3BGlue06TorusDockBModel t_p z ∈ torusThickOpenDom := (hInvPart z hz).1
    have hth_d : DifferentiableAt ℝ torusThickInvTheta (swV3BGlue06TorusDockBModel t_p z) :=
      ((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hdom_z)).differentiableAt (by simp)
    have hph_d : DifferentiableAt ℝ torusThickInvPhi (swV3BGlue06TorusDockBModel t_p z) :=
      (((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hdom_z)).differentiableAt (by simp)
    have hv_d : DifferentiableAt ℝ torusThickInvV (swV3BGlue06TorusDockBModel t_p z) :=
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hdom_z)).differentiableAt (by simp)
    have hφ_arg0 : u_φ 0 * torusThickInvPhi (swV3BGlue06TorusDockBModel t_p z) 1 -
        u_φ 1 * torusThickInvPhi (swV3BGlue06TorusDockBModel t_p z) 0 = 0 := by
      rw [(hInvPart z hz).2.2.1]; change u_φ 0 * u_φ 1 - u_φ 1 * u_φ 0 = 0; ring
    have hθ_arg0 : u_θ 0 * torusThickInvTheta (swV3BGlue06TorusDockBModel t_p z) 1 -
        u_θ 1 * torusThickInvTheta (swV3BGlue06TorusDockBModel t_p z) 0 = 0 := by
      rw [(hInvPart z hz).2.1]; change u_θ 0 * u_θ 1 - u_θ 1 * u_θ 0 = 0; ring
    have hInv_d : DifferentiableAt ℝ F_inv (swV3BGlue06TorusDockBModel t_p z) := by
      have haφ : DifferentiableAt ℝ (fun w => u_φ 0 * torusThickInvPhi w 1 - u_φ 1 * torusThickInvPhi w 0) _ :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp _ hph_d).const_mul _).sub
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp _ hph_d).const_mul _)
      have haθ : DifferentiableAt ℝ (fun w => u_θ 0 * torusThickInvTheta w 1 - u_θ 1 * torusThickInvTheta w 0) _ :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp _ hth_d).const_mul _).sub
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp _ hth_d).const_mul _)
      have hs0 := (Real.hasDerivAt_arcsin (by rw [hφ_arg0]; norm_num)
        (by rw [hφ_arg0]; norm_num)).differentiableAt.comp _ haφ
      have hs1 := (Real.hasDerivAt_arcsin (by rw [hθ_arg0]; norm_num)
        (by rw [hθ_arg0]; norm_num)).differentiableAt.comp _ haθ
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp _
        (differentiableAt_pi.mpr fun i => by
          fin_cases i
          · exact (differentiableAt_const _).add hs0
          · exact (differentiableAt_const _).add (hs1.const_mul _)
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp _ hv_d).neg
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp _ hv_d)
    have hev : F_inv ∘ swV3BGlue06TorusDockBModel t_p =ᶠ[𝓝 z] id :=
      Filter.Eventually.mono (hW_open.mem_nhds hz_W) hLeft_loc
    have hcomp : fderiv ℝ F_inv (swV3BGlue06TorusDockBModel t_p z) ∘L
        fderiv ℝ (swV3BGlue06TorusDockBModel t_p) z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hInv_d (hcd.differentiable (by simp) z), hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (swV3BGlue06TorusDockBModel t_p) z) :=
      Function.LeftInverse.injective fun v => by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨hU₀_open, hcd.contDiffOn, fun z hz => (hInvPart z hz).1, hBij, hInj⟩

end BPartnerDockModel

/-! ## Section 2: Flank-Preserving 4D Model 2-Hit Finger Diffeomorphism -/

section FlankPreservingFinger

/-- **Flank-Preserving 4D 2-Hit Finger-Push Diffeomorphism (`swV3BGlue06_model2HitFinger_flankSafe`)**:
Explicit concrete-parameter instantiation of `SwBBPush_01`'s 4-step engine (`σ`, `Φ_st`, `τ_pos`, `τ_neg`)
at `R = 9/8, R₁ = 17/16, ρ₁ = 1/16, r_a = 1/8, R_b = 35/32, R_c = 9/8` that additionally exposes:
1. Strict invariance of BOTH flank strips `|z 1 ± 1/2| < 1/8` under `Φ` (all `z : Euc4`);
2. Full 4D normal-fiber plateau push on `|s₁| ≤ 1/16, |s₂| ≤ 3/8, |dv| ≤ 1/128, |v₂| ≤ 1/16`! -/
theorem swV3BGlue06_model2HitFinger_flankSafe :
    ∃ Φ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ z : Euc4, 1 / 8 ≤ |z 0| ∨ 5 / 8 ≤ |z 1| ∨ 73 / 64 ≤ |z 2| ∨ 9 / 8 ≤ |z 3| →
        Φ z = z ∧ Φ.symm z = z) ∧
      (∀ z : Euc4, |z 1 - 1 / 2| < 1 / 8 → |Φ z 1 - 1 / 2| < 1 / 8) ∧
      (∀ z : Euc4, |z 1 + 1 / 2| < 1 / 8 → |Φ z 1 + 1 / 2| < 1 / 8) ∧
      (∀ s₁ s₂ dv v₂ : ℝ, |s₁| ≤ 1 / 16 → |s₂| ≤ 3 / 8 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
        Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
          WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂]) ∧
      (∀ s₂ v₂ : ℝ, |s₂ - 1 / 2| ≤ 17 / 144 → |v₂| ≤ 1 / 16 →
        Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) =
          WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 9 * (s₂ - 1 / 2), (35 / 2 : ℝ) * v₂]) ∧
      (∀ s₂ v₂ : ℝ, |s₂ + 1 / 2| ≤ 17 / 144 → |v₂| ≤ 1 / 16 →
        Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) =
          WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(9 * (s₂ + 1 / 2)), (35 / 2 : ℝ) * v₂]) ∧
      (∀ s₂ v₂ : ℝ, |v₂| ≤ 1 / 16 →
        (17 / 144 < |s₂ - 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
        (17 / 144 < |s₂ + 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
        (17 / 16 : ℝ) ^ 2 < (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) 2) ^ 2 +
          (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) 3) ^ 2) := by
  have hproj (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  -- Step 1: `z 2`-shear `σ` (`a_σ = 145/128`, `b_σ = 73/64`, `shift = -9/4`, `δ_f = 1/72`).
  let χ₁ : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * swBBPushS2Bump (1 / 72) (z 1) *
      swBBPushPlateau1D (1 / 8) (1 / 2) (z 3)
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ :=
    (((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      ((swBBPushS2Bump_contDiff _).comp (hproj 1))).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 3))
  have hχ₁_bd : ∀ z : Euc4, |χ₁ z| ≤ 1 := fun z => by
    have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
    have h1 := swBBPushS2Bump_bounds (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) (z 1)
    have h3 := swBBPushPlateau1D_bounds (1 / 8) (1 / 2) (z 3)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg h0.1 h1.1) h3.1)]
    exact (mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq (by norm_num)
  obtain ⟨σ, hσ_cd, hσ_symm, hσ_oth, hσ_fix, hσ_lin⟩ :=
    swBBPush_kStep_coordShift4D 2 hχ₁_cd (fun z t => by simp [χ₁, EuclideanSpace.single]) hχ₁_bd
      (a := 145 / 128) (b := 73 / 64) (by norm_num) (by norm_num) (-(9 / 4 : ℝ))
  -- Step 2: `z 3`-stretch `Φ_st` on both flanks (`lam = 2/35`, `R_b = 35/32`, `R_c = 9/8`).
  let flCut : ℝ → ℝ := fun s =>
    swBBPushPlateau1D (35 / 288) (1 / 8) (s - 1 / 2) + swBBPushPlateau1D (35 / 288) (1 / 8) (s + 1 / 2)
  have hflCut_bd (s : ℝ) : 0 ≤ flCut s ∧ flCut s ≤ 1 := by
    have hp := swBBPushPlateau1D_bounds (35 / 288) (1 / 8) (s - 1 / 2)
    have hn := swBBPushPlateau1D_bounds (35 / 288) (1 / 8) (s + 1 / 2)
    refine ⟨add_nonneg hp.1 hn.1, ?_⟩
    by_cases h : |s - 1 / 2| < 1 / 8
    · have h2 : (1 / 8 : ℝ) ≤ |s + 1 / 2| := by
        have := (abs_lt.mp h).1; rw [abs_of_pos (by linarith)]; linarith
      dsimp only [flCut]
      rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) h2, add_zero]; exact hp.2
    · dsimp only [flCut]
      rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) (not_lt.mp h), zero_add]; exact hn.2
  let β₂ : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * flCut (z 1) * swBBPushPlateau1D (9 / 8) (73 / 64) (z 2)
  have hβ₂_cd : ContDiff ℝ ∞ β₂ :=
    (((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      (((swBBPushPlateau1D_contDiff _ _).comp ((hproj 1).sub contDiff_const)).add
        ((swBBPushPlateau1D_contDiff _ _).comp ((hproj 1).add contDiff_const)))).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 2))
  have hβ₂_bd (z : Euc4) : 0 ≤ β₂ z ∧ β₂ z ≤ 1 := by
    have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
    have h1 := hflCut_bd (z 1)
    have h2 := swBBPushPlateau1D_bounds (9 / 8) (73 / 64) (z 2)
    exact ⟨mul_nonneg (mul_nonneg h0.1 h1.1) h2.1,
      (mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h2.2 h2.1 (by norm_num)).trans_eq (by norm_num)⟩
  obtain ⟨Φ_st, hst_cd, hst_symm, hst_oth, hst_fix, hst_lin⟩ :=
    swBBPush_v2Stretch4D hβ₂_cd (fun z t => by simp [β₂, EuclideanSpace.single]) hβ₂_bd
      (lam := 2 / 35) (R_b := 35 / 32) (R_c := 9 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Step 3: Flank `z 1`-straightening shears `τ_pos` (at `+1/2`) and `τ_neg` (at `-1/2`).
  let χ_p0 : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * swBBPushPlateau1D (17 / 16) (73 / 64) (z 2) *
      swBBPushPlateau1D (35 / 32) (9 / 8) (z 3) * (z 2 / (73 / 64))
  have hχp0_cd : ContDiff ℝ ∞ χ_p0 :=
    ((((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 2))).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 3))).mul ((hproj 2).div_const _)
  have hχp0_bd (z : Euc4) : |χ_p0 z| ≤ 1 := by
    by_cases h2 : 73 / 64 ≤ |z 2|
    · simp [χ_p0, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 17 / 16) (by norm_num) h2]
    · push Not at h2
      have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
      have h1 := swBBPushPlateau1D_bounds (17 / 16) (73 / 64) (z 2)
      have h3 := swBBPushPlateau1D_bounds (35 / 32) (9 / 8) (z 3)
      have hdiv : |z 2 / (73 / 64)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 73 / 64)]; linarith
      dsimp only [χ_p0]
      rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h0.1 h1.1) h3.1)]
      exact (mul_le_mul ((mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq
        (by norm_num)) hdiv (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  obtain ⟨τp0, hτp0_cd, hτp0_symm, hτp0_oth, hτp0_fix, hτp0_lin⟩ :=
    swBBPush_kStep_coordShift4D 1 hχp0_cd (fun z t => by simp [χ_p0, EuclideanSpace.single]) hχp0_bd
      (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) (-(73 / 576 : ℝ))
  obtain ⟨τn0, hτn0_cd, hτn0_symm, hτn0_oth, hτn0_fix, hτn0_lin⟩ :=
    swBBPush_kStep_coordShift4D 1 hχp0_cd (fun z t => by simp [χ_p0, EuclideanSpace.single]) hχp0_bd
      (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) (73 / 576 : ℝ)
  let mkShift : ℝ → (Euc4 ≃ₜ Euc4) := fun c =>
    { toFun := fun z => z + c • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
      invFun := fun z => z - c • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := continuous_id.add continuous_const
      continuous_invFun := continuous_id.sub continuous_const }
  let T_pos := mkShift (-(1 / 2 : ℝ))
  let T_neg := mkShift (1 / 2 : ℝ)
  let τ_pos : Euc4 ≃ₜ Euc4 := (T_pos.trans τp0).trans T_pos.symm
  let τ_neg : Euc4 ≃ₜ Euc4 := (T_neg.trans τn0).trans T_neg.symm
  let Φ : Euc4 ≃ₜ Euc4 := ((σ.trans Φ_st).trans τ_pos).trans τ_neg
  have hT_cd (c : ℝ) : ContDiff ℝ ∞ (mkShift c) := contDiff_id.add contDiff_const
  have hT_symm (c : ℝ) : ContDiff ℝ ∞ (mkShift c).symm := contDiff_id.sub contDiff_const
  have hτp_fix (z : Euc4) (hz : 1 / 8 ≤ |z 0| ∨ 1 / 8 ≤ |z 1 - 1 / 2| ∨ 73 / 64 ≤ |z 2| ∨ 9 / 8 ≤ |z 3|) :
      τ_pos z = z ∧ τ_pos.symm z = z := by
    have hcond : χ_p0 (T_pos z) = 0 ∨ (1 / 8 : ℝ) ≤ |(T_pos z) 1| := by
      have h0 : (T_pos z) 0 = z 0 := by simp [T_pos, mkShift, EuclideanSpace.single]
      have h1 : (T_pos z) 1 = z 1 - 1 / 2 := by simp [T_pos, mkShift, EuclideanSpace.single]; ring
      have h2 : (T_pos z) 2 = z 2 := by simp [T_pos, mkShift, EuclideanSpace.single]
      have h3 : (T_pos z) 3 = z 3 := by simp [T_pos, mkShift, EuclideanSpace.single]
      rcases hz with h | h | h | h
      · left; dsimp only [χ_p0]
        rw [h0, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
      · right; rwa [h1]
      · left; dsimp only [χ_p0]
        rw [h2, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 17 / 16) (by norm_num) h]; ring
      · left; dsimp only [χ_p0]
        rw [h3, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 32) (by norm_num) h]; ring
    obtain ⟨h1, h2⟩ := hτp0_fix (T_pos z) hcond
    exact ⟨by change T_pos.symm (τp0 (T_pos z)) = z; rw [h1, T_pos.symm_apply_apply],
           by change T_pos.symm (τp0.symm (T_pos z)) = z; rw [h2, T_pos.symm_apply_apply]⟩
  have hτn_fix (z : Euc4) (hz : 1 / 8 ≤ |z 0| ∨ 1 / 8 ≤ |z 1 + 1 / 2| ∨ 73 / 64 ≤ |z 2| ∨ 9 / 8 ≤ |z 3|) :
      τ_neg z = z ∧ τ_neg.symm z = z := by
    have hcond : χ_p0 (T_neg z) = 0 ∨ (1 / 8 : ℝ) ≤ |(T_neg z) 1| := by
      have h0 : (T_neg z) 0 = z 0 := by simp [T_neg, mkShift, EuclideanSpace.single]
      have h1 : (T_neg z) 1 = z 1 + 1 / 2 := by simp [T_neg, mkShift, EuclideanSpace.single]
      have h2 : (T_neg z) 2 = z 2 := by simp [T_neg, mkShift, EuclideanSpace.single]
      have h3 : (T_neg z) 3 = z 3 := by simp [T_neg, mkShift, EuclideanSpace.single]
      rcases hz with h | h | h | h
      · left; dsimp only [χ_p0]
        rw [h0, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
      · right; rwa [h1]
      · left; dsimp only [χ_p0]
        rw [h2, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 17 / 16) (by norm_num) h]; ring
      · left; dsimp only [χ_p0]
        rw [h3, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 32) (by norm_num) h]; ring
    obtain ⟨h1, h2⟩ := hτn0_fix (T_neg z) hcond
    exact ⟨by change T_neg.symm (τn0 (T_neg z)) = z; rw [h1, T_neg.symm_apply_apply],
           by change T_neg.symm (τn0.symm (T_neg z)) = z; rw [h2, T_neg.symm_apply_apply]⟩
  have hτ_keep (z : Euc4) (k : Fin 4) (hk : k ≠ 1) : (τ_neg (τ_pos z)) k = z k := by
    have h1 (w : Euc4) : (τ_pos w) k = w k := by
      change (τp0 (T_pos w) - (-(1 / 2 : ℝ)) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) k = w k
      rw [PiLp.sub_apply, hτp0_oth _ k hk]; simp [T_pos, mkShift, EuclideanSpace.single, hk]
    have h2 (w : Euc4) : (τ_neg w) k = w k := by
      change (τn0 (T_neg w) - (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) k = w k
      rw [PiLp.sub_apply, hτn0_oth _ k hk]; simp [T_neg, mkShift, EuclideanSpace.single, hk]
    rw [h2, h1]
  have hσ_sheet (s₁ s₂ dv v₂ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 128) (hv₂ : |v₂| ≤ 1 / 16) :
      σ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
        WithLp.toLp 2 ![s₁, s₂, (9 / 8 + dv) - (9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂, v₂] := by
    let z0 : Euc4 := WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]
    have hχ : χ₁ z0 = swBBPushS2Bump (1 / 72) s₂ := by
      have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) hs₁
      have hp3 := swBBPushPlateau1D_one_of_le (a := 1 / 8) (b := 1 / 2) (by norm_num) (by norm_num)
        (hv₂.trans (by norm_num))
      have hz0_0 : z0 0 = s₁ := rfl
      have hz0_1 : z0 1 = s₂ := rfl
      have hz0_3 : z0 3 = v₂ := rfl
      dsimp only [χ₁]; rw [hz0_0, hz0_1, hz0_3, hp0, hp3, one_mul, mul_one]
    have hb := swBBPushS2Bump_bounds (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) s₂
    have hlin := hσ_lin z0 (by
      change |9 / 8 + dv| ≤ 145 / 128; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩)
      (by rw [hχ]; change |9 / 8 + dv + -(9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂| ≤ 145 / 128
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1, hb.2], by linarith [(abs_le.mp hdv).2, hb.1]⟩)
    rw [hlin, hχ]; ext k; fin_cases k <;> (simp [z0, EuclideanSpace.single]; try ring)
  have hσ_sheet0 (s₂ v₂ : ℝ) (hv₂ : |v₂| ≤ 1 / 16) :
      σ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) =
        WithLp.toLp 2 ![(0 : ℝ), s₂, (9 / 8 : ℝ) - (9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂, v₂] := by
    simpa using hσ_sheet 0 s₂ 0 v₂ (by norm_num) (by norm_num) hv₂
  refine ⟨Φ,
    ((hT_symm _).comp (hτn0_cd.comp (hT_cd _))).comp (((hT_symm _).comp (hτp0_cd.comp (hT_cd _))).comp (hst_cd.comp hσ_cd)),
    hσ_symm.comp (hst_symm.comp (((hT_symm _).comp (hτp0_symm.comp (hT_cd _))).comp ((hT_symm _).comp (hτn0_symm.comp (hT_cd _))))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Support outside `B_supp`:
    intro z hz
    have h1 := hσ_fix z (by
      rcases hz with h | h | h | h
      · left; dsimp only [χ₁]
        rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
      · left; dsimp only [χ₁]
        rw [swBBPushS2Bump_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) h]; ring
      · right; exact h
      · left; dsimp only [χ₁]
        rw [swBBPushPlateau1D_zero_of_ge (a := 1 / 8) (b := 1 / 2) (by norm_num) (by norm_num) (by linarith)]; ring)
    have h2 := hst_fix z (by
      rcases hz with h | h | h | h
      · left; dsimp only [β₂]
        rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
      · left
        have hp : (1 / 8 : ℝ) ≤ |z 1 - 1 / 2| := by
          rcases le_abs.mp h with h' | h'
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        have hn : (1 / 8 : ℝ) ≤ |z 1 + 1 / 2| := by
          rcases le_abs.mp h with h' | h'
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        dsimp only [β₂, flCut]
        rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hp,
          swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hn]; ring
      · left; dsimp only [β₂]
        rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring
      · right; exact h)
    have h3 := hτp_fix z (by
      rcases hz with h | h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ?_)
        rcases le_abs.mp h with h' | h'
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
    have h4 := hτn_fix z (by
      rcases hz with h | h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ?_)
        rcases le_abs.mp h with h' | h'
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
    exact ⟨by change τ_neg (τ_pos (Φ_st (σ z))) = z; rw [h1.1, h2.1, h3.1, h4.1],
           by change σ.symm (Φ_st.symm (τ_pos.symm (τ_neg.symm z))) = z; rw [h4.2, h3.2, h2.2, h1.2]⟩
  · -- Flank strip `|z 1 - 1/2| < 1/8` invariance:
    intro z hz
    set w := Φ_st (σ z)
    have hw1 : w 1 = z 1 := (hst_oth _ 1 (by decide)).trans (hσ_oth z 1 (by decide))
    have hwp : |τ_pos w 1 - 1 / 2| < 1 / 8 := by
      by_contra! hge
      have hfix := (hτp_fix (τ_pos w) (Or.inr (Or.inl hge))).2
      rw [τ_pos.symm_apply_apply] at hfix
      rw [← hfix, hw1] at hge; linarith
    have hwn : (1 / 8 : ℝ) ≤ |τ_pos w 1 + 1 / 2| := by
      have := (abs_lt.mp hwp).1; rw [abs_of_pos (by linarith)]; linarith
    change |τ_neg (τ_pos w) 1 - 1 / 2| < 1 / 8
    rw [(hτn_fix _ (Or.inr (Or.inl hwn))).1]; exact hwp
  · -- Flank strip `|z 1 + 1/2| < 1/8` invariance:
    intro z hz
    set w := Φ_st (σ z)
    have hw1 : w 1 = z 1 := (hst_oth _ 1 (by decide)).trans (hσ_oth z 1 (by decide))
    have hwp_ge : (1 / 8 : ℝ) ≤ |w 1 - 1 / 2| := by
      have := (abs_lt.mp (hw1.symm ▸ hz)).2; rw [abs_of_neg (by linarith)]; linarith
    have hτp_eq : τ_pos w = w := (hτp_fix w (Or.inr (Or.inl hwp_ge))).1
    change |τ_neg (τ_pos w) 1 + 1 / 2| < 1 / 8; rw [hτp_eq]
    by_contra! hge
    have hfix := (hτn_fix (τ_neg w) (Or.inr (Or.inl hge))).2
    rw [τ_neg.symm_apply_apply] at hfix
    rw [← hfix, hw1] at hge; linarith
  · -- Full 4D normal-fiber plateau push on `|s₁| ≤ 1/16, |s₂| ≤ 3/8, |dv| ≤ 1/128, |v₂| ≤ 1/16`:
    intro s₁ s₂ dv v₂ hs₁ hs₂ hdv hv₂
    change τ_neg (τ_pos (Φ_st (σ _))) = _
    rw [hσ_sheet s₁ s₂ dv v₂ hs₁ hdv hv₂, swBBPushS2Bump_one_of_le (by norm_num) (by norm_num) hs₂]
    set z1 : Euc4 := WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv - 9 / 4 * 1, v₂]
    have hp : (1 / 8 : ℝ) ≤ |s₂ - 1 / 2| := by
      have := (abs_le.mp hs₂).2; rw [abs_of_neg (by linarith)]; linarith
    have hn : (1 / 8 : ℝ) ≤ |s₂ + 1 / 2| := by
      have := (abs_le.mp hs₂).1; rw [abs_of_nonneg (by linarith)]; linarith
    have hz1_1 : z1 1 = s₂ := rfl
    have hst1 : Φ_st z1 = z1 := (hst_fix z1 (Or.inl (by
      dsimp only [β₂, flCut]; rw [hz1_1,
        swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hp,
        swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hn]; ring))).1
    rw [hst1, (hτp_fix z1 (Or.inr (Or.inl hp))).1, (hτn_fix z1 (Or.inr (Or.inl hn))).1]
    ext k; fin_cases k <;> (simp [z1]; try ring)
  · -- Exact linear positive flank `|s₂ - 1/2| ≤ 17/144`:
    intro s₂ v₂ hs₂ hv₂
    have hs₂_fl : |s₂ - 1 / 2| ≤ (1 - 2 * (1 / 72 : ℝ)) / 8 := by linarith
    have hs₂_n : (1 / 8 : ℝ) ≤ |s₂ + 1 / 2| := by
      have := (abs_le.mp hs₂).1; rw [abs_of_pos (by linarith)]; linarith
    have hv1_le : |9 * (s₂ - 1 / 2)| ≤ 17 / 16 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
    change τ_neg (τ_pos (Φ_st (σ _))) = _
    rw [hσ_sheet0 s₂ v₂ hv₂,
      swBBPushS2Bump_linear_pos (by norm_num) (by norm_num) hs₂_fl]
    have hval1 : (9 / 8 : ℝ) - 9 / 4 * (1 / 2 - 4 * (s₂ - 1 / 2)) = 9 * (s₂ - 1 / 2) := by ring
    rw [hval1]
    let z1 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 9 * (s₂ - 1 / 2), v₂]
    have hβ1 : β₂ z1 = 1 := by
      have h0 : z1 0 = 0 := rfl; have h1 : z1 1 = s₂ := rfl; have h2 : z1 2 = 9 * (s₂ - 1 / 2) := rfl
      dsimp only [β₂, flCut]; rw [h0, h1, h2,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / 16),
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by linarith : |s₂ - 1 / 2| ≤ 35 / 288),
        swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) hs₂_n,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (hv1_le.trans (by norm_num))]; ring
    have hst_eq : Φ_st z1 = WithLp.toLp 2 ![(0 : ℝ), s₂, 9 * (s₂ - 1 / 2), (35 / 2 : ℝ) * v₂] := by
      rw [hst_lin z1 hβ1 (by simpa [z1] using hv₂.trans (by norm_num))]
      ext k; fin_cases k <;> (simp [z1, EuclideanSpace.single]; try ring)
    rw [hst_eq]
    let z2 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 9 * (s₂ - 1 / 2), (35 / 2 : ℝ) * v₂]
    have hv2_35 : |(35 / 2 : ℝ) * v₂| ≤ 35 / 32 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 2)]; linarith
    have hχp_eq : χ_p0 (T_pos z2) = 9 * (s₂ - 1 / 2) / (73 / 64) := by
      have h0 : (T_pos z2) 0 = 0 := by simp [T_pos, mkShift, z2, EuclideanSpace.single]
      have h2 : (T_pos z2) 2 = 9 * (s₂ - 1 / 2) := by simp [T_pos, mkShift, z2, EuclideanSpace.single]
      have h3 : (T_pos z2) 3 = (35 / 2 : ℝ) * v₂ := by simp [T_pos, mkShift, z2, EuclideanSpace.single]
      dsimp only [χ_p0]; rw [h0, h2, h3,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / 16),
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) hv1_le,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) hv2_35]; ring
    have hτp_eq : τ_pos z2 = WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 9 * (s₂ - 1 / 2), (35 / 2 : ℝ) * v₂] := by
      change T_pos.symm (τp0 (T_pos z2)) = _
      have hT1 : (T_pos z2) 1 = s₂ - 1 / 2 := by simp [T_pos, mkShift, z2, EuclideanSpace.single]; ring
      have hlin := hτp0_lin (T_pos z2) (by rw [hT1]; linarith) (by
        rw [hT1, hχp_eq]; have : s₂ - 1 / 2 + -(73 / 576 : ℝ) * (9 * (s₂ - 1 / 2) / (73 / 64)) = 0 := by ring
        rw [this]; norm_num)
      rw [hlin, hχp_eq]; ext k; fin_cases k <;> (simp [T_pos, mkShift, z2, EuclideanSpace.single]; try ring)
    rw [hτp_eq]
    exact (hτn_fix _ (Or.inr (Or.inl (by norm_num)))).1
  · -- Exact linear negative flank `|s₂ + 1/2| ≤ 17/144`:
    intro s₂ v₂ hs₂ hv₂
    have hs₂_fl : |s₂ + 1 / 2| ≤ (1 - 2 * (1 / 72 : ℝ)) / 8 := by linarith
    have hs₂_p : (1 / 8 : ℝ) ≤ |s₂ - 1 / 2| := by
      have := (abs_le.mp hs₂).2; rw [abs_of_neg (by linarith)]; linarith
    have hv1_le : |-(9 * (s₂ + 1 / 2))| ≤ 17 / 16 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
    change τ_neg (τ_pos (Φ_st (σ _))) = _
    rw [hσ_sheet0 s₂ v₂ hv₂,
      swBBPushS2Bump_linear_neg (by norm_num) (by norm_num) hs₂_fl]
    have hval1 : (9 / 8 : ℝ) - 9 / 4 * (1 / 2 + 4 * (s₂ + 1 / 2)) = -(9 * (s₂ + 1 / 2)) := by ring
    rw [hval1]
    let z1 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, -(9 * (s₂ + 1 / 2)), v₂]
    have hβ1 : β₂ z1 = 1 := by
      have h0 : z1 0 = 0 := rfl; have h1 : z1 1 = s₂ := rfl; have h2 : z1 2 = -(9 * (s₂ + 1 / 2)) := rfl
      dsimp only [β₂, flCut]; rw [h0, h1, h2,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / 16),
        swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) hs₂_p,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by linarith : |s₂ + 1 / 2| ≤ 35 / 288),
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (hv1_le.trans (by norm_num))]; ring
    have hst_eq : Φ_st z1 = WithLp.toLp 2 ![(0 : ℝ), s₂, -(9 * (s₂ + 1 / 2)), (35 / 2 : ℝ) * v₂] := by
      rw [hst_lin z1 hβ1 (by simpa [z1] using hv₂.trans (by norm_num))]
      ext k; fin_cases k <;> (simp [z1, EuclideanSpace.single]; try ring)
    rw [hst_eq]
    let z2 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, -(9 * (s₂ + 1 / 2)), (35 / 2 : ℝ) * v₂]
    rw [(hτp_fix z2 (Or.inr (Or.inl (by simpa [z2] using hs₂_p)))).1]
    have hv2_35 : |(35 / 2 : ℝ) * v₂| ≤ 35 / 32 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 2)]; linarith
    have hχn_eq : χ_p0 (T_neg z2) = -(9 * (s₂ + 1 / 2)) / (73 / 64) := by
      have h0 : (T_neg z2) 0 = 0 := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
      have h2 : (T_neg z2) 2 = -(9 * (s₂ + 1 / 2)) := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
      have h3 : (T_neg z2) 3 = (35 / 2 : ℝ) * v₂ := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
      dsimp only [χ_p0]; rw [h0, h2, h3,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / 16),
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) hv1_le,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) hv2_35]; ring
    change T_neg.symm (τn0 (T_neg z2)) = _
    have hT1 : (T_neg z2) 1 = s₂ + 1 / 2 := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
    have hlin := hτn0_lin (T_neg z2) (by rw [hT1]; linarith) (by
      rw [hT1, hχn_eq]; have : s₂ + 1 / 2 + (73 / 576 : ℝ) * (-(9 * (s₂ + 1 / 2)) / (73 / 64)) = 0 := by ring
      rw [this]; norm_num)
    rw [hlin, hχn_eq]; ext k; fin_cases k <;> (simp [T_neg, mkShift, z2, EuclideanSpace.single]; try ring)
  · -- Everywhere outside the two excised ellipses, `v₁² + v₂² > (17/16)²`:
    intro s₂ v₂ hv₂ houtP houtN
    have hv1_val : Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) 2 =
        (9 / 8 : ℝ) * (1 - 2 * swBBPushS2Bump (1 / 72) s₂) := by
      change (τ_neg (τ_pos (Φ_st (σ _)))) 2 = _
      rw [hτ_keep _ 2 (by decide), hst_oth _ 2 (by decide), hσ_sheet0 s₂ v₂ hv₂]
      simp; ring
    by_cases hflP : |s₂ - 1 / 2| ≤ (1 - 2 * (1 / 72 : ℝ)) / 8
    · have hv1_eq : (9 / 8 : ℝ) * (1 - 2 * swBBPushS2Bump (1 / 72) s₂) = 9 * (s₂ - 1 / 2) := by
        rw [swBBPushS2Bump_linear_pos (by norm_num) (by norm_num) hflP]; ring
      rw [hv1_val, hv1_eq]
      by_cases h144 : |s₂ - 1 / 2| ≤ 17 / 144
      · have hsq_gt := houtP.resolve_left (not_lt.mpr h144)
        have hfl_n : (1 / 8 : ℝ) ≤ |s₂ + 1 / 2| := by
          have := (abs_le.mp h144).1; rw [abs_of_pos (by linarith)]; linarith
        have hv1_le : |9 * (s₂ - 1 / 2)| ≤ 17 / 16 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
        have hv2_val : Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) 3 = (35 / 2 : ℝ) * v₂ := by
          change (τ_neg (τ_pos (Φ_st (σ _)))) 3 = _
          rw [hτ_keep _ 3 (by decide), hσ_sheet0 s₂ v₂ hv₂,
            swBBPushS2Bump_linear_pos (by norm_num) (by norm_num) hflP]
          have hval : (9 / 8 : ℝ) - 9 / 4 * (1 / 2 - 4 * (s₂ - 1 / 2)) = 9 * (s₂ - 1 / 2) := by ring
          rw [hval]
          let w1 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 9 * (s₂ - 1 / 2), v₂]
          have hβ1 : β₂ w1 = 1 := by
            have h0 : w1 0 = 0 := rfl; have h1 : w1 1 = s₂ := rfl; have h2 : w1 2 = 9 * (s₂ - 1 / 2) := rfl
            dsimp only [β₂, flCut]; rw [h0, h1, h2,
              swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / 16),
              swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by linarith : |s₂ - 1 / 2| ≤ 35 / 288),
              swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) hfl_n,
              swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (hv1_le.trans (by norm_num))]; ring
          rw [hst_lin w1 hβ1 (by simpa [w1] using hv₂.trans (by norm_num))]
          simp [w1, EuclideanSpace.single]; ring
        rw [hv2_val]; exact hsq_gt
      · push Not at h144
        have hgt : 17 / 16 < |9 * (s₂ - 1 / 2)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
        nlinarith [sq_abs (9 * (s₂ - 1 / 2)), abs_nonneg (9 * (s₂ - 1 / 2)),
          sq_nonneg (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) 3)]
    · by_cases hflN : |s₂ + 1 / 2| ≤ (1 - 2 * (1 / 72 : ℝ)) / 8
      · have hv1_eq : (9 / 8 : ℝ) * (1 - 2 * swBBPushS2Bump (1 / 72) s₂) = -(9 * (s₂ + 1 / 2)) := by
          rw [swBBPushS2Bump_linear_neg (by norm_num) (by norm_num) hflN]; ring
        rw [hv1_val, hv1_eq, neg_sq]
        by_cases h144 : |s₂ + 1 / 2| ≤ 17 / 144
        · have hsq_gt := houtN.resolve_left (not_lt.mpr h144)
          have hfl_p : (1 / 8 : ℝ) ≤ |s₂ - 1 / 2| := by
            have := (abs_le.mp h144).2; rw [abs_of_neg (by linarith)]; linarith
          have hv1_le : |-(9 * (s₂ + 1 / 2))| ≤ 17 / 16 := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
          have hv2_val : Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) 3 = (35 / 2 : ℝ) * v₂ := by
            change (τ_neg (τ_pos (Φ_st (σ _)))) 3 = _
            rw [hτ_keep _ 3 (by decide), hσ_sheet0 s₂ v₂ hv₂,
              swBBPushS2Bump_linear_neg (by norm_num) (by norm_num) hflN]
            have hval : (9 / 8 : ℝ) - 9 / 4 * (1 / 2 + 4 * (s₂ + 1 / 2)) = -(9 * (s₂ + 1 / 2)) := by ring
            rw [hval]
            let w1 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, -(9 * (s₂ + 1 / 2)), v₂]
            have hβ1 : β₂ w1 = 1 := by
              have h0 : w1 0 = 0 := rfl; have h1 : w1 1 = s₂ := rfl; have h2 : w1 2 = -(9 * (s₂ + 1 / 2)) := rfl
              dsimp only [β₂, flCut]; rw [h0, h1, h2,
                swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / 16),
                swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) hfl_p,
                swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by linarith : |s₂ + 1 / 2| ≤ 35 / 288),
                swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (hv1_le.trans (by norm_num))]; ring
            rw [hst_lin w1 hβ1 (by simpa [w1] using hv₂.trans (by norm_num))]
            simp [w1, EuclideanSpace.single]; ring
          rw [hv2_val]; exact hsq_gt
        · push Not at h144
          have hgt : 17 / 16 < |9 * (s₂ + 1 / 2)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
          nlinarith [sq_abs (9 * (s₂ + 1 / 2)), abs_nonneg (9 * (s₂ + 1 / 2)),
            sq_nonneg (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) 3)]
      · push Not at hflP hflN
        have hgap := swBBPushS2Bump_outside_flanks (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) hflP hflN
        have hgt : 17 / 16 < |(9 / 8 : ℝ) * (1 - 2 * swBBPushS2Bump (1 / 72) s₂)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]; linarith
        rw [hv1_val]
        nlinarith [sq_abs ((9 / 8 : ℝ) * (1 - 2 * swBBPushS2Bump (1 / 72) s₂)),
          abs_nonneg ((9 / 8 : ℝ) * (1 - 2 * swBBPushS2Bump (1 / 72) s₂)),
          sq_nonneg (Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]) 3)]

end FlankPreservingFinger

/-! ## Section 3: Actual Stage-1 B-Partner (`isB = true`) Zero-Wall-Hit 2-Hit Finger & `#235` Exit Rims -/

section BPartnerActualTorusFinger

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Actual Stage-1 B-Partner Torus Docking Chart & Exact `v6StepDKbB` Clearance (`swV3BGlue06_torusDockB_chart_and_wallClear`)**:
For ANY Stage-1 `.parallelTorus` handle `(k, j)` and ANY `t_p ∈ [-5/4, -3/4]`, builds the squeezed
regular injective 4D chart `Φ_sq : U_box → M` on `(S1.t k).torusMap j` with exact `modelPuncturedTorus4D`
characterization AND two-case `v6StepDKbB Qv` clearance (flank strips `|z 1| ∈ [3/8, 5/8]` OR
exterior normal `1 < ‖(z 2, z 3)‖ ∧ |z 3| ≤ 1/2`)! -/
theorem swV3BGlue06_torusDockB_chart_and_wallClear
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {t_p : ℝ} (htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4 : ℝ)) :
    let U_box : Set Euc4 := {z : Euc4 | |z 0| < 1 / 4 ∧ |z 1| < 3 / 4 ∧ ‖euc4SndCLM z‖ < 2}
    ∃ (c_sq : ℝ) (ρ_sq : SmoothEucDiffeo 2),
      0 < c_sq ∧ c_sq ≤ 1 / 16 ∧
      (∀ (r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        ρ_sq.toEquiv (r_v • u) = (1 + c_sq * (r_v - 1)) • u) ∧
      (∀ v : Euc 2, ‖ρ_sq.toEquiv v‖ ≤ 1 ↔ ‖v‖ ≤ 1) ∧
      let Ψ_sq : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sq.toEquiv (euc4SndCLM z))
      let M_sq : Euc4 → Euc4 := swV3BGlue06TorusDockBModel t_p ∘ Ψ_sq
      let Φ_sq : Euc4 → M := (S1.t k).torusMap j ∘ M_sq
      IsOpen U_box ∧
      (∀ z ∈ U_box, M_sq z ∈ (S1.t k).torusOpenDom j ∧ M_sq z ∈ torusThickOpenDom ∧
        ‖torusThickInvV (M_sq z)‖ = ‖ρ_sq.toEquiv (euc4SndCLM z)‖) ∧
      Set.InjOn ((S1.t k).torusMap j) (modelPuncturedTorus4D ∪ M_sq '' U_box) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sq U_box ∧
      (∀ z ∈ U_box, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sq z) ∘ Φ_sq) z)) ∧
      Set.InjOn Φ_sq U_box ∧
      (∀ z ∈ U_box, Φ_sq z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ z ∈ U_box, (3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2) →
        Φ_sq z ∉ v6StepDKbB Qv) := by
  intro U_box
  obtain ⟨ε₀, hε₀0, _, hNec⟩ :=
    s31c_stage1_parTorus_hit_bB_necessity Qv hLift hCorner_pw S1 hKind hExt k j l sgn α ρ hα hρ hρ' hA hB hk
  obtain ⟨hTcol_dom, hTcol_inj, hTcol_bB⟩ := hNec ε₀ hε₀0 le_rfl
  let c_sq : ℝ := min ε₀ (1 / 16)
  have hcsq0 : 0 < c_sq := lt_min hε₀0 (by norm_num)
  have hcsq16 : c_sq ≤ 1 / 16 := min_le_right _ _
  have hcsq_lt1 : c_sq < 1 := hcsq16.trans_lt (by norm_num)
  have hcsq_leε : c_sq ≤ ε₀ := min_le_left _ _
  obtain ⟨ρ_sq, _, _, hρ_lin, hρ_le1, hρ_lt2⟩ := swAlphaBody07_radialSqueeze2D hcsq0 hcsq_lt1
  obtain ⟨hU₀_open, hM_cd, _, hM_bij, hM_inj⟩ := swV3BGlue06_torusDockBModel_regular t_p
  let Ψ_sq : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sq.toEquiv (euc4SndCLM z))
  let M_sq : Euc4 → Euc4 := swV3BGlue06TorusDockBModel t_p ∘ Ψ_sq
  let Φ_sq : Euc4 → M := (S1.t k).torusMap j ∘ M_sq
  have hUbox_open : IsOpen U_box :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hΨ_cd : ContDiff ℝ ∞ Ψ_sq :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (ρ_sq.contDiff_toFun.comp euc4SndCLM.contDiff))
  have hΨ_inv_cd : ContDiff ℝ ∞ (fun w : Euc4 => euc2ProdToEuc4 (euc4FstCLM w, ρ_sq.toEquiv.symm (euc4SndCLM w))) :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (ρ_sq.contDiff_invFun.comp euc4SndCLM.contDiff))
  have hΨ_left (z : Euc4) :
      euc2ProdToEuc4 (euc4FstCLM (Ψ_sq z), ρ_sq.toEquiv.symm (euc4SndCLM (Ψ_sq z))) = z := by
    have h1 : euc4FstCLM (Ψ_sq z) = euc4FstCLM z := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (Ψ_sq z) = ρ_sq.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    rw [h1, h2, ρ_sq.toEquiv.symm_apply_apply]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hΨ_bij (z : Euc4) : Function.Bijective (fderiv ℝ Ψ_sq z) := by
    have hcomp : fderiv ℝ (fun w : Euc4 => euc2ProdToEuc4 (euc4FstCLM w, ρ_sq.toEquiv.symm (euc4SndCLM w)))
        (Ψ_sq z) ∘L fderiv ℝ Ψ_sq z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hΨ_inv_cd.differentiable (by simp) _) (hΨ_cd.differentiable (by simp) z)]
      change fderiv ℝ (fun w => euc2ProdToEuc4 (euc4FstCLM (Ψ_sq w), ρ_sq.toEquiv.symm (euc4SndCLM (Ψ_sq w)))) z = _
      rw [show (fun w => euc2ProdToEuc4 (euc4FstCLM (Ψ_sq w), ρ_sq.toEquiv.symm (euc4SndCLM (Ψ_sq w)))) = id from
        funext hΨ_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Ψ_sq z) :=
      Function.LeftInverse.injective fun v => by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΨ_inj : Function.Injective Ψ_sq :=
    Function.LeftInverse.injective (g := fun w : Euc4 =>
      euc2ProdToEuc4 (euc4FstCLM w, ρ_sq.toEquiv.symm (euc4SndCLM w))) hΨ_left
  have hΨ_U₀ (z : Euc4) (hz : z ∈ U_box) :
      |Ψ_sq z 0| < 1 / 2 ∧ |Ψ_sq z 1| < 3 / 4 ∧ ‖euc4SndCLM (Ψ_sq z)‖ < 3 / 2 := by
    have h0 : Ψ_sq z 0 = z 0 := rfl
    have h1 : Ψ_sq z 1 = z 1 := rfl
    have h2 : euc4SndCLM (Ψ_sq z) = ρ_sq.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    exact ⟨by rw [h0]; linarith [hz.1], by rw [h1]; exact hz.2.1,
      by rw [h2]; linarith [hρ_lt2 _ hz.2.2]⟩
  have hPhi_out (z : Euc4) (hz : z ∈ U_box) :
      (1 / 16 : ℝ) ≤ ‖rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (t_p + z 0) torusBaseE0 - torusBaseE0‖ ^ 2 := by
    have ht_lo : -(3 / 2 : ℝ) < t_p + z 0 := by linarith [(abs_lt.mp hz.1).1]
    have ht_hi : t_p + z 0 < -(1 / 2 : ℝ) := by linarith [(abs_lt.mp hz.1).2]
    have hsin_lt : Real.sin (t_p + z 0) < -Real.sin (1 / 2) := by
      rw [← Real.sin_neg]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ ht_hi
    have hsin_lb : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 6 < Real.sin (1 / 2) := Real.sin_gt_sub_cube (by norm_num)
    have hsq := EuclideanSpace.norm_sq_eq (rotAngle2D (t_p + z 0) torusBaseE0 - torusBaseE0)
    rw [Fin.sum_univ_two] at hsq
    have h1 : (rotAngle2D (t_p + z 0) torusBaseE0 - torusBaseE0) 1 = Real.sin (t_p + z 0) := by
      simp [rotAngle2D, torusBaseE0]
    rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg ‖rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0 - torusBaseE0‖,
      sq_nonneg ((rotAngle2D (t_p + z 0) torusBaseE0 - torusBaseE0) 0)]
  let θ_sq (z : Euc4) : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let φ_sq (z : Euc4) : BoundaryS1 := ⟨rotAngle2D (t_p + z 0) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  let v_sq (z : Euc4) : Euc 2 :=
    WithLp.toLp 2 ![-(ρ_sq.toEquiv (euc4SndCLM z) 0), ρ_sq.toEquiv (euc4SndCLM z) 1]
  have hMsq_mem_Tcol (z : Euc4) (hz : z ∈ U_box) :
      M_sq z = torusThickMap (θ_sq z).1 (φ_sq z).1 (v_sq z) ∧ (θ_sq z, φ_sq z) ∈ torusPunctured2D ∧
      ‖v_sq z‖ = ‖ρ_sq.toEquiv (euc4SndCLM z)‖ ∧ ‖v_sq z‖ ≤ 1 + 2 * ε₀ := by
    have hvn : ‖v_sq z‖ = ‖ρ_sq.toEquiv (euc4SndCLM z)‖ := by
      have hsq : ‖v_sq z‖ ^ 2 = ‖ρ_sq.toEquiv (euc4SndCLM z)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [v_sq, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (v_sq z), norm_nonneg (ρ_sq.toEquiv (euc4SndCLM z))]
    refine ⟨?_, hPhi_out z hz, hvn, by rw [hvn]; linarith [hρ_lt2 _ hz.2.2]⟩
    dsimp only [M_sq, Function.comp_apply, swV3BGlue06TorusDockBModel, θ_sq, φ_sq, v_sq]
    have h0 : Ψ_sq z 0 = z 0 := rfl
    have h1 : Ψ_sq z 1 = z 1 := rfl
    have h2 : Ψ_sq z 2 = ρ_sq.toEquiv (euc4SndCLM z) 0 := rfl
    have h3 : Ψ_sq z 3 = ρ_sq.toEquiv (euc4SndCLM z) 1 := rfl
    rw [h0, h1, h2, h3]
  have hUnion_sub_Tcol :
      modelPuncturedTorus4D ∪ M_sq '' U_box ⊆
        (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₀)) := by
    rintro w (⟨⟨⟨θ, φ⟩, v⟩, ⟨hp, _⟩, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨((θ, φ), v.1), ⟨hp, mem_closedBall_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp v.2).trans (by linarith))⟩, rfl⟩
    · obtain ⟨hEq, hp, _, hle⟩ := hMsq_mem_Tcol z hz
      exact ⟨((θ_sq z, φ_sq z), v_sq z), ⟨hp, mem_closedBall_zero_iff.mpr hle⟩, hEq.symm⟩
  have hInj_union : Set.InjOn ((S1.t k).torusMap j) (modelPuncturedTorus4D ∪ M_sq '' U_box) :=
    hTcol_inj.mono hUnion_sub_Tcol
  have hMsq_props (z : Euc4) (hz : z ∈ U_box) :
      M_sq z ∈ (S1.t k).torusOpenDom j ∧ M_sq z ∈ torusThickOpenDom ∧
      ‖torusThickInvV (M_sq z)‖ = ‖ρ_sq.toEquiv (euc4SndCLM z)‖ := by
    obtain ⟨hEq, _, hvn, _⟩ := hMsq_mem_Tcol z hz
    have hdom := hTcol_dom (hUnion_sub_Tcol (Or.inr ⟨z, hz, rfl⟩))
    have hv0 : |v_sq z 0| < 2 := by
      have hle : ‖v_sq z 0‖ ≤ ‖v_sq z‖ := PiLp.norm_apply_le (v_sq z) (0 : Fin 2)
      rw [Real.norm_eq_abs, hvn] at hle
      exact (hle.trans_lt (hρ_lt2 _ hz.2.2)).trans (by linarith)
    have hv1 : |v_sq z 1| < 2 := by
      have hle : ‖v_sq z 1‖ ≤ ‖v_sq z‖ := PiLp.norm_apply_le (v_sq z) (1 : Fin 2)
      rw [Real.norm_eq_abs, hvn] at hle
      exact (hle.trans_lt (hρ_lt2 _ hz.2.2)).trans (by linarith)
    obtain ⟨_, _, hinv, htd⟩ := torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp (θ_sq z).2) (mem_sphere_zero_iff_norm.mp (φ_sq z).2) hv0 hv1
    exact ⟨hdom, hEq ▸ htd, by rw [hEq, hinv, hvn]⟩
  have hMsq_cd : ContDiffOn ℝ ∞ M_sq U_box :=
    hM_cd.comp hΨ_cd.contDiffOn fun z hz => hΨ_U₀ z hz
  have hMsq_bij (z : Euc4) (hz : z ∈ U_box) : Function.Bijective (fderiv ℝ M_sq z) := by
    change Function.Bijective (fderiv ℝ (swV3BGlue06TorusDockBModel t_p ∘ Ψ_sq) z)
    rw [fderiv_comp z ((hM_cd.contDiffAt (hU₀_open.mem_nhds (hΨ_U₀ z hz))).differentiableAt (by simp))
      (hΨ_cd.differentiable (by simp) z)]
    exact (hM_bij (Ψ_sq z) (hΨ_U₀ z hz)).comp (hΨ_bij z)
  have hMsq_inj : Set.InjOn M_sq U_box := fun z₁ hz₁ z₂ hz₂ hEq =>
    hΨ_inj (hM_inj (hΨ_U₀ z₁ hz₁) (hΨ_U₀ z₂ hz₂) hEq)
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sq U_box :=
    ((S1.t k).htor_cd j).comp hMsq_cd.contMDiffOn fun z hz => (hMsq_props z hz).1
  have hΦ_bij (z : Euc4) (hz : z ∈ U_box) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sq z) ∘ Φ_sq) z) := by
    let ch := chartAt Euc4 (Φ_sq z)
    have hD1 : DifferentiableAt ℝ (ch ∘ (S1.t k).torusMap j) (M_sq z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (M_sq z)
          (((S1.t k).htor_cd j).contMDiffAt (((S1.t k).htor_open j).mem_nhds (hMsq_props z hz).1)))).differentiableAt
        (by simp)
    have hD2 : DifferentiableAt ℝ M_sq z :=
      (hMsq_cd.contDiffAt (hUbox_open.mem_nhds hz)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((ch ∘ (S1.t k).torusMap j) ∘ M_sq) z)
    rw [fderiv_comp z hD1 hD2]
    exact ((S1.t k).htor_bij j (M_sq z) (hMsq_props z hz).1).comp (hMsq_bij z hz)
  have hΦ_inj : Set.InjOn Φ_sq U_box := fun z₁ hz₁ z₂ hz₂ hEq =>
    hMsq_inj hz₁ hz₂ (hInj_union (Or.inr ⟨z₁, hz₁, rfl⟩) (Or.inr ⟨z₂, hz₂, rfl⟩) hEq)
  have hMod_iff (z : Euc4) (hz : z ∈ U_box) :
      Φ_sq z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1 := by
    constructor
    · rintro ⟨w, hw, hEq⟩
      have hzw : M_sq z = w := hInj_union (Or.inr ⟨z, hz, rfl⟩) (Or.inl hw) hEq.symm
      rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, rfl⟩
      have hv0 : |v.1 0| < 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans_lt ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
      have hv1 : |v.1 1| < 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans_lt ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
      obtain ⟨_, _, hv_inv, _⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
      have hnorm_eq := (hMsq_props z hz).2.2
      rw [hzw, hv_inv] at hnorm_eq
      exact (hρ_le1 _).mp (hnorm_eq ▸ mem_closedBall_zero_iff.mp v.2)
    · intro hle1
      obtain ⟨hEq, hp, hvn, _⟩ := hMsq_mem_Tcol z hz
      exact ⟨M_sq z, ⟨((θ_sq z, φ_sq z), ⟨v_sq z, mem_closedBall_zero_iff.mpr (hvn.trans_le ((hρ_le1 _).mpr hle1))⟩),
        ⟨hp, Set.mem_univ _⟩, hEq.symm⟩, rfl⟩
  have hWall_clear (z : Euc4) (hz : z ∈ U_box)
      (hcase : (3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) :
      Φ_sq z ∉ v6StepDKbB Qv := by
    intro hmem
    obtain ⟨hEq, hp, hvn, hle⟩ := hMsq_mem_Tcol z hz
    change (S1.t k).torusMap j (M_sq z) ∈ v6StepDKbB Qv at hmem
    rw [hEq] at hmem
    obtain ⟨hbad, _, hstrip⟩ := hTcol_bB (θ_sq z) (φ_sq z) (v_sq z) hp hle hmem
    rcases hcase with ⟨hlo, hhi⟩ | ⟨hgt1, hz3⟩
    · exact swV3BGlue06_goodTheta_of_flank hlo hhi hbad
    · have hv_gt1 : 1 < ‖(WithLp.toLp 2 ![-(ρ_sq.toEquiv (euc4SndCLM z) 0),
          ρ_sq.toEquiv (euc4SndCLM z) 1] : Euc 2)‖ := by
        rw [hvn]; exact lt_of_not_ge fun h => not_le.mpr hgt1 ((hρ_le1 _).mp h)
      have hv_ne0 : ‖euc4SndCLM z‖ ≠ 0 := by linarith
      let u_hat : Euc 2 := ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z
      have hu_n : ‖u_hat‖ = 1 := by
        dsimp only [u_hat]; rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_cancel₀ hv_ne0]
      have hvec : euc4SndCLM z = ‖euc4SndCLM z‖ • u_hat := by
        dsimp only [u_hat]; rw [smul_smul, mul_inv_cancel₀ hv_ne0, one_smul]
      have hρ_eq : ρ_sq.toEquiv (euc4SndCLM z) = (1 + c_sq * (‖euc4SndCLM z‖ - 1)) • u_hat := by
        conv_lhs => rw [hvec]
        exact hρ_lin ‖euc4SndCLM z‖ u_hat (by linarith) hu_n
      have hy_le : |ρ_sq.toEquiv (euc4SndCLM z) 1| ≤ 1 / 2 := by
        rw [hρ_eq]; dsimp only [u_hat]
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hfac : 0 ≤ (1 + c_sq * (‖euc4SndCLM z‖ - 1)) * ‖euc4SndCLM z‖⁻¹ ∧
            (1 + c_sq * (‖euc4SndCLM z‖ - 1)) * ‖euc4SndCLM z‖⁻¹ ≤ 1 := by
          refine ⟨by positivity, ?_⟩
          rw [← div_eq_mul_inv, div_le_one (by linarith)]; nlinarith
        rw [← mul_assoc, abs_mul, abs_of_nonneg hfac.1]
        have hz3' : |euc4SndCLM z 1| ≤ 1 / 2 := hz3
        exact (mul_le_of_le_one_left (abs_nonneg _) hfac.2).trans hz3'
      exact swV3BGlue06_stripG_ne_of_norm_gt_one hv_gt1 hy_le hstrip
  exact ⟨c_sq, ρ_sq, hcsq0, hcsq16, hρ_lin, hρ_le1, hUbox_open, hMsq_props, hInj_union,
    hΦ_cd, hΦ_bij, hΦ_inj, hMod_iff, hWall_clear⟩

/-- **Actual Stage-1 B-Partner (`isB = true`) Zero-Wall-Hit 2-Hit Finger Push & Two `#235` Exit Rims**:
Exact B-partner twin of `SwAlphaBody_07.swAlphaBody07_parA_actual_twoHitFinger_and_exitRims` on any
Stage-1 `.parallelTorus` handle `(k, j)` and ANY `t_p ∈ [-5/4, -3/4]`:
1. Compactly-supported global `SmoothDiffeo4D M` `Φ_pushB` pushing the full 4D normal-framed front
   sheet (`v₀ < -1`, `capB` side) across `T_y` (`basisB` at `z₁ = 57/200`) to `v₀ > +1` with
   **ZERO `v6StepDKbB Qv` intersections across the ENTIRE pushed 4D sheet** (`|s₁| ≤ 1/16, |s₂| < 3/4,
   |dv| ≤ 1/128, |v₂| ≤ 1/16`) and **ZERO `T_y` intersections outside the two excised flank ellipses**;
2. TWO mutually-disjoint full-framed `Cdx25B2RegularAnnulus M` (`A_plus, A_minus`) connecting both
   excised flank rims directly onto literal `#235` torus-exterior exit rims (`isB = true`) with
   `θ_plus, θ_minus ∈ [-π + 3/8, 7/16]` (`∉ s31cParTorusBadThetaCl`), 100% disjoint from `T_y`
   AND from full-width `v6StepDKbB Qv`, plugging straight into compiled `SwP1Wire_02`! -/
theorem swV3BGlue06_parB_actual_twoHitFinger_and_exitRims
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {t_p : ℝ} (htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4 : ℝ)) :
    let φ_p : BoundaryS1 := ⟨rotAngle2D t_p torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let θ_plus : ℝ := swV3BGlue06ThetaAng (1 / 2 + 1 / 64) - Real.pi
    let θ_minus : ℝ := swV3BGlue06ThetaAng (-(1 / 2) - 1 / 64) + Real.pi
    ∃ (c_sq R_v' δ_r' : ℝ) (Φ_sq : Euc4 → M) (Φ_pushB : SmoothDiffeo4D M)
      (A_plus A_minus : Cdx25B2RegularAnnulus M),
      0 < c_sq ∧ c_sq ≤ 1 / 16 ∧
      1 < R_v' ∧ R_v' < 9 / 8 ∧ 0 < δ_r' ∧ δ_r' ≤ (R_v' - 1) / 4 ∧
      (-Real.pi + 3 / 8 ≤ θ_plus ∧ θ_plus ≤ 7 / 16) ∧
      (-Real.pi + 3 / 8 ≤ θ_minus ∧ θ_minus ≤ 7 / 16) ∧
      let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
      (∀ x : M, x ∉ Φ_sq '' B_supp → Φ_pushB x = x) ∧
      MapsTo Φ_pushB (Φ_sq '' B_supp) (Φ_sq '' B_supp) ∧
      (∀ s₁ s₂ dv v₂ : ℝ, |s₁| ≤ 1 / 16 → |s₂| ≤ 3 / 8 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
        Φ_pushB (Φ_sq (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) =
          Φ_sq (WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂])) ∧
      (∀ s₁ s₂ dv v₂ : ℝ, |s₁| ≤ 1 / 16 → |s₂| < 3 / 4 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
        Φ_pushB (Φ_sq (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) ∉ v6StepDKbB Qv) ∧
      (∀ s₂ v₂ : ℝ, |s₂| < 3 / 4 → |v₂| ≤ 1 / 16 →
        (17 / 144 < |s₂ - 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
        (17 / 144 < |s₂ + 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
        Φ_pushB (Φ_sq (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉
          (S1.t k).torusMap j '' modelPuncturedTorus4D ∧
        Φ_pushB (Φ_sq (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉ v6StepDKbB Qv) ∧
      Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) ∧
      Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus)
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
      Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
      (∀ q : attachingRegion,
        A_plus.F (handleToEuc4 q.1) =
          Φ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 / 32 : ℝ) * q.1.2.1 0, 1 / 2 + (1 / 256 : ℝ) * q.1.2.1 1],
            ((67 / 64 + 1 / 64 : ℝ)) • tgReflX2D false q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_minus.F (handleToEuc4 q.1) =
          Φ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 / 32 : ℝ) * q.1.2.1 0, -(1 / 2) - (1 / 256 : ℝ) * q.1.2.1 1],
            ((67 / 64 + 1 / 64 : ℝ)) • tgReflX2D false q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_plus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t k).torusMap j (torusThickMap
            (rotAngle2D θ_plus torusBaseE0)
            (rotAngle2D ((1 / 32 : ℝ) * q.1.2.1 0) φ_p.1)
            ((R_v' + δ_r' * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_minus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t k).torusMap j (torusThickMap
            (rotAngle2D θ_minus torusBaseE0)
            (rotAngle2D ((1 / 32 : ℝ) * q.1.2.1 0) φ_p.1)
            ((R_v' + δ_r' * q.1.2.1 1) • q.1.1.1))) := by
  intro φ_p θ_plus θ_minus
  obtain ⟨c_sq, ρ_sq, hcsq0, hcsq16, hρ_lin, _, hUbox_open, _, _, hΦ_cd, hΦ_bij, hΦ_inj, hMod_iff, hWall_clear⟩ :=
    swV3BGlue06_torusDockB_chart_and_wallClear Qv hLift hCorner_pw S1 hKind hExt k j l sgn hk htp_lo htp_hi
  let U_box : Set Euc4 := {z : Euc4 | |z 0| < 1 / 4 ∧ |z 1| < 3 / 4 ∧ ‖euc4SndCLM z‖ < 2}
  let Ψ_sq : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sq.toEquiv (euc4SndCLM z))
  let M_sq : Euc4 → Euc4 := swV3BGlue06TorusDockBModel t_p ∘ Ψ_sq
  let Φ_sq : Euc4 → M := (S1.t k).torusMap j ∘ M_sq
  obtain ⟨Φ_euc, hΦe_cd, hΦe_symm, hΦe_fix, hΦe_flP, hΦe_flN, hΦe_mid, _, _, hΦe_out⟩ :=
    swV3BGlue06_model2HitFinger_flankSafe
  let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
  let K_supp : Set Euc4 := {z : Euc4 | |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 5 / 8 ∧ |z 2| ≤ 73 / 64 ∧ |z 3| ≤ 9 / 8}
  have hBsupp_open : IsOpen B_supp :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hKsupp_cl : IsClosed K_supp :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hKsupp_sub_U : K_supp ⊆ U_box := fun z hz => by
    refine ⟨hz.1.trans_lt (by norm_num), hz.2.1.trans_lt (by norm_num), ?_⟩
    have hsq : ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  have hKsupp_cpt : IsCompact K_supp := by
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hKsupp_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0 : (z 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg z]
  have hBK : B_supp ⊆ K_supp := fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  let g_euc : SmoothEucDiffeo 4 := ⟨Φ_euc.toEquiv, hΦe_cd, hΦe_symm⟩
  have hg_fix (z : Euc4) (hz : z ∉ B_supp) : g_euc.toEquiv z = z := by
    apply (hΦe_fix z _).1
    by_contra hnot; push Not at hnot; exact hz ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
  obtain ⟨Φ_pushB, hPush_on_K, hPush_fix, hPush_maps⟩ :=
    exists_smoothDiffeo4D_of_compact_supported hUbox_open hBsupp_open hKsupp_cpt hBK hKsupp_sub_U
      hΦ_cd hΦ_bij hΦ_inj g_euc hg_fix
  have hPush_on_U (z : Euc4) (hz : z ∈ U_box) : Φ_pushB (Φ_sq z) = Φ_sq (Φ_euc z) := by
    by_cases hzB : z ∈ B_supp
    · exact hPush_on_K z (hBK hzB)
    · have hnotImg : Φ_sq z ∉ Φ_sq '' B_supp := by
        rintro ⟨w, hwB, hEq⟩; exact hzB ((hΦ_inj (hKsupp_sub_U (hBK hwB)) hz hEq) ▸ hwB)
      rw [hPush_fix _ hnotImg, show Φ_euc z = z from hg_fix z hzB]
  have hImg_U (z : Euc4) (hz : z ∈ U_box) : Φ_euc z ∈ U_box := by
    by_cases hzB : z ∈ B_supp
    · have hmemB : Φ_euc z ∈ B_supp := by
        by_contra hnot
        have h1 := (hΦe_fix (Φ_euc z) (by
          by_contra hlt; push Not at hlt; exact hnot ⟨hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2⟩)).2
        rw [Φ_euc.symm_apply_apply] at h1; exact hnot (h1 ▸ hzB)
      exact hKsupp_sub_U (hBK hmemB)
    · rw [show Φ_euc z = z from hg_fix z hzB]; exact hz
  -- Build BOTH `#235` quarter-bend exit annuli precomposed with `reflU` (`u ↦ tgReflX2D false u`) to cancel `v₀ = -z₂`!
  let R_v' : ℝ := 1 + c_sq * (67 / 64 - 1)
  let δ_r' : ℝ := c_sq * (1 / 256)
  obtain ⟨Ap_euc, _, hAp_in0, hAp_out0, hAp_bds⟩ :=
    swBBPush_quarterBend_regularAnnulus (R_v := 67 / 64) (a := 1 / 64) (q₁ := 1 / 32) (δ_r := 1 / 256)
      (1 / 2) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Am_euc, _, hAm_in0, hAm_out0, hAm_bds⟩ :=
    swBBPush_quarterBend_regularAnnulus (R_v := 67 / 64) (a := 1 / 64) (q₁ := 1 / 32) (δ_r := 1 / 256)
      (-(1 / 2)) false (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let reflU : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((tgReflX2D false).comp euc4FstCLM |>.prod euc4SndCLM)
  have hreflU_invol (z : Euc4) : reflU (reflU z) = z := by
    ext i; fin_cases i <;> simp [reflU, tgReflX2D, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
  have hreflU_mem (z : Euc4) (hz : z ∈ cdx25B_annulus) : reflU z ∈ cdx25B_annulus := by
    have hf : (euc4ToEuc2Prod (reflU z)).1 = tgReflX2D false (euc4ToEuc2Prod z).1 := by
      ext i; fin_cases i <;> simp [reflU, tgReflX2D, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
    have hs : (euc4ToEuc2Prod (reflU z)).2 = (euc4ToEuc2Prod z).2 := by
      ext i; fin_cases i <;> simp [reflU, tgReflX2D, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
    exact ⟨by rw [hf, tgReflX2D_norm]; exact hz.1, by rw [hf, tgReflX2D_norm]; exact hz.2.1, by rw [hs]; exact hz.2.2⟩
  have hreflU_bij (z : Euc4) : Function.Bijective (fderiv ℝ reflU z) := by
    rw [reflU.fderiv]
    exact ⟨Function.LeftInverse.injective hreflU_invol, Function.RightInverse.surjective hreflU_invol⟩
  have liftQuarter (A_e : Cdx25B2RegularAnnulus Euc4)
      (hAe : ∀ z ∈ cdx25B_annulus, A_e.F z ∈ U_box ∧ 1 < ‖euc4SndCLM (A_e.F z)‖ ∧
        3 / 8 ≤ |A_e.F z 1| ∧ |A_e.F z 1| ≤ 5 / 8) :
      ∃ A_M : Cdx25B2RegularAnnulus M,
        (∀ z ∈ cdx25B_annulus, A_M.F z = Φ_sq (A_e.F (reflU z))) ∧
        Disjoint (A_M.F '' cdx25B_annulus) ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
        Disjoint (A_M.F '' cdx25B_annulus) (v6StepDKbB Qv) := by
    have hAe_cd : ContDiffOn ℝ ∞ A_e.F A_e.U := contMDiffOn_iff_contDiffOn.mp A_e.hcd
    have hAe_bij (z : Euc4) (hz : z ∈ A_e.U) : Function.Bijective (fderiv ℝ A_e.F z) := by
      simpa [chartAt_self_eq] using A_e.hbij z hz
    obtain ⟨hW1_open, hC1_cd, hC1_bij⟩ :=
      cdx25B2_precomp_regular A_e.hU hUbox_open hΦ_cd hΦ_bij hAe_cd hAe_bij
    obtain ⟨hW2_open, hC2_cd, hC2_bij⟩ :=
      cdx25B2_precomp_regular isOpen_univ hW1_open hC1_cd hC1_bij reflU.contDiff.contDiffOn
        (fun z _ => hreflU_bij z)
    let A_M : Cdx25B2RegularAnnulus M :=
      { U := Set.univ ∩ reflU ⁻¹' (A_e.U ∩ A_e.F ⁻¹' U_box)
        F := (Φ_sq ∘ A_e.F) ∘ reflU
        hU := hW2_open
        hSub := fun z hz => ⟨trivial, A_e.hSub (hreflU_mem z hz), (hAe _ (hreflU_mem z hz)).1⟩
        hcd := hC2_cd
        hbij := hC2_bij
        hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
          (Function.LeftInverse.injective hreflU_invol) (A_e.hinj (hreflU_mem z₁ hz₁) (hreflU_mem z₂ hz₂)
            (hΦ_inj (hAe _ (hreflU_mem z₁ hz₁)).1 (hAe _ (hreflU_mem z₂ hz₂)).1 hEq)) }
    refine ⟨A_M, fun _ _ => rfl, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hmod
      have hle := (hMod_iff _ (hAe _ (hreflU_mem z hz)).1).mp hmod
      linarith [(hAe _ (hreflU_mem z hz)).2.1]
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hw
      exact hWall_clear _ (hAe _ (hreflU_mem z hz)).1 (Or.inl (hAe _ (hreflU_mem z hz)).2.2) hw
  have hAp_in (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      Ap_euc.F z ∈ U_box ∧ 1 < ‖euc4SndCLM (Ap_euc.F z)‖ ∧ 3 / 8 ≤ |Ap_euc.F z 1| ∧ |Ap_euc.F z 1| ≤ 5 / 8 := by
    obtain ⟨h0, h1, hlo, hhi⟩ := hAp_bds z hz
    have h1' := abs_le.mp h1
    have hpos : 3 / 8 ≤ Ap_euc.F z 1 ∧ Ap_euc.F z 1 ≤ 5 / 8 := ⟨by linarith, by linarith⟩
    rw [← abs_of_pos (by linarith : 0 < Ap_euc.F z 1)] at hpos
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, hpos.1, hpos.2⟩
  have hAm_in (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      Am_euc.F z ∈ U_box ∧ 1 < ‖euc4SndCLM (Am_euc.F z)‖ ∧ 3 / 8 ≤ |Am_euc.F z 1| ∧ |Am_euc.F z 1| ≤ 5 / 8 := by
    obtain ⟨h0, h1, hlo, hhi⟩ := hAm_bds z hz
    have h1' := abs_le.mp h1
    have hneg : -(5 / 8 : ℝ) ≤ Am_euc.F z 1 ∧ Am_euc.F z 1 ≤ -(3 / 8 : ℝ) := ⟨by linarith, by linarith⟩
    have habs : |Am_euc.F z 1| = -(Am_euc.F z 1) := abs_of_neg (by linarith)
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  obtain ⟨A_plus, hApM_eq, hApM_disjT, hApM_disjW⟩ := liftQuarter Ap_euc hAp_in
  obtain ⟨A_minus, hAmM_eq, hAmM_disjT, hAmM_disjW⟩ := liftQuarter Am_euc hAm_in
  have hAp_Am_disj : Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    rw [hApM_eq z₁ hz₁, hAmM_eq z₂ hz₂] at hEq
    have hF_eq := hΦ_inj (hAp_in _ (hreflU_mem z₁ hz₁)).1 (hAm_in _ (hreflU_mem z₂ hz₂)).1 hEq.symm
    have h1 := (abs_le.mp (hAp_bds _ (hreflU_mem z₁ hz₁)).2.1).1
    have h2 := (abs_le.mp (hAm_bds _ (hreflU_mem z₂ hz₂)).2.1).2
    have hc := congrArg (fun z : Euc4 => z 1) hF_eq
    linarith
  have hPhi_eval (s₁ s₂ r_v : ℝ) (u : Euc 2) (hr : 3 / 4 ≤ r_v) (hu : ‖u‖ = 1) :
      Φ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)) =
        (S1.t k).torusMap j (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D s₁ φ_p.1)
          ((1 + c_sq * (r_v - 1)) • u)) := by
    change (S1.t k).torusMap j (torusThickMap _ _ _) = _
    congr 1
    have hrot : rotAngle2D (t_p + s₁) torusBaseE0 = rotAngle2D s₁ φ_p.1 := by
      dsimp only [φ_p]; rw [add_comm]; exact (swV3BGlue06_rot_add s₁ t_p torusBaseE0).symm
    have hρv : ρ_sq.toEquiv (r_v • tgReflX2D false u) = (1 + c_sq * (r_v - 1)) • tgReflX2D false u :=
      hρ_lin r_v (tgReflX2D false u) hr (by rw [tgReflX2D_norm]; exact hu)
    have h0 : Ψ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)) 0 = s₁ := rfl
    have h1 : Ψ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)) 1 = s₂ := rfl
    have h23 : (WithLp.toLp 2 ![-(Ψ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)) 2),
        Ψ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)) 3] : Euc 2) =
        (1 + c_sq * (r_v - 1)) • u := by
      have hsnd : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)) =
          r_v • tgReflX2D false u := by ext i; fin_cases i <;> rfl
      have h2 : Ψ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)) 2 =
          ((1 + c_sq * (r_v - 1)) • tgReflX2D false u) 0 := by
        change (ρ_sq.toEquiv (euc4SndCLM _)) 0 = _; rw [hsnd, hρv]
      have h3 : Ψ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)) 3 =
          ((1 + c_sq * (r_v - 1)) • tgReflX2D false u) 1 := by
        change (ρ_sq.toEquiv (euc4SndCLM _)) 1 = _; rw [hsnd, hρv]
      rw [h2, h3]; ext i; fin_cases i <;> simp [tgReflX2D]
    rw [h0, h1, hrot, h23]
  have hrefl_att (q : attachingRegion) :
      let q' : attachingRegion := ⟨(⟨tgReflX2D false q.1.1.1, mem_closedBall_zero_iff.mpr
        (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.1.2)⟩, q.1.2),
        mem_sphere_zero_iff_norm.mpr (by rw [tgReflX2D_norm]; exact mem_sphere_zero_iff_norm.mp q.2)⟩
      reflU (handleToEuc4 q.1) = handleToEuc4 q'.1 ∧
      reflU (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 ((3 / 2 : ℝ) • q'.1.1.1, q'.1.2.1) := by
    intro q'
    constructor <;> (ext i; fin_cases i <;>
      simp [reflU, handleToEuc4, q', tgReflX2D, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod])
  have hpi3 := Real.pi_gt_three; have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hAnn_in (q : attachingRegion) : handleToEuc4 q.1 ∈ cdx25B_annulus := by
    simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
  have hAnn_out (q : attachingRegion) : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
    cdx25B2_param_mem (by norm_num) le_rfl q
  have hSheet_wall (s₁ s₂ dv v₂ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hs₂ : |s₂| < 3 / 4)
      (hdv : |dv| ≤ 1 / 128) (hv₂ : |v₂| ≤ 1 / 16) :
      Φ_pushB (Φ_sq (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) ∉ v6StepDKbB Qv := by
    let z0 : Euc4 := WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]
    have hz0_U : z0 ∈ U_box := by
      refine ⟨by change |s₁| < 1 / 4; linarith, hs₂, ?_⟩
      have hsq : ‖euc4SndCLM z0‖ ^ 2 = (9 / 8 + dv) ^ 2 + v₂ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z0, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      have hdv' := abs_le.mp hdv
      have hv2_sq : v₂ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg v₂]
      nlinarith [norm_nonneg (euc4SndCLM z0)]
    rw [hPush_on_U z0 hz0_U]
    apply hWall_clear (Φ_euc z0) (hImg_U z0 hz0_U)
    by_cases hmid : |s₂| ≤ 3 / 8
    · right
      rw [hΦe_mid s₁ s₂ dv v₂ hs₁ hmid hdv hv₂]
      refine ⟨?_, by change |v₂| ≤ 1 / 2; linarith⟩
      have hsq : ‖euc4SndCLM (WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂] : Euc4)‖ ^ 2 =
          (-(9 / 8) + dv) ^ 2 + v₂ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      have hdv' := abs_le.mp hdv
      nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂] : Euc4)), sq_nonneg v₂]
    · by_cases hout : 5 / 8 ≤ |s₂|
      · right
        rw [(hΦe_fix z0 (Or.inr (Or.inl hout))).1]
        refine ⟨?_, by change |v₂| ≤ 1 / 2; linarith⟩
        have hsq : ‖euc4SndCLM z0‖ ^ 2 = (9 / 8 + dv) ^ 2 + v₂ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z0, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
        have hdv' := abs_le.mp hdv
        nlinarith [norm_nonneg (euc4SndCLM z0), sq_nonneg v₂]
      · push Not at hmid hout
        left
        by_cases hpos : 0 ≤ s₂
        · rw [abs_of_nonneg hpos] at hmid hout
          have h1 := abs_lt.mp (hΦe_flP z0 (by change |s₂ - 1 / 2| < 1 / 8; exact abs_lt.mpr ⟨by linarith, by linarith⟩))
          rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
        · push Not at hpos
          rw [abs_of_neg hpos] at hmid hout
          have h1 := abs_lt.mp (hΦe_flN z0 (by change |s₂ + 1 / 2| < 1 / 8; exact abs_lt.mpr ⟨by linarith, by linarith⟩))
          rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
  refine ⟨c_sq, R_v', δ_r', Φ_sq, Φ_pushB, A_plus, A_minus,
    hcsq0, hcsq16, by dsimp [R_v']; nlinarith, by dsimp [R_v']; nlinarith,
    by dsimp [δ_r']; positivity, by dsimp [R_v', δ_r']; nlinarith,
    ⟨by dsimp [θ_plus, swV3BGlue06ThetaAng]; linarith, by dsimp [θ_plus, swV3BGlue06ThetaAng]; linarith⟩,
    ⟨by dsimp [θ_minus, swV3BGlue06ThetaAng]; linarith, by dsimp [θ_minus, swV3BGlue06ThetaAng]; linarith⟩,
    hPush_fix, hPush_maps, ?_, hSheet_wall, ?_, hAp_Am_disj,
    hApM_disjT.union_left hAmM_disjT, hApM_disjW.union_left hAmM_disjW, ?_, ?_, ?_, ?_⟩
  · intro s₁ s₂ dv v₂ hs₁ hs₂ hdv hv₂
    have hzK : (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂] : Euc4) ∈ K_supp := by
      have hdv' := abs_le.mp hdv
      exact ⟨by change |s₁| ≤ 1 / 8; linarith, by change |s₂| ≤ 5 / 8; linarith,
        by change |9 / 8 + dv| ≤ 73 / 64; exact abs_le.mpr ⟨by linarith, by linarith⟩,
        by change |v₂| ≤ 9 / 8; linarith⟩
    rw [hPush_on_K _ hzK]; exact congrArg Φ_sq (hΦe_mid s₁ s₂ dv v₂ hs₁ hs₂ hdv hv₂)
  · intro s₂ v₂ hs₂ hv₂ hfl1 hfl2
    let z0 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]
    have hz0_U : z0 ∈ U_box := by
      refine ⟨by simp [z0], hs₂, ?_⟩
      have hsq : ‖euc4SndCLM z0‖ ^ 2 = (9 / 8 : ℝ) ^ 2 + v₂ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z0, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      have hv2_sq : v₂ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg v₂]
      nlinarith [norm_nonneg (euc4SndCLM z0)]
    refine ⟨?_, by simpa [add_zero] using hSheet_wall 0 s₂ 0 v₂ (by norm_num) hs₂ (by norm_num) hv₂⟩
    rw [hPush_on_U z0 hz0_U]
    intro hmod
    have hle1 := (hMod_iff (Φ_euc z0) (hImg_U z0 hz0_U)).mp hmod
    have hgt := hΦe_out s₂ v₂ hv₂ hfl1 hfl2
    have hsq : ‖euc4SndCLM (Φ_euc z0)‖ ^ 2 = (Φ_euc z0 2) ^ 2 + (Φ_euc z0 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (euc4SndCLM (Φ_euc z0))]
  · intro q
    rw [hApM_eq _ (hAnn_in q), (hrefl_att q).1, hAp_in0]; simp
  · intro q
    rw [hAmM_eq _ (hAnn_in q), (hrefl_att q).1, hAm_in0]; simp [sub_eq_add_neg]
  · intro q
    rw [hApM_eq _ (hAnn_out q), (hrefl_att q).2, hAp_out0]
    have hq1 : |(q.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have h1 := hPhi_eval ((1 / 32 : ℝ) * q.1.2.1 0) (1 / 2 + 1 / 64)
      (67 / 64 + 1 / 256 * q.1.2.1 1) q.1.1.1 (by linarith [(abs_le.mp hq1).1]) (mem_sphere_zero_iff_norm.mp q.2)
    have hsc : 1 + c_sq * (67 / 64 + 1 / 256 * q.1.2.1 1 - 1) = R_v' + δ_r' * q.1.2.1 1 := by
      dsimp only [R_v', δ_r']; ring
    rw [show (if true = true then (1 : ℝ) else -1) = 1 from rfl, one_mul]
    rw [hsc, swV3BGlue06_rot_anti_eq_sub_pi] at h1; exact h1
  · intro q
    rw [hAmM_eq _ (hAnn_out q), (hrefl_att q).2, hAm_out0]
    have hq1 : |(q.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have h1 := hPhi_eval ((1 / 32 : ℝ) * q.1.2.1 0) (-(1 / 2) - 1 / 64)
      (67 / 64 + 1 / 256 * q.1.2.1 1) q.1.1.1 (by linarith [(abs_le.mp hq1).1]) (mem_sphere_zero_iff_norm.mp q.2)
    have hsc : 1 + c_sq * (67 / 64 + 1 / 256 * q.1.2.1 1 - 1) = R_v' + δ_r' * q.1.2.1 1 := by
      dsimp only [R_v', δ_r']; ring
    rw [show (if false then (1 : ℝ) else -1) = -1 from rfl,
      show -(1 / 2 : ℝ) + (-1 : ℝ) * (1 / 64 : ℝ) = -(1 / 2) - 1 / 64 by norm_num]
    rw [hsc, swV3BGlue06_rot_anti_eq_add_pi] at h1; exact h1

end BPartnerActualTorusFinger

#print axioms swV3BGlue06_goodTheta_of_flank
#print axioms swV3BGlue06_torusDockBModel_regular
#print axioms swV3BGlue06_model2HitFinger_flankSafe
#print axioms swV3BGlue06_torusDockB_chart_and_wallClear
#print axioms swV3BGlue06_parB_actual_twoHitFinger_and_exitRims

end Poincare4DModern.Core
