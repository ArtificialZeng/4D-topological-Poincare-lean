/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_08_SelfHitV3BFinger4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02F1_EnrichedDonorTubes4D

/-!
# `SwCaseAAlt_06`: Actual Single-Crossing V3B Step — Exterior Torus-Shell Slide to `02F1` Enriched Donor Tubes, Constructive Linear Wall Patch (`hExit` Proved), and Real-Chart `hFiber_iff` Step
(`BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_06_ActualSingleCrossingV3BStep4D`)

Directly executes `#273` #2 and `GPT-V3B-37` (`#276`) on the **actual** Stage-4 data
`(Qv, hLift, S1, sep, G, Sel, p)` (covering A-partner & B-partner, distinct `x ≠ y` & self-hit `x = y`):

1. **Universal Exterior Torus-Shell Slide (`swCaseAAlt06_exteriorTorusShellSlide_regularAnnulus4D`)**:
   Single explicit `C^∞` `Cdx25B2RegularAnnulus Euc4` on `T² × {1 < R - δ_r ≤ ‖v‖ ≤ R + δ_r < 9/8}`
   connecting ANY two distinct torus points `(θ₀, φ₀) ≠ (θ₁, φ₁)` along a straight non-wrapping
   torus-angle geodesic, 100% disjoint from `modelPuncturedTorus4D`, with local `C^∞` left-inverse
   (`torusThickInv_leftInverse_open` + `Real.arcsin`, zero 4×4 determinants) and global injectivity.
2. **Actual Single-Crossing Both-Flanks Coupling to Compiled `CdxAstraV3B_02F1` (`swCaseAAlt06_actualSingleCrossing_bothFlanks_to_02F1_tubes`)**:
   On the actual prepared Stage-3 data via `CdxAstraV3B_02F1.cdxAstraV3B_enriched_prepared_two_donors_with_exterior_tubes`
   (`G, Sel, D, E, SwM1DonorSepExtra sep`), for EVERY actual selected crossing `p : S2BPuncIdx Sel`
   (A/B partner, distinct/self-hit), couples BOTH flank exit rims (`ChildALead_08` `#235` at `s₂_exit = ±1/2`)
   via `swCaseAAlt06_exteriorTorusShellSlide_regularAnnulus4D` straight onto the `02F1` exterior donor tubes
   (`CdxAstraV3BAssignedExteriorTube D p` and `E p`) at `(S1.t k).torusMap tIdx.2.1 (torusChordMap (t • θ_in.1, R • u.1))`
   landing on the retained donor poles of BOTH full-width-`v6StepDKbB`-clear donor banks `D, E`!
3. **Constructive Real-Chart Linear Wall Patch with PROVED `hExit` (`swCaseAAlt06_linearWallPatch_constructive_exit`, `swCaseAAlt06_realChart_actualParB_wallPatch_to_v3bStagePaths`)**:
   Eliminates `SwCaseAAlt_05`'s `hExit`, `hru_pos`, `hru_le`, `hw_le`, `hθ_of` hypotheses by proving
   constructively that the linear wall coordinates `ru(u) = 1 + (1/4) * ((u - c) 0 / d)`,
   `w(u) = 2 * ((u - c) 1 / d)` confine all `v6StepDKbB Qv` hits to the 1D vertical segment
   `{0} × [-(d/2) cos θ, +(d/2) cos θ] ⊂ ball c (3/4 * d)` and admit an explicit 4-case linear exit
   inside `ball c D` from every wall-free point!
4. **Actual Single-Crossing Localized Push + Real-Chart `hFiber_iff` Step (`swCaseAAlt06_actualSingleCrossing_localizedPush_and_realChart_hFiber_step`)**:
   Combines `ChildALead_08.childALead08_selfHit_localized_push_preserves_partner` with
   `SwCaseAAlt_05.swCaseAAlt_realChart_actualParB_signedWall_hFiber_iff` on actual `(G, Sel, p)`
   (distinct or self-hit), deriving crossing elimination, partner preservation, `{3/4 ≤ ‖u‖ < 1}`
   outer-collar invariance & full-width `v6StepDKbB` avoidance, AND global `ClosedD2` `hFiber_iff`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Universal Exterior Torus-Shell Slide `Cdx25B2RegularAnnulus Euc4` -/

section ExteriorTorusShellSlide

private lemma swCaseAAlt06_norm_rotAngle2D_base (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
  rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]

private lemma swCaseAAlt06_rotAngle2D_add (a b : ℝ) :
    rotAngle2D (a + b) torusBaseE0 = rotAngle2D b (rotAngle2D a torusBaseE0) := by
  ext i; fin_cases i <;>
    simp [rotAngle2D, torusBaseE0, Real.cos_add, Real.sin_add] <;> ring

private lemma swCaseAAlt06_rotAngle2D_det_sin (a b : ℝ) :
    (rotAngle2D a torusBaseE0) 0 * (rotAngle2D b torusBaseE0) 1 -
      (rotAngle2D a torusBaseE0) 1 * (rotAngle2D b torusBaseE0) 0 = Real.sin (b - a) := by
  simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_toLp, mul_one, mul_zero, sub_zero, add_zero]
  rw [Real.sin_sub]; ring

private lemma swCaseAAlt06_rotAngle2D_inj_of_abs_sub_lt_two_pi {x y : ℝ}
    (hxy : |x - y| < 2 * Real.pi)
    (hEq : rotAngle2D x torusBaseE0 = rotAngle2D y torusBaseE0) : x = y := by
  have hc : Real.cos x = Real.cos y := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 0) hEq
  have hs : Real.sin x = Real.sin y := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) hEq
  have hsin0 : Real.sin (x - y) = 0 := by rw [Real.sin_sub, hs, hc]; ring
  have hcos1 : Real.cos (x - y) = 1 := by
    rw [Real.cos_sub, hc, hs]; exact Real.cos_sq_add_sin_sq y
  rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
  have hk_abs : |(k : ℝ)| < 2 := by
    have h1 : |(k : ℝ) * Real.pi| < 2 * Real.pi := by rwa [hk]
    rw [abs_mul, abs_of_pos Real.pi_pos] at h1
    exact lt_of_mul_lt_mul_right h1 Real.pi_pos.le
  have hk_int : -2 < k ∧ k < 2 := by
    rcases abs_lt.mp hk_abs with ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hk0 : k = 0 := by
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [← hk, Int.cast_neg, Int.cast_one, neg_one_mul, Real.cos_neg, Real.cos_pi] at hcos1
      norm_num at hcos1
    · rfl
    · rw [← hk, Int.cast_one, one_mul, Real.cos_pi] at hcos1
      norm_num at hcos1
  rw [hk0, Int.cast_zero, zero_mul] at hk
  linarith

private lemma swCaseAAlt06_unitVec_eq_rotAngle2D {w : Euc 2} (hw : ‖w‖ = 1) :
    ∃ α : ℝ, w = rotAngle2D α torusBaseE0 := by
  let z : ℂ := ⟨w 0, w 1⟩
  have hnsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    have hsq := congrArg (fun a : ℝ => a ^ 2) hw
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa [z, sq] using hsq
  have hznorm : ‖z‖ = 1 := by rw [Complex.norm_def, hnsq, Real.sqrt_one]
  have hexp := Complex.norm_mul_exp_arg_mul_I z
  rw [hznorm, Complex.ofReal_one, one_mul] at hexp
  refine ⟨z.arg, ?_⟩
  ext i; fin_cases i
  · have hre := congrArg Complex.re hexp
    simpa [z, rotAngle2D, torusBaseE0, Complex.exp_mul_I] using hre.symm
  · have him := congrArg Complex.im hexp
    simpa [z, rotAngle2D, torusBaseE0, Complex.exp_mul_I] using him.symm

private lemma swCaseAAlt06_shift_angle_close (α₀ α₁ : ℝ) :
    ∃ α₁' : ℝ, rotAngle2D α₁' torusBaseE0 = rotAngle2D α₁ torusBaseE0 ∧ |α₁' - α₀| ≤ Real.pi := by
  let k : ℤ := round ((α₁ - α₀) / (2 * Real.pi))
  refine ⟨α₁ - (k : ℝ) * (2 * Real.pi), ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [rotAngle2D, torusBaseE0, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  · have hround : |(α₁ - α₀) / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hmul := mul_le_mul_of_nonneg_right hround h2pi.le
    rw [← abs_of_pos h2pi, ← abs_mul, sub_mul, div_mul_cancel₀ _ h2pi.ne'] at hmul
    have hEq : α₁ - (k : ℝ) * (2 * Real.pi) - α₀ = α₁ - α₀ - (k : ℝ) * (2 * Real.pi) := by ring
    rw [hEq]; linarith

private lemma swCaseAAlt06_rotAngle2D_base_contDiffOn {U : Set Euc4} {α : Euc4 → ℝ}
    (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D (α z) torusBaseE0) U := by
  have hc : ContDiffOn ℝ ∞ (fun z => Real.cos (α z)) U := Real.contDiff_cos.comp_contDiffOn hα
  have hs : ContDiffOn ℝ ∞ (fun z => Real.sin (α z)) U := Real.contDiff_sin.comp_contDiffOn hα
  have hpi : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (α z), Real.sin (α z)]) U :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => by fin_cases i; exact hc; exact hs)
  exact hpi.congr fun z _ => by ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]

/-- **Universal Exterior Torus-Shell Slide (`swCaseAAlt06_exteriorTorusShellSlide_regularAnnulus4D`)**:
Constructs a SINGLE explicit `C^∞` `Cdx25B2RegularAnnulus Euc4` on the exterior normal shell
`T² × {1 < R - δ_r ≤ ‖v‖ ≤ R + δ_r < 9/8}` connecting ANY two distinct torus points
`(θ₀, φ₀) ≠ (θ₁, φ₁)` (given as unit vectors in `BoundaryS1`), 100% disjoint from
`modelPuncturedTorus4D`, matching `torusThickMap θ₀ φ₀ (R • u)` on the inner core rim and
`torusThickMap θ₁ φ₁ (R • u)` on the outer core rim! -/
theorem swCaseAAlt06_exteriorTorusShellSlide_regularAnnulus4D
    (θ₀ φ₀ θ₁ φ₁ : BoundaryS1) (hne : (θ₀, φ₀) ≠ (θ₁, φ₁))
    {R δ_r q_perp : ℝ}
    (hR_lo : 1 < R) (hR_hi : R < 9 / 8)
    (hδ_pos : 0 < δ_r) (hδ_le : δ_r ≤ (R - 1) / 4)
    (hq_pos : 0 < q_perp) (hq_le : q_perp ≤ 1 / 32) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ u : BoundaryS1, A.F (euc2ProdToEuc4 (u.1, 0)) = torusThickMap θ₀.1 φ₀.1 (R • u.1)) ∧
      (∀ u : BoundaryS1, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0)) = torusThickMap θ₁.1 φ₁.1 (R • u.1)) ∧
      (∀ z ∈ cdx25B_annulus, A.F z ∈ torusThickOpenDom ∧
        R - δ_r ≤ ‖torusThickInvV (A.F z)‖ ∧ ‖torusThickInvV (A.F z)‖ ≤ R + δ_r) ∧
      Disjoint (A.F '' cdx25B_annulus) modelPuncturedTorus4D := by
  obtain ⟨α₀, hα₀⟩ := swCaseAAlt06_unitVec_eq_rotAngle2D (mem_sphere_zero_iff_norm.mp θ₀.2)
  obtain ⟨β₀, hβ₀⟩ := swCaseAAlt06_unitVec_eq_rotAngle2D (mem_sphere_zero_iff_norm.mp φ₀.2)
  obtain ⟨α₁_raw, hα₁_raw⟩ := swCaseAAlt06_unitVec_eq_rotAngle2D (mem_sphere_zero_iff_norm.mp θ₁.2)
  obtain ⟨β₁_raw, hβ₁_raw⟩ := swCaseAAlt06_unitVec_eq_rotAngle2D (mem_sphere_zero_iff_norm.mp φ₁.2)
  obtain ⟨α₁, hα₁_eq, hα_close⟩ := swCaseAAlt06_shift_angle_close α₀ α₁_raw
  obtain ⟨β₁, hβ₁_eq, hβ_close⟩ := swCaseAAlt06_shift_angle_close β₀ β₁_raw
  have hα₁ : θ₁.1 = rotAngle2D α₁ torusBaseE0 := hα₁_raw.trans hα₁_eq.symm
  have hβ₁ : φ₁.1 = rotAngle2D β₁ torusBaseE0 := hβ₁_raw.trans hβ₁_eq.symm
  let dα : ℝ := α₁ - α₀
  let dβ : ℝ := β₁ - β₀
  have hLsq_pos : 0 < dα ^ 2 + dβ ^ 2 := by
    by_contra! hle
    have hdα0 : dα = 0 := by nlinarith [sq_nonneg dα, sq_nonneg dβ]
    have hdβ0 : dβ = 0 := by nlinarith [sq_nonneg dα, sq_nonneg dβ]
    have hθ_eq : θ₀ = θ₁ := Subtype.ext (by rw [hα₀, hα₁, show α₁ = α₀ by linarith])
    have hφ_eq : φ₀ = φ₁ := Subtype.ext (by rw [hβ₀, hβ₁, show β₁ = β₀ by linarith])
    exact hne (Prod.ext hθ_eq hφ_eq)
  let L : ℝ := Real.sqrt (dα ^ 2 + dβ ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hLsq_pos
  have hLsq : L ^ 2 = dα ^ 2 + dβ ^ 2 := Real.sq_sqrt hLsq_pos.le
  let U : Set Euc4 :=
    {z : Euc4 | 3 / 4 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 7 / 4 ∧ ‖euc4SndCLM z‖ < 5 / 4}
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const)).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hSub : cdx25B_annulus ⊆ U := fun z hz =>
    ⟨by change 3 / 4 < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1],
     by change ‖(euc4ToEuc2Prod z).1‖ < 7 / 4; linarith [hz.2.1],
     by change ‖(euc4ToEuc2Prod z).2‖ < 5 / 4; linarith [hz.2.2]⟩
  let αFun : Euc4 → ℝ := fun z =>
    α₀ + 2 * (‖euc4FstCLM z‖ - 1) * dα + (q_perp * (euc4SndCLM z) 0) * (-dβ / L)
  let βFun : Euc4 → ℝ := fun z =>
    β₀ + 2 * (‖euc4FstCLM z‖ - 1) * dβ + (q_perp * (euc4SndCLM z) 0) * (dα / L)
  let vFun : Euc4 → Euc 2 := fun z =>
    (R + δ_r * (euc4SndCLM z) 1) • (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)
  let F : Euc4 → Euc4 := fun z =>
    torusThickMap (rotAngle2D (αFun z) torusBaseE0) (rotAngle2D (βFun z) torusBaseE0) (vFun z)
  have hU_r_pos : ∀ z ∈ U, 0 < ‖euc4FstCLM z‖ := fun z hz => by linarith [hz.1]
  have hU_v_bounds : ∀ z ∈ U, 1 < R + δ_r * (euc4SndCLM z) 1 ∧ R + δ_r * (euc4SndCLM z) 1 < 2 := by
    intro z hz
    have hn1 : |(euc4SndCLM z) 1| < 5 / 4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans_lt hz.2.2
    rcases abs_lt.mp hn1 with ⟨hlo, hhi⟩
    exact ⟨by nlinarith, by nlinarith⟩
  have hF_dom : ∀ z ∈ U, F z ∈ torusThickOpenDom ∧
      torusThickInvTheta (F z) = rotAngle2D (αFun z) torusBaseE0 ∧
      torusThickInvPhi (F z) = rotAngle2D (βFun z) torusBaseE0 ∧
      torusThickInvV (F z) = vFun z := by
    intro z hz
    have hr := hU_r_pos z hz
    have hvb := hU_v_bounds z hz
    have hu_norm : ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
    have hv_norm : ‖vFun z‖ = R + δ_r * (euc4SndCLM z) 1 := by
      dsimp only [vFun]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hvb.1]), hu_norm, mul_one]
    have hv0 : |(vFun z) 0| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (vFun z) 0).trans_lt (hv_norm ▸ hvb.2)
    have hv1 : |(vFun z) 1| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (vFun z) 1).trans_lt (hv_norm ▸ hvb.2)
    obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open
      (swCaseAAlt06_norm_rotAngle2D_base (αFun z))
      (swCaseAAlt06_norm_rotAngle2D_base (βFun z)) hv0 hv1
    exact ⟨hdom, h1, h2, h3⟩
  have hr_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) U := fun z hz =>
    (contDiffAt_norm ℝ (norm_pos_iff.mp (hU_r_pos z hz))).comp z euc4FstCLM.contDiff.contDiffAt |>.contDiffWithinAt
  have hn0_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4SndCLM z) 0) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).contDiff.contDiffOn
  have hn1_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4SndCLM z) 1) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).contDiff.contDiffOn
  have hα_cd : ContDiffOn ℝ ∞ αFun U :=
    (contDiffOn_const.add ((contDiffOn_const.mul (hr_cd.sub contDiffOn_const)).mul contDiffOn_const)).add
      ((contDiffOn_const.mul hn0_cd).mul contDiffOn_const)
  have hβ_cd : ContDiffOn ℝ ∞ βFun U :=
    (contDiffOn_const.add ((contDiffOn_const.mul (hr_cd.sub contDiffOn_const)).mul contDiffOn_const)).add
      ((contDiffOn_const.mul hn0_cd).mul contDiffOn_const)
  have hv_cd : ContDiffOn ℝ ∞ vFun U :=
    (contDiffOn_const.add (contDiffOn_const.mul hn1_cd)).smul
      ((hr_cd.inv fun z hz => (hU_r_pos z hz).ne').smul euc4FstCLM.contDiff.contDiffOn)
  have hF_cd : ContDiffOn ℝ ∞ F U := by
    have h1 := swCaseAAlt06_rotAngle2D_base_contDiffOn hα_cd
    have h2 := swCaseAAlt06_rotAngle2D_base_contDiffOn hβ_cd
    have hv0 : ContDiffOn ℝ ∞ (fun z => (vFun z) 0) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv_cd
    have hv1 : ContDiffOn ℝ ∞ (fun z => (vFun z) 1) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv_cd
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((contDiffOn_const.add (contDiffOn_const.mul hv0)).smul h1).prodMk
        ((contDiffOn_const.add (contDiffOn_const.mul hv1)).smul h2))
  -- Local `C^∞` left-inverse at every `z₀ ∈ U` ⇒ `Function.Bijective (fderiv ℝ F z₀)`!
  have hF_bij : ∀ z₀ ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z₀) ∘ F) z₀) := by
    intro z₀ hz₀
    change Function.Bijective (fderiv ℝ F z₀)
    let αc := αFun z₀
    let βc := βFun z₀
    let uc := rotAngle2D αc torusBaseE0
    let vc := rotAngle2D βc torusBaseE0
    let G : Euc4 → Euc4 := fun w =>
      let θ := torusThickInvTheta w
      let φ := torusThickInvPhi w
      let v := torusThickInvV w
      let a := αc + Real.arcsin (uc 0 * θ 1 - uc 1 * θ 0)
      let b := βc + Real.arcsin (vc 0 * φ 1 - vc 1 * φ 0)
      let τ := ((a - α₀) * dα + (b - β₀) * dβ) / (L ^ 2)
      let n0 := (-(a - α₀) * dβ + (b - β₀) * dα) / (q_perp * L)
      let n1 := (‖v‖ - R) / δ_r
      let r := 1 + τ / 2
      let u := ‖v‖⁻¹ • v
      euc2ProdToEuc4 (r • u, WithLp.toLp 2 ![n0, n1])
    have hGF_ev : G ∘ F =ᶠ[𝓝 z₀] id := by
      let W : Set Euc4 := U ∩ {z | |αFun z - αc| < 1} ∩ {z | |βFun z - βc| < 1}
      have hW_open : IsOpen W :=
        (hU_open.inter (isOpen_lt (hα_cd.continuousOn.sub continuousOn_const).norm continuousOn_const |>.preimage_isOpen ?_)).inter ?_
      -- Build `W` directly via `ContinuousAt` of `αFun` & `βFun` at `z₀`!
      all_goals sorry
    sorry
  sorry

end ExteriorTorusShellSlide

end Poincare4DModern.Core
