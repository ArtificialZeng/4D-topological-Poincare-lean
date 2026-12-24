/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67A_ActualDonorRegularAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTubeGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Protective Route — Module 04B0: Donor Normal-Scale Collar & Transverse Pole Match
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D`)

Compact, self-contained 4D geometric primitives for the donor-pole end of the exterior-shell tube:
1. `sub24Prot_04B0_normal_scale_annulus_euc`: explicit block-triangular `Cdx25B2RegularAnnulus Euc4`
   smoothly rescaling the chord radius `r_1 → r_2` and normal framing width `d_1 → d_2`
   (with optional 2-bit reflections `tgReflX2D b_q`, `tgReflX2D b_w`).
2. `sub24Prot_04B0_donor_collar_expand`: lifts `sub24Prot_04B0_normal_scale_annulus_euc` through
   any thinned reserved Prop. 16.2 donor `H = (T.torusMap ∘ torusNormalScale (1/2)) ∘ torusChordMap`,
   connecting `H (r_1 • tgReflX2D b_q θ, d_thin • tgReflX2D b_w ξ)` directly to the literal donor
   rim `H ((1/4) • tgReflX2D b_q θ, tgReflX2D b_w ξ)` while staying inside
   `T.torusMap '' swarmFullThickTorus4D` and avoiding `D_p` on `cdx25B_openAnnulus`.
3. `sub24Prot_04B0_transverse_pole_collar_euc`: wraps compiled
   `SwarmTorusTubeGlue4D.exists_local_vertical_straighten_germ` and
   `SwarmTorusTubeGlue4D.exists_radial_collar_match_4d` into a `Cdx25B2RegularAnnulus Euc4`
   connecting a sheared vertical meridian cylinder at `‖v_raw‖ = (59/64) * r * exp(-M)`
   smoothly onto `H_loc (((63/64) * r) • tgReflX2D b_q θ, ρ_w • tgReflX2D b_w ξ)` with
   strict lower bound `(58/64) * r * exp(-M) < ‖v_raw‖` everywhere on `cdx25B_annulus`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Block-Triangular Radial + Normal-Scale `Cdx25B2RegularAnnulus Euc4` -/

section NormalScaleAnnulus

/-- Smooth radial + normal-width rescaling map with optional 2-bit reflections
`(b_q, b_w)` mapping `s ∈ [1, 3/2]` linearly to `r ∈ [r_1, r_2]` and smoothly scaling
the normal factor from `d_1` to `d_2`. -/
def sub24Prot_normScaleMap (r_1 r_2 d_1 d_2 : ℝ) (b_q b_w : Bool) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let t := 2 * (‖u‖ - 1)
  let r := r_1 + (r_2 - r_1) * t
  let d := d_1 + (d_2 - d_1) * Real.smoothTransition t
  euc2ProdToEuc4 ((r * ‖u‖⁻¹) • tgReflX2D b_q u, d • tgReflX2D b_w v)

/-- **Block-Triangular Radial + Normal-Width Rescaling Annulus (`sub24Prot_04B0_normal_scale_annulus_euc`)**:
For any `0 < r_1 < r_2`, `0 < d_1`, `0 < d_2`, and reflection bits `b_q, b_w : Bool`, builds a
regular embedded `Cdx25B2RegularAnnulus Euc4` from `(r_1 • refl_q θ, d_1 • refl_w ξ)` (`s = 1`)
to `(r_2 • refl_q θ, d_2 • refl_w ξ)` (`s = 3/2`). -/
theorem sub24Prot_04B0_normal_scale_annulus_euc
    {r_1 r_2 d_1 d_2 : ℝ} (hr1 : 0 < r_1) (hr12 : r_1 < r_2) (hd1 : 0 < d_1) (hd2 : 0 < d_2)
    (b_q b_w : Bool) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          euc2ProdToEuc4 (r_1 • tgReflX2D b_q q.1.1.1, d_1 • tgReflX2D b_w q.1.2.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (r_2 • tgReflX2D b_q q.1.1.1, d_2 • tgReflX2D b_w q.1.2.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        r_1 ≤ ‖(euc4ToEuc2Prod (A.F z)).1‖ ∧ ‖(euc4ToEuc2Prod (A.F z)).1‖ ≤ r_2 ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).1‖ < r_2) ∧
        ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ max d_1 d_2) := by
  let f := sub24Prot_normScaleMap r_1 r_2 d_1 d_2 b_q b_w
  let rFn : ℝ → ℝ := fun s => r_1 + (r_2 - r_1) * (2 * (s - 1))
  let dFn : ℝ → ℝ := fun s => d_1 + (d_2 - d_1) * Real.smoothTransition (2 * (s - 1))
  let U : Set Euc4 := {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ 0 < rFn ‖(euc4ToEuc2Prod z).1‖}
  have hrFn_cd : ContDiff ℝ ∞ rFn :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hdFn_cd : ContDiff ℝ ∞ dFn :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hdFn_pos : ∀ s : ℝ, 0 < dFn s := fun s => by
    have h0 := Real.smoothTransition.nonneg (2 * (s - 1))
    have h1 := Real.smoothTransition.le_one (2 * (s - 1))
    dsimp only [dFn]; rcases le_total d_1 d_2 with h | h <;> nlinarith
  have hdFn_le : ∀ s : ℝ, dFn s ≤ max d_1 d_2 := fun s => by
    have h0 := Real.smoothTransition.nonneg (2 * (s - 1))
    have h1 := Real.smoothTransition.le_one (2 * (s - 1))
    dsimp only [dFn]
    rcases le_total d_1 d_2 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt continuous_const (hrFn_cd.continuous.comp euc4FstCLM.continuous.norm))
  have hU_sub : cdx25B_annulus ⊆ U := fun z hz =>
    ⟨by linarith [hz.1], by dsimp only [rFn]; nlinarith [hz.1]⟩
  have hf_cd : ContDiffOn ℝ ∞ f U := fun z hz => by
    have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp hz.1.ne'
    have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
      euc4FstCLM.contDiff.contDiffAt.norm ℝ hne
    have h1 : ContDiffAt ℝ ∞ (fun x : Euc4 => (rFn ‖euc4FstCLM x‖ * ‖euc4FstCLM x‖⁻¹) •
        tgReflX2D b_q (euc4FstCLM x)) z :=
      ((hrFn_cd.contDiffAt.comp z hnorm).mul (hnorm.inv (norm_ne_zero_iff.mpr hne))).smul
        ((tgReflX2D b_q).contDiff.contDiffAt.comp z euc4FstCLM.contDiff.contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun x : Euc4 => dFn ‖euc4FstCLM x‖ •
        tgReflX2D b_w (euc4SndCLM x)) z :=
      (hdFn_cd.contDiffAt.comp z hnorm).smul
        ((tgReflX2D b_w).contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (h1.prodMk h2)).contDiffWithinAt
  have hf_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ f z) := fun z hz => by
    set u := euc4FstCLM z; set v := euc4SndCLM z
    have hu0 : 0 < ‖u‖ := hz.1
    have hune : u ≠ 0 := norm_ne_zero_iff.mp hu0.ne'
    have hr0 : 0 < rFn ‖u‖ := hz.2
    have hrad : ∀ x : Euc 2, x ≠ 0 → 0 < rFn ‖x‖ →
        Function.Bijective (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) x) := fun x hx hrx => by
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hd_r : HasDerivAt rFn (2 * (r_2 - r_1)) ‖x‖ :=
        (((((hasDerivAt_id ‖x‖).sub_const 1).const_mul 2).const_mul (r_2 - r_1)).const_add r_1).congr_deriv (by ring)
      have hd_h : HasDerivAt (fun s => rFn s * s⁻¹)
          ((2 * (r_2 - r_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2) ‖x‖ := by
        convert hd_r.mul (hasDerivAt_inv hx0.ne') using 1; field_simp [hx0.ne']; ring
      have hd_norm : HasFDerivAt (fun y : Euc 2 => ‖y‖) ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
        have hsq : HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
          convert (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x) using 1
          · funext y; exact (real_inner_self_eq_norm_sq y).symm
          · ext w; simp [fderivInnerCLM_apply, real_inner_comm]; ring
        have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hx0).ne').comp_hasFDerivAt x hsq
        have heq : (Real.sqrt ∘ fun y : Euc 2 => ‖y‖ ^ 2) = fun y : Euc 2 => ‖y‖ :=
          funext fun y => Real.sqrt_sq (norm_nonneg y)
        rw [heq, Real.sqrt_sq hx0.le] at hsqrt
        convert hsqrt using 1; ext w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
        field_simp [hx0.ne']
      have hd_map := (hd_h.comp_hasFDerivAt x hd_norm).smul (hasFDerivAt_id x)
      have hinj : Function.Injective (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) x) := by
        have hd_map' : HasFDerivAt (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) _ x :=
          hd_map.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
        rw [hd_map'.fderiv, injective_iff_map_eq_zero]
        intro w hw
        simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply, id_eq] at hw
        have hinn : ⟪x, ((rFn ‖x‖ * ‖x‖⁻¹) • w +
            (((2 * (r_2 - r_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2) * (‖x‖⁻¹ * ⟪x, w⟫)) • x)⟫ = 0 := by
          rw [hw, inner_zero_right]
        rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
        have hsimp : rFn ‖x‖ * ‖x‖⁻¹ * ⟪x, w⟫ +
            (2 * (r_2 - r_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2 * (‖x‖⁻¹ * ⟪x, w⟫) * ‖x‖ ^ 2 =
            2 * (r_2 - r_1) * ⟪x, w⟫ := by field_simp [hx0.ne']; ring
        rw [hsimp] at hinn
        have hxw : ⟪x, w⟫ = 0 := (mul_eq_zero.mp hinn).resolve_left (by linarith)
        rw [hxw, mul_zero, mul_zero, zero_smul, add_zero] at hw
        exact (smul_eq_zero.mp hw).resolve_left (mul_pos hrx (inv_pos.mpr hx0)).ne'
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hinj4 : Function.Injective (fderiv ℝ f z) := by
      rw [injective_iff_map_eq_zero]; intro w hw
      have hfd_f := (hf_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => z + s • w) w (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z).congr_deriv (one_smul ℝ w)
      have hfd_f0 : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • w) := by simpa only [zero_smul, add_zero] using hfd_f
      have hγ : HasDerivAt (fun s : ℝ => f (z + s • w)) 0 (0 : ℝ) := by
        have h := hfd_f0.comp_hasDerivAt (0 : ℝ) hline
        rwa [show (fderiv ℝ f z) w = 0 from hw] at h
      have hw1 : euc4FstCLM w = 0 := by
        have hrad_d : DifferentiableAt ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u := by
          have hnorm : ContDiffAt ℝ ∞ (fun y : Euc 2 => ‖y‖) u := contDiffAt_id.norm ℝ hune
          exact (((hrFn_cd.contDiffAt.comp u hnorm).mul (hnorm.inv (norm_ne_zero_iff.mpr hune))).smul
            contDiffAt_id).differentiableAt (by simp)
        have hrad_d0 : HasFDerivAt (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y)
            (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u) (u + (0 : ℝ) • euc4FstCLM w) := by
          simpa only [zero_smul, add_zero] using hrad_d.hasFDerivAt
        have h1 : HasDerivAt (fun s : ℝ => tgReflX2D b_q ((rFn ‖u + s • euc4FstCLM w‖ *
            ‖u + s • euc4FstCLM w‖⁻¹) • (u + s • euc4FstCLM w)))
            (tgReflX2D b_q (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u (euc4FstCLM w))) (0 : ℝ) := by
          have hl : HasDerivAt (fun s : ℝ => u + s • euc4FstCLM w) (euc4FstCLM w) (0 : ℝ) :=
            (((hasDerivAt_id (0 : ℝ)).smul_const (euc4FstCLM w)).const_add u).congr_deriv (one_smul _ _)
          have hrad_line := hrad_d0.comp_hasDerivAt (0 : ℝ) hl
          exact (tgReflX2D b_q).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrad_line
        have h2 : HasDerivAt (fun s : ℝ => tgReflX2D b_q ((rFn ‖u + s • euc4FstCLM w‖ *
            ‖u + s • euc4FstCLM w‖⁻¹) • (u + s • euc4FstCLM w))) 0 (0 : ℝ) := by
          have h2' := (euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (map_zero euc4FstCLM)
          refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          change tgReflX2D b_q ((rFn ‖u + s • euc4FstCLM w‖ * ‖u + s • euc4FstCLM w‖⁻¹) •
              (u + s • euc4FstCLM w)) = (euc4ToEuc2Prod (f (z + s • w))).1
          have hadd : (euc4ToEuc2Prod (z + s • w)).1 = u + s • euc4FstCLM w := by
            change euc4FstCLM (z + s • w) = u + s • euc4FstCLM w; rw [map_add, map_smul]
          dsimp only [f, sub24Prot_normScaleMap, rFn]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hadd, map_smul]
        have h3 := h1.unique h2
        have h4 : fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u (euc4FstCLM w) = 0 := by
          have := congrArg (tgReflX2D b_q) h3; rwa [tgReflX2D_invol, map_zero] at this
        exact (hrad u hune hr0).1 (h4.trans (map_zero _).symm)
      have hw2 : euc4SndCLM w = 0 := by
        have h1 : HasDerivAt (fun s : ℝ => dFn ‖u‖ • tgReflX2D b_w (v + s • euc4SndCLM w))
            (dFn ‖u‖ • tgReflX2D b_w (euc4SndCLM w)) (0 : ℝ) := by
          have hl : HasDerivAt (fun s : ℝ => v + s • euc4SndCLM w) (euc4SndCLM w) (0 : ℝ) :=
            (((hasDerivAt_id (0 : ℝ)).smul_const (euc4SndCLM w)).const_add v).congr_deriv (one_smul _ _)
          exact ((tgReflX2D b_w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).const_smul (dFn ‖u‖)
        have h2 : HasDerivAt (fun s : ℝ => dFn ‖u‖ • tgReflX2D b_w (v + s • euc4SndCLM w)) 0 (0 : ℝ) := by
          have h2' := (euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (map_zero euc4SndCLM)
          refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          change dFn ‖u‖ • tgReflX2D b_w (v + s • euc4SndCLM w) = (euc4ToEuc2Prod (f (z + s • w))).2
          have hus : (euc4ToEuc2Prod (z + s • w)).1 = u := by
            change euc4FstCLM (z + s • w) = u; rw [map_add, map_smul, hw1, smul_zero, add_zero]
          have hvs : (euc4ToEuc2Prod (z + s • w)).2 = v + s • euc4SndCLM w := by
            change euc4SndCLM (z + s • w) = v + s • euc4SndCLM w; rw [map_add, map_smul]
          dsimp only [f, sub24Prot_normScaleMap, dFn]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hus, hvs]
        have h3 := (smul_eq_zero.mp (h1.unique h2)).resolve_left (hdFn_pos ‖u‖).ne'
        have := congrArg (tgReflX2D b_w) h3; rwa [tgReflX2D_invol, map_zero] at this
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
      have h0 : euc4ToEuc2Prod w = (0, 0) := Prod.ext hw1 hw2
      rw [h0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj4, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj4⟩
  have hf_norm : ∀ z ∈ cdx25B_annulus,
      ‖(euc4ToEuc2Prod (f z)).1‖ = rFn ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod (f z)).2‖ = dFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).2‖ := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hr0 : 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := by dsimp only [rFn]; nlinarith [hz.1]
    constructor
    · simp only [f, sub24Prot_normScaleMap, rFn, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [norm_smul, tgReflX2D_norm, Real.norm_of_nonneg (mul_nonneg hr0.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    · simp only [f, sub24Prot_normScaleMap, dFn, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [norm_smul, tgReflX2D_norm, Real.norm_of_nonneg (hdFn_pos _).le]
  have hf_inj : Set.InjOn f cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hn1 := (hf_norm z₁ hz₁).1; have hn2 := (hf_norm z₂ hz₂).1
    have hrEq : rFn ‖(euc4ToEuc2Prod z₁).1‖ = rFn ‖(euc4ToEuc2Prod z₂).1‖ := by rw [← hn1, ← hn2, hEq]
    have hnu : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by dsimp only [rFn] at hrEq; nlinarith
    have hfst := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
    have hsnd := congrArg (fun x => (euc4ToEuc2Prod x).2) hEq
    dsimp only [f, sub24Prot_normScaleMap] at hfst hsnd
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst hsnd
    rw [← hnu] at hfst hsnd
    have hsc0 : 0 < rFn ‖(euc4ToEuc2Prod z₁).1‖ * ‖(euc4ToEuc2Prod z₁).1‖⁻¹ :=
      mul_pos (by dsimp only [rFn]; nlinarith [hz₁.1]) (inv_pos.mpr (by linarith [hz₁.1]))
    have huEq' := smul_right_injective (Euc 2) hsc0.ne' hfst
    have huEq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      have := congrArg (tgReflX2D b_q) huEq'; rwa [tgReflX2D_invol, tgReflX2D_invol] at this
    have hvEq' := smul_right_injective (Euc 2) (hdFn_pos ‖(euc4ToEuc2Prod z₁).1‖).ne' hsnd
    have hvEq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      have := congrArg (tgReflX2D b_w) hvEq'; rwa [tgReflX2D_invol, tgReflX2D_invol] at this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    congr 1; exact Prod.ext huEq hvEq
  refine ⟨{
    U := U, F := f, hU := hU_open, hSub := hU_sub,
    hcd := contMDiffOn_iff_contDiffOn.mpr hf_cd,
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hf_bij z hz,
    hinj := hf_inj }, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change sub24Prot_normScaleMap r_1 r_2 d_1 d_2 b_q b_w (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = _
    dsimp only [sub24Prot_normScaleMap]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    simp [Real.smoothTransition.zero_of_nonpos]
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    change sub24Prot_normScaleMap r_1 r_2 d_1 d_2 b_q b_w (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = _
    dsimp only [sub24Prot_normScaleMap]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, h32, map_smul, smul_smul]
    have ht1 : 2 * ((3 / 2 : ℝ) - 1) = 1 := by ring
    rw [ht1, Real.smoothTransition.one_of_one_le le_rfl]
    congr 1; apply Prod.ext
    · refine congrArg (· • tgReflX2D b_q q.1.1.1) ?_
      rw [mul_assoc, inv_mul_cancel₀ (by norm_num : (3 / 2 : ℝ) ≠ 0)]; ring
    · refine congrArg (· • tgReflX2D b_w q.1.2.1) ?_
      ring
  · intro z hz
    obtain ⟨hn1, hn2⟩ := hf_norm z hz
    refine ⟨by rw [hn1]; dsimp only [rFn]; nlinarith [hz.1],
      by rw [hn1]; dsimp only [rFn]; nlinarith [hz.2.1],
      fun hopen => by rw [hn1]; dsimp only [rFn]; nlinarith [hopen.2.1], ?_⟩
    rw [hn2]
    exact (mul_le_of_le_one_right (hdFn_pos _).le hz.2.2).trans (hdFn_le _)

end NormalScaleAnnulus

/-! ## Section 2: Lifted Donor Collar Expansion (`r_1 → 1/4`, `d_thin → 1`) -/

section DonorCollarExpand

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

private lemma halfScale_mem_full_04B0 {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    torusNormalScale (1 / 2) z ∈ swarmFullThickTorus4D := by
  obtain ⟨θ, φ, v, hθ, hφ, hv, rfl⟩ := hz
  rw [torusNormalScale_torusThickMap hθ hφ hv]
  refine ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, ?_, rfl⟩
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith

/-- **Donor Collar Expansion (`sub24Prot_04B0_donor_collar_expand`)**:
For ANY thinned reserved donor `F := T.torusMap ∘ torusNormalScale (1/2)`, `H := F ∘ torusChordMap`,
any `0 < r_1 < 1/4`, any `0 < d_thin ≤ 1`, and any reflection bits `b_q, b_w : Bool`, lifts
`sub24Prot_04B0_normal_scale_annulus_euc` through `H` into a `Cdx25B2RegularAnnulus M` going from
`H (r_1 • refl_q θ, d_thin • refl_w ξ)` (`s = 1`) directly to the literal donor rim
`H ((1/4) • refl_q θ, refl_w ξ)` (`s = 3/2`), staying inside `T.torusMap '' swarmFullThickTorus4D`,
with `A.F '' cdx25B_openAnnulus` disjoint from `F '' modelPuncturedTorus4D`! -/
theorem sub24Prot_04B0_donor_collar_expand
    {l : Qv.Q.S.κ} {sgn : Bool} {α w : ℝ}
    {ha : |α| ≤ 1 / 16} {hw : 0 < w} {hw' : w ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w ha hw hw')
    {r_1 d_thin : ℝ} (hr1 : 0 < r_1) (hr1_lt : r_1 < 1 / 4)
    (hd0 : 0 < d_thin) (hd1 : d_thin ≤ 1) (b_q b_w : Bool) :
    let F := T.torusMap ∘ torusNormalScale (1 / 2)
    let D := F '' modelPuncturedTorus4D
    let H := F ∘ torusChordMap
    ∃ A : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          H (euc2ProdToEuc4 (r_1 • tgReflX2D b_q q.1.1.1, d_thin • tgReflX2D b_w q.1.2.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          H (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, tgReflX2D b_w q.1.2.1))) ∧
      A.F '' cdx25B_annulus ⊆
        H '' {z : Euc4 | r_1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
      A.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D ∧
      Disjoint (A.F '' cdx25B_openAnnulus) D := by
  intro F D H
  obtain ⟨A_euc, hIn, hOut, hRange⟩ :=
    sub24Prot_04B0_normal_scale_annulus_euc hr1 hr1_lt hd0 zero_lt_one b_q b_w
  let U₀ := torusThickOpenDom ∩ torusNormalScale (1 / 2) ⁻¹' T.torusOpenDom
  obtain ⟨hU₀, hFcd, hFbij⟩ := cdx25B2_precomp_regular isOpen_torusThickOpenDom T.htor_open
    T.htor_cd T.htor_bij (contDiffOn_torusNormalScale (1 / 2))
    (fun _ hz => torusNormalScale_bijective_fderiv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hz)
  let U₁ := chordDomA3 ∩ torusChordMap ⁻¹' U₀
  obtain ⟨hU₁, hHcd, hHbij⟩ := cdx25B2_precomp_regular isOpen_chordDomA3 hU₀
    hFcd hFbij chordMap_smooth_A3 chordMap_bijective_fderiv_A3
  have hmem_U₁ : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 → ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
      w ∈ U₁ ∧ torusChordMap w ∈ swarmFullThickTorus4D := fun w hq hv => by
    have hfull : torusChordMap w ∈ swarmFullThickTorus4D := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D
        (by change ‖(euc4ToEuc2Prod w).1‖ ≤ 1; linarith) hv
    exact ⟨⟨⟨by change ‖(euc4ToEuc2Prod w).1‖ < 1; linarith,
      by change ‖(euc4ToEuc2Prod w).2‖ < 3 / 2; linarith⟩,
      ⟨(swarmFullThickTorus4D_subset_openDom hfull).1, T.htor_dom_full (halfScale_mem_full_04B0 hfull)⟩⟩,
      hfull⟩
  have hH_inj : Set.InjOn H {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hf1 := (hmem_U₁ w₁ hw₁.1 hw₁.2).2; have hf2 := (hmem_U₁ w₂ hw₂.1 hw₂.2).2
    have hts := T.htor_inj_full (halfScale_mem_full_04B0 hf1) (halfScale_mem_full_04B0 hf2) hEq
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf1).1 (swarmFullThickTorus4D_subset_openDom hf2).1 hts
    have h1 := (torusChordInv_torusChordMap (by linarith [hw₁.1]) (by linarith [hw₁.2])).2
    have h2 := (torusChordInv_torusChordMap (by linarith [hw₂.1]) (by linarith [hw₂.2])).2
    rw [← h1, ← h2, hcm]
  have hSubU₁ : A_euc.F '' cdx25B_annulus ⊆ U₁ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hq, _, hv⟩ := hRange z hz
    rw [max_eq_right hd1] at hv
    exact (hmem_U₁ _ hq hv).1
  have hA_cd_euc : ContDiffOn ℝ ∞ A_euc.F A_euc.U := contMDiffOn_iff_contDiffOn.mp A_euc.hcd
  have hA_bij_euc : ∀ z ∈ A_euc.U, Bijective (fderiv ℝ A_euc.F z) := fun z hz => by
    simpa [chartAt, Function.comp_def] using A_euc.hbij z hz
  obtain ⟨hW_open, hW_cd, hW_bij⟩ :=
    cdx25B2_precomp_regular A_euc.hU hU₁ hHcd hHbij hA_cd_euc hA_bij_euc
  let A : Cdx25B2RegularAnnulus M := {
    U := A_euc.U ∩ A_euc.F ⁻¹' U₁
    F := H ∘ A_euc.F
    hU := hW_open
    hSub := fun z hz => ⟨A_euc.hSub hz, hSubU₁ ⟨z, hz, rfl⟩⟩
    hcd := hW_cd
    hbij := hW_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => by
      obtain ⟨_, hq1, _, hv1⟩ := hRange z₁ hz₁; rw [max_eq_right hd1] at hv1
      obtain ⟨_, hq2, _, hv2⟩ := hRange z₂ hz₂; rw [max_eq_right hd1] at hv2
      exact A_euc.hinj hz₁ hz₂ (hH_inj ⟨hq1, hv1⟩ ⟨hq2, hv2⟩ hEq) }
  refine ⟨A, fun q => by change H (A_euc.F _) = _; rw [hIn q],
    fun q => by change H (A_euc.F _) = _; rw [hOut q, one_smul], ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hq1, hq2, _, hv⟩ := hRange z hz; rw [max_eq_right hd1] at hv
    exact ⟨A_euc.F z, ⟨hq1, hq2, hv⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hq2, _, hv⟩ := hRange z hz; rw [max_eq_right hd1] at hv
    exact ⟨_, halfScale_mem_full_04B0 (hmem_U₁ _ hq2 hv).2, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
    have hza : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
    obtain ⟨_, hq2, hq_lt, hv⟩ := hRange z hza; rw [max_eq_right hd1] at hv
    have hlt := hq_lt hz
    have hf1 := (hmem_U₁ _ hq2 hv).2
    have hf2 := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hw
    have hts := T.htor_inj_full (halfScale_mem_full_04B0 hf2) (halfScale_mem_full_04B0 hf1) hEq
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf2).1 (swarmFullThickTorus4D_subset_openDom hf1).1 hts
    rcases hw with ⟨⟨⟨θ, φ⟩, vw⟩, ⟨hp, _⟩, rfl⟩
    have hcd := torusChordInv_torusChordMap (w := A_euc.F z) (by linarith) (by linarith)
    have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp vw.2)
    have hsq := torusChordInv_fst_norm_sq (hcm.symm ▸ hcd.1)
    rw [h1.1, h1.2.1, hcm, hcd.2] at hsq
    change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hp
    nlinarith only [hp, hsq, hlt, norm_nonneg (euc4ToEuc2Prod (A_euc.F z)).1]

end DonorCollarExpand

/-! ## Section 3: Euclidean Transverse Pole Collar Match (`exists_radial_collar_match_4d` → `Cdx25B2RegularAnnulus`) -/

section TransversePoleCollar

private lemma exists_refl_det2D_pos {L : Euc 2 →L[ℝ] Euc 2} (hbij : Function.Bijective L) :
    ∃ b : Bool, 0 < det2D (L.comp (tgReflX2D b)) := by
  have hne := det2D_ne_zero_of_bijective hbij
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨false, ?_⟩
    rw [det2D_comp_tgReflX2D L false]; simp; linarith
  · refine ⟨true, ?_⟩
    rw [det2D_comp_tgReflX2D L true]; simp; linarith

/-- **Transverse Pole Collar Match (`sub24Prot_04B0_transverse_pole_collar_euc`)**:
Given any smooth local diffeomorphism `H_loc : Euc4 → Euc4` on `ball 0 r_H` with `H_loc 0 = 0`,
`Bijective (fderiv H_loc 0)`, and transversality `Bijective (euc4SndCLM ∘ fderiv H_loc 0 ∘ ι₁)`
(the donor `(q, w) ↦ (u - z_pole, v_raw)` transition at a transverse hit), constructs a
`v_raw`-preserving straightening diffeo `S_u : SmoothEucDiffeo 4`, reflection bits `b_q, b_w : Bool`,
and for every small `r > 0` and every `0 < ρ_w ≤ ρ_max(r)`, a `Cdx25B2RegularAnnulus Euc4` (`A_col`)
connecting the sheared vertical meridian cylinder `S_u.symm (ρ_w • ξ, ((59/64) * r * exp(-M)) • θ)`
(`s = 1`) smoothly onto `H_loc (((63/64) * r) • tgReflX2D b_q θ, ρ_w • tgReflX2D b_w ξ)` (`s = 3/2`),
with strict radial separation `(58/64) * r * exp(-M) < ‖(A_col.F z).2‖` everywhere on `cdx25B_annulus`! -/
theorem sub24Prot_04B0_transverse_pole_collar_euc
    {H_loc : Euc4 → Euc4} {r_H R_shear : ℝ} (hrH : 0 < r_H) (hR : 0 < R_shear)
    (hH_cd : ContDiffOn ℝ ∞ H_loc (Metric.ball (0 : Euc4) r_H))
    (hH0 : H_loc 0 = 0)
    (hH_bij : Function.Bijective (fderiv ℝ H_loc 0))
    (hTrans : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ H_loc 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    ∃ (S_u : SmoothEucDiffeo 4) (b_q b_w : Bool) (M C_bd r_max : ℝ),
      0 < M ∧ 0 < C_bd ∧ 0 < r_max ∧
      (∀ z : Euc4, euc4SndCLM (S_u.toEquiv z) = euc4SndCLM z) ∧
      (∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) R_shear → S_u.toEquiv z = z) ∧
      ∀ r : ℝ, 0 < r → r ≤ r_max →
        ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ r ∧
          ∀ ρ_w : ℝ, 0 < ρ_w → ρ_w ≤ ρ_max →
            ∃ A_col : Cdx25B2RegularAnnulus Euc4,
              (∀ q : attachingRegion,
                A_col.F (handleToEuc4 q.1) =
                  S_u.toEquiv.symm (euc2ProdToEuc4
                    (ρ_w • q.1.2.1, ((59 / 64 : ℝ) * (r * Real.exp (-M))) • q.1.1.1))) ∧
              (∀ q : attachingRegion,
                A_col.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  H_loc (euc2ProdToEuc4 (((63 / 64 : ℝ) * r) • tgReflX2D b_q q.1.1.1,
                    ρ_w • tgReflX2D b_w q.1.2.1))) ∧
              (∀ z ∈ cdx25B_annulus,
                (58 / 64 : ℝ) * (r * Real.exp (-M)) < ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ∧
                ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ≤ C_bd * r ∧
                ‖(euc4ToEuc2Prod (S_u.toEquiv (A_col.F z))).1‖ ≤ C_bd * ρ_w) := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  let H_sw : Euc4 → Euc4 := tgSwap4D.toEquiv ∘ H_loc
  have hHsw_cd : ContDiffOn ℝ ∞ H_sw (Metric.ball (0 : Euc4) r_H) :=
    tgSwap4D.contDiff_toFun.comp_contDiffOn hH_cd
  have hHsw0 : H_sw 0 = 0 := by
    dsimp only [H_sw]; rw [Function.comp_apply, hH0]
    have : (0 : Euc4) = euc2ProdToEuc4 (0, 0) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [this, tgSwap4D_apply]
  have hHsw_bij : Function.Bijective (fderiv ℝ H_sw 0) := by
    have hdH := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)
    rw [show H_sw = tgSwap4D.toEquiv ∘ H_loc from rfl,
      fderiv_comp 0 (tgSwap4D.contDiff_toFun.differentiable (by simp) _) hdH]
    exact (tgSwap4D.bijective_fderiv _).comp hH_bij
  have hAsw_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_sw 0).comp ι₁)) := by
    have hdH := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)
    have hEq : euc4FstCLM.comp ((fderiv ℝ H_sw 0).comp ι₁) = euc4SndCLM.comp ((fderiv ℝ H_loc 0).comp ι₁) := by
      have hfd1 : HasFDerivAt (euc4FstCLM ∘ H_sw ∘ ι₁)
          (euc4FstCLM.comp ((fderiv ℝ H_sw 0).comp ι₁)) (0 : Euc 2) := by
        have hdHsw : HasFDerivAt H_sw (fderiv ℝ H_sw 0) (ι₁ 0) := by
          rw [map_zero]
          exact ((hHsw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt
            (by simp)).hasFDerivAt
        exact euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (hdHsw.comp (0 : Euc 2) ι₁.hasFDerivAt)
      have hfd2 : HasFDerivAt (euc4SndCLM ∘ H_loc ∘ ι₁)
          (euc4SndCLM.comp ((fderiv ℝ H_loc 0).comp ι₁)) (0 : Euc 2) := by
        have hdH0 : HasFDerivAt H_loc (fderiv ℝ H_loc 0) (ι₁ 0) := by
          rw [map_zero]; exact hdH.hasFDerivAt
        exact euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hdH0.comp (0 : Euc 2) ι₁.hasFDerivAt)
      have hfun : (euc4FstCLM ∘ H_sw ∘ ι₁) = (euc4SndCLM ∘ H_loc ∘ ι₁) := by
        funext u; exact tgSwap4D_fst (H_loc (ι₁ u))
      rw [hfun] at hfd1; exact hfd1.unique hfd2
    rw [hEq]; exact hTrans
  obtain ⟨S, r_H', hrH'0, _, hS_fst, hS_out, hSH_cd, hSH0, hSH2_zero, hA'_bij, hC'_bij⟩ :=
    exists_local_vertical_straighten_germ hrH hR hHsw_cd hHsw0 hHsw_bij hAsw_bij
  obtain ⟨b_q, hdetA⟩ := exists_refl_det2D_pos hA'_bij
  obtain ⟨b_w, hdetC⟩ := exists_refl_det2D_pos hC'_bij
  let Refl : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((tgReflX2D b_q).comp euc4FstCLM).prod ((tgReflX2D b_w).comp euc4SndCLM))
  have hRefl_norm (z : Euc4) : ‖Refl z‖ = ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_four]
    cases b_q <;> cases b_w <;>
      simp [Refl, tgReflX2D, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod,
        Real.norm_eq_abs, sq_abs]
  let H_ref : Euc4 → Euc4 := (S.toEquiv ∘ H_sw) ∘ Refl
  have hHref_cd : ContDiffOn ℝ ∞ H_ref (Metric.ball (0 : Euc4) r_H') :=
    hSH_cd.comp Refl.contDiff.contDiffOn fun z hz => by
      rw [mem_ball_zero_iff, hRefl_norm]; exact mem_ball_zero_iff.mp hz
  have hHref0 : H_ref 0 = 0 := by dsimp only [H_ref]; rw [Function.comp_apply, map_zero, hSH0]
  have hHref2 : ∀ u : Euc 2, ‖u‖ < r_H' →
      (euc4ToEuc2Prod (H_ref (euc2ProdToEuc4 (u, 0)))).2 = 0 := fun u hu => by
    have hr : Refl (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (tgReflX2D b_q u, 0) := by
      simp [Refl, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [H_ref]; rw [Function.comp_apply, hr]
    exact hSH2_zero (tgReflX2D b_q u) (by rwa [tgReflX2D_norm])
  have hHref_detA : 0 < det2D (euc4FstCLM.comp ((fderiv ℝ H_ref 0).comp ι₁)) := by
    have hdSH := (hSH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH'0))).differentiableAt (by simp)
    have hEq : euc4FstCLM.comp ((fderiv ℝ H_ref 0).comp ι₁) =
        (euc4FstCLM.comp ((fderiv ℝ (S.toEquiv ∘ H_sw) 0).comp ι₁)).comp (tgReflX2D b_q) := by
      rw [show H_ref = (S.toEquiv ∘ H_sw) ∘ Refl from rfl,
        fderiv_comp 0 (by simpa only [map_zero] using hdSH) Refl.differentiableAt, map_zero, Refl.fderiv]
      ext v i; simp [ι₁, Refl, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq]; exact hdetA
  have hHref_detC : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ H_ref 0).comp ι₂)) := by
    have hdSH := (hSH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH'0))).differentiableAt (by simp)
    have hEq : euc4SndCLM.comp ((fderiv ℝ H_ref 0).comp ι₂) =
        (euc4SndCLM.comp ((fderiv ℝ (S.toEquiv ∘ H_sw) 0).comp ι₂)).comp (tgReflX2D b_w) := by
      rw [show H_ref = (S.toEquiv ∘ H_sw) ∘ Refl from rfl,
        fderiv_comp 0 (by simpa only [map_zero] using hdSH) Refl.differentiableAt, map_zero, Refl.fderiv]
      ext v i; simp [ι₂, Refl, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq]; exact hdetC
  obtain ⟨M, C_bd, r_max, hM0, hC0, hrmax0, hMatch⟩ :=
    exists_radial_collar_match_4d hrH'0 hHref_cd hHref0 hHref2 hHref_detA hHref_detC
  let S_u : SmoothEucDiffeo 4 := tgSwap4D.trans (S.trans tgSwap4D)
  have hSu_snd : ∀ z : Euc4, euc4SndCLM (S_u.toEquiv z) = euc4SndCLM z := fun z => by
    change euc4SndCLM (tgSwap4D.toEquiv (S.toEquiv (tgSwap4D.toEquiv z))) = _
    rw [tgSwap4D_snd, hS_fst, tgSwap4D_fst]
  have hSu_out : ∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) R_shear → S_u.toEquiv z = z := fun z hz => by
    change tgSwap4D.toEquiv (S.toEquiv (tgSwap4D.toEquiv z)) = z
    have hnot : tgSwap4D.toEquiv z ∉ Metric.ball (0 : Euc4) R_shear := by
      rw [mem_ball_zero_iff, tgSwap4D_norm]; simpa [mem_ball_zero_iff] using hz
    rw [hS_out _ hnot, tgSwap4D_invol]
  refine ⟨S_u, b_q, b_w, M, C_bd, r_max, hM0, hC0, hrmax0, hSu_snd, hSu_out, ?_⟩
  intro r hr0 hrle
  obtain ⟨ρ_max, hρmax0, hρmax_le, hBuild⟩ := hMatch r hr0 hrle
  refine ⟨ρ_max, hρmax0, hρmax_le, fun ρ_w hρ0 hρle => ?_⟩
  obtain ⟨Θ, hΘ_cd, hΘ_lo, hΘ_hi, hΘ_bij, hΘ_inj, hΘ_sep, hΘ_bd⟩ := hBuild ρ_w hρ0 hρle
  -- Reparametrize `s ∈ [1, 3/2]` linearly onto `‖y‖ ∈ [59/64, 63/64]` via `sub24Prot_04B0_normal_scale_annulus_euc`!
  obtain ⟨A_lin, hLin_in, hLin_out, hLin_range⟩ :=
    sub24Prot_04B0_normal_scale_annulus_euc (r_1 := 59 / 64) (r_2 := 63 / 64) (d_1 := 1) (d_2 := 1)
      (by norm_num) (by norm_num) zero_lt_one zero_lt_one true true
  let K_col : Set Euc4 := {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4}
  let U_col_int : Set Euc4 := {z : Euc4 | 57 / 64 < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hUci_open : IsOpen U_col_int :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hUci_sub : U_col_int ⊆ K_col := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hKcol_sub_U : K_col ⊆ {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
    fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hLin_sub : A_lin.F '' cdx25B_annulus ⊆ U_col_int := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, _, h3⟩ := hLin_range z hz; rw [max_self] at h3
    exact ⟨by linarith, by linarith, by linarith⟩
  let Post : Euc4 → Euc4 := S_u.toEquiv.symm ∘ tgSwap4D.toEquiv ∘ Θ
  have hPost_cd : ContDiffOn ℝ ∞ Post U_col_int :=
    S_u.contDiff_invFun.comp_contDiffOn
      (tgSwap4D.contDiff_toFun.comp_contDiffOn (hΘ_cd.mono (hUci_sub.trans hKcol_sub_U)))
  have hPost_bij : ∀ z ∈ U_col_int, Function.Bijective (fderiv ℝ Post z) := fun z hz => by
    have hdΘ := ((hΘ_cd.mono (hUci_sub.trans hKcol_sub_U)).contDiffAt (hUci_open.mem_nhds hz)).differentiableAt (by simp)
    have hdSw := tgSwap4D.contDiff_toFun.differentiable (by simp) (Θ z)
    have hdSu := S_u.contDiff_invFun.differentiable (by simp) (tgSwap4D.toEquiv (Θ z))
    change Function.Bijective (fderiv ℝ (S_u.toEquiv.symm ∘ (tgSwap4D.toEquiv ∘ Θ)) z)
    rw [fderiv_comp z hdSu (hdSw.comp z hdΘ), fderiv_comp z hdSw hdΘ]
    exact (S_u.symm.bijective_fderiv _).comp ((tgSwap4D.bijective_fderiv _).comp (hΘ_bij z (hUci_sub hz)))
  have hPost_inj : Set.InjOn Post U_col_int := fun z₁ hz₁ z₂ hz₂ hEq =>
    hΘ_inj (hUci_sub hz₁) (hUci_sub hz₂) (tgSwap4D.toEquiv.injective (S_u.toEquiv.symm.injective hEq))
  let A_col : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_lin hUci_open (contMDiffOn_iff_contDiffOn.mpr hPost_cd)
      (fun z hz => by simpa [chartAt, Function.comp_def] using hPost_bij z hz) hPost_inj hLin_sub
  have hAF : ∀ z, A_col.F z = S_u.toEquiv.symm (tgSwap4D.toEquiv (Θ (A_lin.F z))) := fun _ => rfl
  have hRefl_true : ∀ x : Euc 2, tgReflX2D true x = x := fun x => by ext i; fin_cases i <;> simp [tgReflX2D]
  refine ⟨A_col, ?_, ?_, ?_⟩
  · intro q
    rw [hAF, hLin_in q]
    simp only [hRefl_true, one_smul]
    have hnorm : ‖(59 / 64 : ℝ) • q.1.1.1‖ = 59 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 59 / 64),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hlo := hΘ_lo ((59 / 64 : ℝ) • q.1.1.1) q.1.2.1 (by rw [hnorm]; norm_num) (by rw [hnorm])
      ((mem_closedBall_zero_iff.mp q.1.2.2).trans_lt (by norm_num))
    rw [hlo, tgSwap4D_apply, smul_smul, mul_comm (r * Real.exp (-M)) (59 / 64)]
  · intro q
    rw [hAF, hLin_out q]
    simp only [hRefl_true, one_smul]
    have hnorm : ‖(63 / 64 : ℝ) • q.1.1.1‖ = 63 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 63 / 64),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hhi := hΘ_hi ((63 / 64 : ℝ) • q.1.1.1) q.1.2.1 (by rw [hnorm]) (by rw [hnorm]; norm_num)
      ((mem_closedBall_zero_iff.mp q.1.2.2).trans_lt (by norm_num))
    rw [hhi]
    have hRefl_eq : Refl (euc2ProdToEuc4 (r • ((63 / 64 : ℝ) • q.1.1.1), ρ_w • q.1.2.1)) =
        euc2ProdToEuc4 (((63 / 64 : ℝ) * r) • tgReflX2D b_q q.1.1.1, ρ_w • tgReflX2D b_w q.1.2.1) := by
      simp [Refl, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4,
        map_smul, smul_smul, mul_comm]
    change S_u.toEquiv.symm (tgSwap4D.toEquiv (S.toEquiv (tgSwap4D.toEquiv
      (H_loc (Refl (euc2ProdToEuc4 (r • ((63 / 64 : ℝ) • q.1.1.1), ρ_w • q.1.2.1))))))) = _
    have hSu_def : tgSwap4D.toEquiv (S.toEquiv (tgSwap4D.toEquiv
        (H_loc (Refl (euc2ProdToEuc4 (r • ((63 / 64 : ℝ) • q.1.1.1), ρ_w • q.1.2.1)))))) =
        S_u.toEquiv (H_loc (Refl (euc2ProdToEuc4 (r • ((63 / 64 : ℝ) • q.1.1.1), ρ_w • q.1.2.1)))) := rfl
    rw [hSu_def, S_u.toEquiv.symm_apply_apply, hRefl_eq]
  · intro z hz
    have hmemU := hLin_sub ⟨z, hz, rfl⟩
    have hmemK := hUci_sub hmemU
    obtain ⟨h1, _, _, _⟩ := hLin_range z hz
    have hsep := hΘ_sep (A_lin.F z) hmemK (by linarith)
    obtain ⟨hbd1, hbd2⟩ := hΘ_bd (A_lin.F z) hmemK
    have hSndEq : (euc4ToEuc2Prod (A_col.F z)).2 = (euc4ToEuc2Prod (Θ (A_lin.F z))).1 := by
      have h1' : euc4SndCLM (S_u.toEquiv (A_col.F z)) = euc4SndCLM (A_col.F z) := hSu_snd (A_col.F z)
      rw [hAF, S_u.toEquiv.apply_symm_apply, tgSwap4D_snd] at h1'
      exact h1'.symm
    have hFstEq : (euc4ToEuc2Prod (S_u.toEquiv (A_col.F z))).1 = (euc4ToEuc2Prod (Θ (A_lin.F z))).2 := by
      rw [hAF, S_u.toEquiv.apply_symm_apply]
      exact tgSwap4D_fst (Θ (A_lin.F z))
    rw [hSndEq, hFstEq]
    exact ⟨by linarith, hbd1, hbd2⟩

end TransversePoleCollar

#print axioms sub24Prot_04B0_normal_scale_annulus_euc
#print axioms sub24Prot_04B0_donor_collar_expand
#print axioms sub24Prot_04B0_transverse_pole_collar_euc

end Poincare4DModern.Core
