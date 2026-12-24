/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Positive-Genus Link B Engine (`SwPosGenus_04A1`): Pure-Shear Pole Bridge, Identity-`A` Radial Collar & `GL₂` Un-Ellipsing
(`BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_04A1_PureShearAndIdCollar4D`)

Compact (`<20 KB`) Euclidean 4D building blocks for the transverse pole-to-donor framed splice
(`Sub24Prot_04D` `s = 3/2` pole rim → `SwRSplice_01B/01` unreflected donor chord rim):

1. **`swPosGenus04A1_pureShear_bridge_euc`**:
   Explicit block-triangular `Cdx25B2RegularAnnulus Euc4` with `SO(2)` `tgReflY2D`↔`tgReflX2D`
   rotation bridging the unsheared pole rim `(ρ_pole • tgReflY2D b_w ξ, R_lo • θ)` (`s = 1`)
   directly onto the `θ`-dependent sheared rim `(φ_ext (R_col • θ) + ρ_w • tgReflX2D b_w ξ, R_col • θ)`
   (`s = 3/2`) inside `{R_lo ≤ ‖w‖ ≤ R_col}` (strictly `< R_col` on `cdx25B_openAnnulus`).
2. **`swPosGenus04A1_idA_radial_collar_euc`**:
   Identity-`A` (`∂H₁/∂u(0) = Id₂`) specialization of `exists_radial_collar_match_4d` with
   **zero `exp(-M)` radial shrinkage**: bridges `((59/64) * r • θ, ρ • ξ)` (`s = 1`) directly
   onto `H (r • θ, ρ • ξ)` (`s = 3/2`), satisfying `(59/64) * r ≤ ‖(A_col.F z).1‖` everywhere,
   splitting `cdx25B_openAnnulus` into `‖(A_col.F z).1‖ < (63.25/64) * r` or `H(y, ρ ξ)` with
   `‖y‖ < r`, AND certifying `(63.5/64) * r < ‖(H (r • y, ρ • w)).1‖` on `1 ≤ ‖y‖ ≤ R_tail`!
3. **`swPosGenus04A1_gl2_unellipse_annulus_euc`**:
   12-line `GL₂` un-ellipsing annulus built directly from compiled `exists_gl2PosRadial_embed`,
   bridging `(A⁻¹ θ, ξ)` (`s = 1`) onto `(R_round • tgReflX2D b_q θ, ξ)` (`s = 3/2`) with
   `1 ≤ ‖A (fst (A_unell z))‖` (strict on `1 < ‖u‖`) and `‖fst (A_unell z)‖ ≤ R_round` (strict
   on `cdx25B_openAnnulus`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2400000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Pure-Shear Bridge with `tgReflY2D`↔`tgReflX2D` `SO(2)` Rotation -/

section PureShearBridge

private def sw04A1Rot2D (θ : ℝ) (v : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]

private lemma sw04A1Rot2D_zero (v : Euc 2) : sw04A1Rot2D 0 v = v := by
  ext i; fin_cases i <;> simp [sw04A1Rot2D]

private lemma sw04A1Rot2D_pi_reflY (v : Euc 2) :
    sw04A1Rot2D Real.pi (tgReflY2D false v) = tgReflX2D false v := by
  ext i; fin_cases i <;> simp [sw04A1Rot2D, tgReflY2D, tgReflX2D]

private lemma sw04A1Rot2D_norm (θ : ℝ) (v : Euc 2) : ‖sw04A1Rot2D θ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [sw04A1Rot2D, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma sw04A1Rot2D_leftInv (θ : ℝ) (v : Euc 2) :
    sw04A1Rot2D (-θ) (sw04A1Rot2D θ v) = v := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i; fin_cases i
  · simp [sw04A1Rot2D, Real.cos_neg, Real.sin_neg]
    linear_combination (v 0) * hcs
  · simp [sw04A1Rot2D, Real.cos_neg, Real.sin_neg]
    linear_combination (v 1) * hcs

private lemma sw04A1Rot2D_injective (θ : ℝ) : Function.Injective (sw04A1Rot2D θ) :=
  Function.LeftInverse.injective (sw04A1Rot2D_leftInv θ)

private def sw04A1RotCLM (θ : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := sw04A1Rot2D θ
      map_add' := fun x y => by ext i; fin_cases i <;> simp [sw04A1Rot2D] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [sw04A1Rot2D] <;> ring }

private lemma sw04A1_euc4Fst_eq (x : Euc4) : euc4FstCLM x = (euc4ToEuc2Prod x).1 := rfl
private lemma sw04A1_euc4Snd_eq (x : Euc4) : euc4SndCLM x = (euc4ToEuc2Prod x).2 := rfl

private lemma sw04A1_euc4ToEuc2Prod_zero : euc4ToEuc2Prod 0 = (0, 0) :=
  Prod.ext (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
    (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])

private lemma sw04A1RotCLM_apply (θ : ℝ) (v : Euc 2) :
    sw04A1RotCLM θ v = sw04A1Rot2D θ v := rfl

private lemma sw04A1Rot2D_contDiff : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => sw04A1Rot2D p.1 p.2) := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
  have hv0 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hv1 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (hc.mul hv0).sub (hs.mul hv1)
  · exact (hs.mul hv0).add (hc.mul hv1)

private lemma sw04A1_radMap_deriv_bij {R_1 R_2 : ℝ} (hR12 : R_1 < R_2) :
    let rFn : ℝ → ℝ := fun s => R_1 + (R_2 - R_1) * (2 * (s - 1))
    ∀ x : Euc 2, x ≠ 0 → 0 < rFn ‖x‖ →
      Function.Bijective (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) x) := by
  intro rFn x hxne hr0
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  have hd_r : HasDerivAt rFn (2 * (R_2 - R_1)) ‖x‖ :=
    ((((hasDerivAt_id ‖x‖).sub_const 1).const_mul 2).const_mul (R_2 - R_1) |>.const_add R_1).congr_deriv (by ring)
  have hd_h : HasDerivAt (fun s : ℝ => rFn s * s⁻¹)
      ((2 * (R_2 - R_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2) ‖x‖ := by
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
        (((2 * (R_2 - R_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2) * (‖x‖⁻¹ * ⟪x, w⟫)) • x)⟫ = 0 := by
      rw [hw, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hsimp : rFn ‖x‖ * ‖x‖⁻¹ * ⟪x, w⟫ +
        (2 * (R_2 - R_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2 * (‖x‖⁻¹ * ⟪x, w⟫) * ‖x‖ ^ 2 =
        2 * (R_2 - R_1) * ⟪x, w⟫ := by field_simp [hx0.ne']; ring
    rw [hsimp] at hinn
    have hxw : ⟪x, w⟫ = 0 := (mul_eq_zero.mp hinn).resolve_left (by linarith)
    rw [hxw, mul_zero, mul_zero, zero_smul, add_zero] at hw
    exact (smul_eq_zero.mp hw).resolve_left (mul_pos hr0 (inv_pos.mpr hx0)).ne'
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private def sw04A1PureShearMap (φ_ext : Euc 2 → Euc 2) (R_lo R_col ρ_pole ρ_w : ℝ) (b_w : Bool)
    (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let ξ := (euc4ToEuc2Prod z).2
  let t := 2 * (‖u‖ - 1)
  let τ := Real.smoothTransition t
  let r := R_lo + (R_col - R_lo) * t
  let w := (r * ‖u‖⁻¹) • u
  let ρ := ρ_pole + (ρ_w - ρ_pole) * τ
  let θ := if b_w then 0 else Real.pi * τ
  euc2ProdToEuc4 (τ • φ_ext w + ρ • sw04A1Rot2D θ (tgReflY2D b_w ξ), w)

private lemma sw04A1PureShearMap_contDiffOn
    (φ_ext : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ_ext)
    {R_lo R_col ρ_pole ρ_w : ℝ} (b_w : Bool) :
    ContDiffOn ℝ ∞ (sw04A1PureShearMap φ_ext R_lo R_col ρ_pole ρ_w b_w)
      {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧
        0 < R_lo + (R_col - R_lo) * (2 * (‖(euc4ToEuc2Prod z).1‖ - 1))} := by
  let rFn : ℝ → ℝ := fun s => R_lo + (R_col - R_lo) * (2 * (s - 1))
  let τFn : ℝ → ℝ := fun s => Real.smoothTransition (2 * (s - 1))
  let ρFn : ℝ → ℝ := fun s => ρ_pole + (ρ_w - ρ_pole) * τFn s
  let θFn : ℝ → ℝ := fun s => if b_w then 0 else Real.pi * τFn s
  let wFn : Euc 2 → Euc 2 := fun u => (rFn ‖u‖ * ‖u‖⁻¹) • u
  have hrFn_cd : ContDiff ℝ ∞ rFn :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hτFn_cd : ContDiff ℝ ∞ τFn :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hρFn_cd : ContDiff ℝ ∞ ρFn := contDiff_const.add (contDiff_const.mul hτFn_cd)
  have hθFn_cd : ContDiff ℝ ∞ θFn := by
    cases b_w
    · exact contDiff_const.mul hτFn_cd
    · exact contDiff_const
  intro z hz
  have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp hz.1.ne'
  have hfst_at : ContDiffAt ℝ ∞ euc4FstCLM z := euc4FstCLM.contDiff.contDiffAt
  have hsnd_at : ContDiffAt ℝ ∞ euc4SndCLM z := euc4SndCLM.contDiff.contDiffAt
  have hnorm := hfst_at.norm ℝ hne
  have hw_at := ((hrFn_cd.contDiffAt.comp z hnorm).mul (hnorm.inv (norm_ne_zero_iff.mpr hne))).smul hfst_at
  have hτ_at := hτFn_cd.contDiffAt.comp z hnorm
  have hρ_at := hρFn_cd.contDiffAt.comp z hnorm
  have hθ_at := hθFn_cd.contDiffAt.comp z hnorm
  have hrot_at := sw04A1Rot2D_contDiff.contDiffAt.comp z
    (hθ_at.prodMk (((tgReflY2D b_w).contDiff (n := ∞)).contDiffAt.comp z hsnd_at))
  have h1 := (hτ_at.smul (hφ_cd.contDiffAt.comp z hw_at)).add (hρ_at.smul hrot_at)
  have hfull := contDiff_euc2ProdToEuc4.contDiffAt.comp z (h1.prodMk hw_at)
  refine hfull.contDiffWithinAt.congr (fun x _ => ?_) ?_
  · simp [sw04A1PureShearMap, rFn, τFn, ρFn, θFn, sw04A1_euc4Fst_eq, sw04A1_euc4Snd_eq]
  · simp [sw04A1PureShearMap, rFn, τFn, ρFn, θFn, sw04A1_euc4Fst_eq, sw04A1_euc4Snd_eq]

private lemma sw04A1PureShearMap_fderiv_bij
    (φ_ext : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ_ext)
    {R_lo R_col ρ_pole ρ_w : ℝ} (hRlt : R_lo < R_col)
    (hρp : 0 < ρ_pole) (hρw : 0 < ρ_w) (b_w : Bool)
    {z : Euc4} (hz : 0 < ‖(euc4ToEuc2Prod z).1‖ ∧
      0 < R_lo + (R_col - R_lo) * (2 * (‖(euc4ToEuc2Prod z).1‖ - 1))) :
    Function.Bijective (fderiv ℝ (sw04A1PureShearMap φ_ext R_lo R_col ρ_pole ρ_w b_w) z) := by
  let rFn : ℝ → ℝ := fun s => R_lo + (R_col - R_lo) * (2 * (s - 1))
  let τFn : ℝ → ℝ := fun s => Real.smoothTransition (2 * (s - 1))
  let ρFn : ℝ → ℝ := fun s => ρ_pole + (ρ_w - ρ_pole) * τFn s
  let θFn : ℝ → ℝ := fun s => if b_w then 0 else Real.pi * τFn s
  let wFn : Euc 2 → Euc 2 := fun u => (rFn ‖u‖ * ‖u‖⁻¹) • u
  let f : Euc4 → Euc4 := sw04A1PureShearMap φ_ext R_lo R_col ρ_pole ρ_w b_w
  let U : Set Euc4 := {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖ ∧ 0 < rFn ‖(euc4ToEuc2Prod x).1‖}
  have hrFn_cd : ContDiff ℝ ∞ rFn :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt continuous_const (hrFn_cd.continuous.comp euc4FstCLM.continuous.norm))
  have hρFn_pos : ∀ s : ℝ, 0 < ρFn s := fun s => by
    have h0 := Real.smoothTransition.nonneg (2 * (s - 1))
    have h1 := Real.smoothTransition.le_one (2 * (s - 1))
    dsimp only [ρFn, τFn]; rcases le_total ρ_pole ρ_w with h | h <;> nlinarith
  have hf_cd : ContDiffOn ℝ ∞ f U := sw04A1PureShearMap_contDiffOn φ_ext hφ_cd b_w
  set u0 := euc4FstCLM z; set ξ0 := euc4SndCLM z
  have hu0 : 0 < ‖u0‖ := hz.1
  have hune : u0 ≠ 0 := norm_ne_zero_iff.mp hu0.ne'
  have hrad := sw04A1_radMap_deriv_bij hRlt u0 hune hz.2
  have hinj : Function.Injective (fderiv ℝ f z) := by
    rw [injective_iff_map_eq_zero]; intro dw hdw
    have hfd := ((hf_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => z + s • dw) dw (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add z).congr_deriv (one_smul _ _)
    have hfd0 : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • dw) := by
      simpa only [zero_smul, add_zero] using hfd
    have hγ : HasDerivAt (fun s : ℝ => f (z + s • dw)) 0 (0 : ℝ) := by
      have h1 := hfd0.comp_hasDerivAt (0 : ℝ) hline
      rwa [show (fderiv ℝ f z) dw = 0 from hdw] at h1
    have hdu : euc4FstCLM dw = 0 := by
      have hw_d : DifferentiableAt ℝ wFn u0 := by
        have hn : ContDiffAt ℝ ∞ (fun y : Euc 2 => ‖y‖) u0 := contDiffAt_id.norm ℝ hune
        exact (((hrFn_cd.contDiffAt.comp u0 hn).mul (hn.inv hu0.ne')).smul
          contDiffAt_id).differentiableAt (by simp)
      have hw_d0 : HasFDerivAt wFn (fderiv ℝ wFn u0) (u0 + (0 : ℝ) • euc4FstCLM dw) := by
        simpa only [zero_smul, add_zero] using hw_d.hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ => u0 + s • euc4FstCLM dw) (euc4FstCLM dw) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (euc4FstCLM dw)).const_add u0).congr_deriv (one_smul _ _)
      have h1 := hw_d0.comp_hasDerivAt (0 : ℝ) hl
      have h2 : HasDerivAt (fun s : ℝ => wFn (u0 + s • euc4FstCLM dw)) 0 (0 : ℝ) := by
        have h2' := (euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (map_zero euc4SndCLM)
        refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        have huadd : (euc4ToEuc2Prod (z + s • dw)).1 = u0 + s • euc4FstCLM dw := by
          change euc4FstCLM (z + s • dw) = _; rw [map_add, map_smul]
        change wFn (u0 + s • euc4FstCLM dw) = (euc4ToEuc2Prod (f (z + s • dw))).2
        simp only [f, sw04A1PureShearMap, euc4ToEuc2Prod_euc2ProdToEuc4, huadd, wFn, rFn]
      exact hrad.1 ((h1.unique h2).trans (map_zero _).symm)
    have hdξ : euc4SndCLM dw = 0 := by
      let Llin : Euc 2 →L[ℝ] Euc 2 :=
        ρFn ‖u0‖ • ((sw04A1RotCLM (θFn ‖u0‖)).comp (tgReflY2D b_w))
      have hLlin_eq : ∀ v : Euc 2, Llin v = ρFn ‖u0‖ • sw04A1Rot2D (θFn ‖u0‖) (tgReflY2D b_w v) :=
        fun v => by
          change ρFn ‖u0‖ • sw04A1RotCLM (θFn ‖u0‖) (tgReflY2D b_w v) = _
          rw [sw04A1RotCLM_apply]
      have hl : HasDerivAt (fun s : ℝ => ξ0 + s • euc4SndCLM dw) (euc4SndCLM dw) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (euc4SndCLM dw)).const_add ξ0).congr_deriv (one_smul _ _)
      have h1 : HasDerivAt (fun s : ℝ => τFn ‖u0‖ • φ_ext (wFn u0) + Llin (ξ0 + s • euc4SndCLM dw))
          (Llin (euc4SndCLM dw)) (0 : ℝ) :=
        (Llin.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).const_add _
      have h2 : HasDerivAt (fun s : ℝ => τFn ‖u0‖ • φ_ext (wFn u0) + Llin (ξ0 + s • euc4SndCLM dw)) 0 (0 : ℝ) := by
        have h2' := (euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (map_zero euc4FstCLM)
        refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        have hus : (euc4ToEuc2Prod (z + s • dw)).1 = u0 := by
          change euc4FstCLM (z + s • dw) = u0; rw [map_add, map_smul, hdu, smul_zero, add_zero]
        have hξs : (euc4ToEuc2Prod (z + s • dw)).2 = ξ0 + s • euc4SndCLM dw := by
          change euc4SndCLM (z + s • dw) = _; rw [map_add, map_smul]
        change _ = (euc4ToEuc2Prod (f (z + s • dw))).1
        dsimp only
        rw [hLlin_eq]
        simp only [f, sw04A1PureShearMap, euc4ToEuc2Prod_euc2ProdToEuc4, hus, hξs, wFn, rFn, τFn, ρFn, θFn]
      have h0 := h1.unique h2
      rw [hLlin_eq] at h0
      have h0' := (smul_eq_zero.mp h0).resolve_left (hρFn_pos ‖u0‖).ne'
      have h0'' : tgReflY2D b_w (euc4SndCLM dw) = 0 :=
        sw04A1Rot2D_injective (θFn ‖u0‖) (h0'.trans (by ext i; fin_cases i <;> simp [sw04A1Rot2D]))
      have := congrArg (tgReflY2D b_w) h0''; rwa [tgReflY2D_invol, map_zero] at this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw]
    have h0 : euc4ToEuc2Prod dw = (0, 0) := Prod.ext hdu hdξ
    rw [h0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Pure-Shear Pole Bridge (`swPosGenus04A1_pureShear_bridge_euc`)**:
Connects the unsheared vertical meridian cylinder `(ρ_pole • tgReflY2D b_w ξ, R_lo • θ)` (`s = 1`)
smoothly to the `θ`-dependent sheared rim `(φ_ext (R_col • θ) + ρ_w • tgReflX2D b_w ξ, R_col • θ)`
(`s = 3/2`) inside `{R_lo ≤ ‖w‖ ≤ R_col}` (strictly `< R_col` on `cdx25B_openAnnulus`). -/
theorem swPosGenus04A1_pureShear_bridge_euc
    (φ_ext : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ_ext)
    {R_lo R_col ρ_pole ρ_w : ℝ} (hRlo : 0 < R_lo) (hRlt : R_lo < R_col)
    (hρp : 0 < ρ_pole) (hρw : 0 < ρ_w) (b_w : Bool) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          euc2ProdToEuc4 (ρ_pole • tgReflY2D b_w q.1.2.1, R_lo • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (φ_ext (R_col • q.1.1.1) + ρ_w • tgReflX2D b_w q.1.2.1,
            R_col • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        R_lo ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
        ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R_col ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R_col) ∧
        ‖(euc4ToEuc2Prod (A.F z)).1‖ ≤ ‖φ_ext (euc4SndCLM (A.F z))‖ + max ρ_pole ρ_w) := by
  let rFn : ℝ → ℝ := fun s => R_lo + (R_col - R_lo) * (2 * (s - 1))
  let τFn : ℝ → ℝ := fun s => Real.smoothTransition (2 * (s - 1))
  let ρFn : ℝ → ℝ := fun s => ρ_pole + (ρ_w - ρ_pole) * τFn s
  let θFn : ℝ → ℝ := fun s => if b_w then 0 else Real.pi * τFn s
  let wFn : Euc 2 → Euc 2 := fun u => (rFn ‖u‖ * ‖u‖⁻¹) • u
  let f : Euc4 → Euc4 := sw04A1PureShearMap φ_ext R_lo R_col ρ_pole ρ_w b_w
  have hf_eq : ∀ z : Euc4, f z =
      euc2ProdToEuc4 (τFn ‖(euc4ToEuc2Prod z).1‖ • φ_ext (wFn (euc4ToEuc2Prod z).1) +
        ρFn ‖(euc4ToEuc2Prod z).1‖ • sw04A1Rot2D (θFn ‖(euc4ToEuc2Prod z).1‖)
          (tgReflY2D b_w (euc4ToEuc2Prod z).2), wFn (euc4ToEuc2Prod z).1) := fun _ => rfl
  let U : Set Euc4 := {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ 0 < rFn ‖(euc4ToEuc2Prod z).1‖}
  have hrFn_cd : ContDiff ℝ ∞ rFn :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hρFn_pos : ∀ s : ℝ, 0 < ρFn s := fun s => by
    have h0 := Real.smoothTransition.nonneg (2 * (s - 1))
    have h1 := Real.smoothTransition.le_one (2 * (s - 1))
    dsimp only [ρFn, τFn]; rcases le_total ρ_pole ρ_w with h | h <;> nlinarith
  have hρFn_le : ∀ s : ℝ, ρFn s ≤ max ρ_pole ρ_w := fun s => by
    have h0 := Real.smoothTransition.nonneg (2 * (s - 1))
    have h1 := Real.smoothTransition.le_one (2 * (s - 1))
    dsimp only [ρFn, τFn]
    rcases le_total ρ_pole ρ_w with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt continuous_const (hrFn_cd.continuous.comp euc4FstCLM.continuous.norm))
  have hU_sub : cdx25B_annulus ⊆ U := fun z hz =>
    ⟨by linarith [hz.1], by dsimp only [rFn]; nlinarith [hz.1]⟩
  have hf_cd : ContDiffOn ℝ ∞ f U := sw04A1PureShearMap_contDiffOn φ_ext hφ_cd b_w
  have hf_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ f z) := fun z hz =>
    sw04A1PureShearMap_fderiv_bij φ_ext hφ_cd hRlt hρp hρw b_w hz
  have hf_snd_norm : ∀ z ∈ cdx25B_annulus,
      ‖(euc4ToEuc2Prod (f z)).2‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hr0 : 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := by dsimp only [rFn]; nlinarith [hz.1]
    rw [hf_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only [wFn]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr0.le (inv_nonneg.mpr hu0.le)),
      mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
  have hf_inj : Set.InjOn f cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hn1 := hf_snd_norm z₁ hz₁; have hn2 := hf_snd_norm z₂ hz₂
    have hrEq : rFn ‖(euc4ToEuc2Prod z₁).1‖ = rFn ‖(euc4ToEuc2Prod z₂).1‖ := by rw [← hn1, ← hn2, hEq]
    have hnu : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by dsimp only [rFn] at hrEq; nlinarith
    have hsnd := congrArg (fun x => (euc4ToEuc2Prod x).2) hEq
    have hfst := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
    rw [hf_eq, hf_eq, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hsnd hfst
    dsimp only [wFn] at hsnd hfst
    rw [← hnu] at hsnd hfst
    have hsc0 : 0 < rFn ‖(euc4ToEuc2Prod z₁).1‖ * ‖(euc4ToEuc2Prod z₁).1‖⁻¹ :=
      mul_pos (by dsimp only [rFn]; nlinarith [hz₁.1]) (inv_pos.mpr (by linarith [hz₁.1]))
    have huEq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
      smul_right_injective (Euc 2) hsc0.ne' hsnd
    rw [← huEq] at hfst
    have hfst' := add_left_cancel hfst
    have hrotEq := smul_right_injective (Euc 2) (hρFn_pos ‖(euc4ToEuc2Prod z₁).1‖).ne' hfst'
    have hreflEq := sw04A1Rot2D_injective _ hrotEq
    have hξEq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      have := congrArg (tgReflY2D b_w) hreflEq; rwa [tgReflY2D_invol, tgReflY2D_invol] at this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext huEq hξEq)
  refine ⟨{
    U := U, F := f, hU := hU_open, hSub := hU_sub,
    hcd := contMDiffOn_iff_contDiffOn.mpr hf_cd,
    hbij := fun z hz => by rw [chartAt_self_eq]; exact hf_bij z hz,
    hinj := hf_inj }, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change f (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = _
    rw [hf_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [wFn, rFn, ρFn, θFn, τFn]
    rw [hu1]
    have hτ0 : Real.smoothTransition (2 * ((1 : ℝ) - 1)) = 0 := by
      rw [sub_self, mul_zero]; exact Real.smoothTransition.zero_of_nonpos le_rfl
    rw [hτ0]; cases b_w <;> simp [sw04A1Rot2D_zero]
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    change f (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = _
    rw [hf_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [wFn, rFn, ρFn, θFn, τFn]
    rw [h32]
    have hτ1 : Real.smoothTransition (2 * ((3 / 2 : ℝ) - 1)) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have hw32 : ((R_lo + (R_col - R_lo) * (2 * ((3 / 2 : ℝ) - 1))) * (3 / 2 : ℝ)⁻¹) • ((3 / 2 : ℝ) • q.1.1.1) =
        R_col • q.1.1.1 := by
      rw [smul_smul]; congr 1; ring
    rw [hτ1, hw32, one_smul, mul_one, add_sub_cancel]
    cases b_w
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, sw04A1Rot2D_pi_reflY]
    · simp only [↓reduceIte, sw04A1Rot2D_zero]
      have htr : tgReflY2D true q.1.2.1 = tgReflX2D true q.1.2.1 := by
        ext i; fin_cases i <;> simp [tgReflY2D, tgReflX2D]
      rw [htr]
  · intro z hz
    have hn := hf_snd_norm z hz
    refine ⟨by rw [hn]; dsimp only [rFn]; nlinarith [hz.1],
      by rw [hn]; dsimp only [rFn]; nlinarith [hz.2.1],
      fun ho => by rw [hn]; dsimp only [rFn]; nlinarith [ho.2.1], ?_⟩
    have hf1 : (euc4ToEuc2Prod (f z)).1 =
        τFn ‖(euc4ToEuc2Prod z).1‖ • φ_ext (wFn (euc4ToEuc2Prod z).1) +
        ρFn ‖(euc4ToEuc2Prod z).1‖ • sw04A1Rot2D (θFn ‖(euc4ToEuc2Prod z).1‖)
          (tgReflY2D b_w (euc4ToEuc2Prod z).2) := by
      rw [hf_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hf2 : euc4SndCLM (f z) = wFn (euc4ToEuc2Prod z).1 := by
      change (euc4ToEuc2Prod (f z)).2 = _; rw [hf_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    change ‖(euc4ToEuc2Prod (f z)).1‖ ≤ ‖φ_ext (euc4SndCLM (f z))‖ + max ρ_pole ρ_w
    rw [hf1, hf2]
    have hτ_nn : 0 ≤ τFn ‖(euc4ToEuc2Prod z).1‖ := Real.smoothTransition.nonneg _
    have hτ_le1 : τFn ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := Real.smoothTransition.le_one _
    calc ‖τFn ‖(euc4ToEuc2Prod z).1‖ • φ_ext (wFn (euc4ToEuc2Prod z).1) +
            ρFn ‖(euc4ToEuc2Prod z).1‖ • sw04A1Rot2D (θFn ‖(euc4ToEuc2Prod z).1‖)
              (tgReflY2D b_w (euc4ToEuc2Prod z).2)‖
        ≤ ‖τFn ‖(euc4ToEuc2Prod z).1‖ • φ_ext (wFn (euc4ToEuc2Prod z).1)‖ +
          ‖ρFn ‖(euc4ToEuc2Prod z).1‖ • sw04A1Rot2D (θFn ‖(euc4ToEuc2Prod z).1‖)
              (tgReflY2D b_w (euc4ToEuc2Prod z).2)‖ := norm_add_le _ _
      _ = τFn ‖(euc4ToEuc2Prod z).1‖ * ‖φ_ext (wFn (euc4ToEuc2Prod z).1)‖ +
          ρFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ_nn,
            Real.norm_of_nonneg (hρFn_pos _).le, sw04A1Rot2D_norm, tgReflY2D_norm]
      _ ≤ 1 * ‖φ_ext (wFn (euc4ToEuc2Prod z).1)‖ + max ρ_pole ρ_w * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hτ_le1 (norm_nonneg _))
            (mul_le_mul (hρFn_le _) hz.2.2 (norm_nonneg _) (le_max_of_le_left hρp.le))
      _ = ‖φ_ext (wFn (euc4ToEuc2Prod z).1)‖ + max ρ_pole ρ_w := by ring

/-- Explicit radial reparametrization annulus `s ∈ [1, 3/2] ↦ r ∈ [r_1, r_2]` preserving the second
`Euc 2` coordinate identically (`snd = id`). -/
private def sw04A1RadAnn (r_1 r_2 : ℝ) (hr1 : 0 < r_1) (hr12 : r_1 < r_2) :
    Cdx25B2RegularAnnulus Euc4 :=
  let rFn : ℝ → ℝ := fun s => r_1 + (r_2 - r_1) * (2 * (s - 1))
  let f : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1,
      (euc4ToEuc2Prod z).2)
  let U : Set Euc4 := {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ 0 < rFn ‖(euc4ToEuc2Prod z).1‖}
  have hrFn_cd : ContDiff ℝ ∞ rFn :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt continuous_const (hrFn_cd.continuous.comp euc4FstCLM.continuous.norm))
  have hf_cd : ContDiffOn ℝ ∞ f U := fun z hz => by
    have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp hz.1.ne'
    have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
      euc4FstCLM.contDiff.contDiffAt.norm ℝ hne
    have h1 : ContDiffAt ℝ ∞ (fun x : Euc4 => (rFn ‖euc4FstCLM x‖ * ‖euc4FstCLM x‖⁻¹) • euc4FstCLM x) z :=
      ((hrFn_cd.contDiffAt.comp z hnorm).mul (hnorm.inv (norm_ne_zero_iff.mpr hne))).smul
        euc4FstCLM.contDiff.contDiffAt
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (h1.prodMk euc4SndCLM.contDiff.contDiffAt)).contDiffWithinAt
  have hf_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ f z) := fun z hz => by
    set u0 := euc4FstCLM z
    have hune : u0 ≠ 0 := norm_ne_zero_iff.mp hz.1.ne'
    have hrad := sw04A1_radMap_deriv_bij hr12 u0 hune hz.2
    have hrad_d : DifferentiableAt ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u0 := by
      have hn : ContDiffAt ℝ ∞ (fun y : Euc 2 => ‖y‖) u0 := contDiffAt_id.norm ℝ hune
      exact (((hrFn_cd.contDiffAt.comp u0 hn).mul (hn.inv hz.1.ne')).smul contDiffAt_id).differentiableAt (by simp)
    have hrad_comp : HasFDerivAt
        (fun x : Euc4 => (rFn ‖(euc4ToEuc2Prod x).1‖ * ‖(euc4ToEuc2Prod x).1‖⁻¹) • (euc4ToEuc2Prod x).1)
        ((fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u0).comp euc4FstCLM) z := by
      simpa only [Function.comp_def, sw04A1_euc4Fst_eq] using
        hrad_d.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
    have hfd : HasFDerivAt f
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u0).comp
          euc4FstCLM).prod euc4SndCLM)) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (hrad_comp.prodMk euc4SndCLM.hasFDerivAt)
    have hinj : Function.Injective (fderiv ℝ f z) := by
      rw [hfd.fderiv, injective_iff_map_eq_zero]; intro dw hdw
      have h1 : fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u0 (euc4FstCLM dw) = 0 := by
        have := congrArg (fun x => (euc4ToEuc2Prod x).1) hdw
        simpa [euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4, sw04A1_euc4ToEuc2Prod_zero] using this
      have h2 : euc4SndCLM dw = 0 := by
        have := congrArg (fun x => (euc4ToEuc2Prod x).2) hdw
        simpa [euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4, sw04A1_euc4ToEuc2Prod_zero] using this
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw]
      have h0 : euc4ToEuc2Prod dw = (0, 0) := Prod.ext (hrad.1 (h1.trans (map_zero _).symm)) h2
      rw [h0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hf_norm : ∀ z ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod (f z)).1‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hr0 : 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := by dsimp only [rFn]; nlinarith [hz.1]
    dsimp only [f]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hr0.le (inv_nonneg.mpr hu0.le)),
      mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
  { U := U, F := f, hU := hU_open,
    hSub := fun z hz => ⟨by linarith [hz.1], by dsimp only [rFn]; nlinarith [hz.1]⟩,
    hcd := contMDiffOn_iff_contDiffOn.mpr hf_cd,
    hbij := fun z hz => by rw [chartAt_self_eq]; exact hf_bij z hz,
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => by
      have hrEq : rFn ‖(euc4ToEuc2Prod z₁).1‖ = rFn ‖(euc4ToEuc2Prod z₂).1‖ := by
        rw [← hf_norm z₁ hz₁, ← hf_norm z₂ hz₂, hEq]
      have hnu : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by dsimp only [rFn] at hrEq; nlinarith
      have h1 := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
      have h2 := congrArg (fun x => (euc4ToEuc2Prod x).2) hEq
      dsimp only [f] at h1 h2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
      rw [← hnu] at h1
      have hsc0 : 0 < rFn ‖(euc4ToEuc2Prod z₁).1‖ * ‖(euc4ToEuc2Prod z₁).1‖⁻¹ :=
        mul_pos (by dsimp only [rFn]; nlinarith [hz₁.1]) (inv_pos.mpr (by linarith [hz₁.1]))
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext (smul_right_injective (Euc 2) hsc0.ne' h1) h2) }

private lemma sw04A1RadAnn_in {r_1 r_2 : ℝ} (hr1 : 0 < r_1) (hr12 : r_1 < r_2) (q : attachingRegion) :
    (sw04A1RadAnn r_1 r_2 hr1 hr12).F (handleToEuc4 q.1) = euc2ProdToEuc4 (r_1 • q.1.1.1, q.1.2.1) := by
  have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  change euc2ProdToEuc4 _ = _; rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
  congr 1; apply Prod.ext
  · dsimp only; congr 1; norm_num
  · rfl

private lemma sw04A1RadAnn_out {r_1 r_2 : ℝ} (hr1 : 0 < r_1) (hr12 : r_1 < r_2) (q : attachingRegion) :
    (sw04A1RadAnn r_1 r_2 hr1 hr12).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      euc2ProdToEuc4 (r_2 • q.1.1.1, q.1.2.1) := by
  have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), mem_sphere_zero_iff_norm.mp q.2, mul_one]
  change euc2ProdToEuc4 _ = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h32, smul_smul]
  congr 1; apply Prod.ext
  · dsimp only; congr 1; norm_num; ring
  · rfl

private lemma sw04A1RadAnn_snd {r_1 r_2 : ℝ} (hr1 : 0 < r_1) (hr12 : r_1 < r_2) (z : Euc4) :
    (euc4ToEuc2Prod ((sw04A1RadAnn r_1 r_2 hr1 hr12).F z)).2 = (euc4ToEuc2Prod z).2 := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma sw04A1RadAnn_fst_norm {r_1 r_2 : ℝ} (hr1 : 0 < r_1) (hr12 : r_1 < r_2)
    {z : Euc4} (hz : z ∈ cdx25B_annulus) :
    ‖(euc4ToEuc2Prod ((sw04A1RadAnn r_1 r_2 hr1 hr12).F z)).1‖ =
      r_1 + (r_2 - r_1) * (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) := by
  have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hr0 : 0 < r_1 + (r_2 - r_1) * (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) := by nlinarith [hz.1]
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hr0.le (inv_nonneg.mpr hu0.le)),
    mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]

end PureShearBridge

/-! ## Section 2: Identity-`A` Radial Collar Match (`swPosGenus04A1_idA_radial_collar_euc`) -/

section IdARadialCollar

private lemma sw04A1_euc4_norm_sq (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring

/-- **Identity-`A` Radial Collar Match (`swPosGenus04A1_idA_radial_collar_euc`)**:
Specialization of `exists_radial_collar_match_4d` when `∂H₁/∂u (0) = Id₂` (`det2D C > 0`).
Has **zero `exp(-M)` shrinkage**, connects `((59/64) * r • θ, ρ • ξ)` (`s = 1`) directly onto
`H (r • θ, ρ • ξ)` (`s = 3/2`) with `(59/64) * r ≤ ‖(A_col.F z).1‖` everywhere, AND certifies
the simultaneous tail lower bound `(63.5/64) * r < ‖(H (r • y, ρ • w)).1‖` on `1 ≤ ‖y‖ ≤ R_tail`! -/
theorem swPosGenus04A1_idA_radial_collar_euc
    {H : Euc4 → Euc4} {r_H : ℝ} (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H)) (hH0 : H 0 = 0)
    (hH2_zero : ∀ u : Euc 2, ‖u‖ < r_H →
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).2 = 0)
    (hA_id : euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))) =
      ContinuousLinearMap.id ℝ (Euc 2))
    (hC_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))))
    {R_tail : ℝ} (hRtail : 2 ≤ R_tail) :
    ∃ (C_bd r_max : ℝ), 0 < C_bd ∧ 0 < r_max ∧
      ∀ r : ℝ, 0 < r → r ≤ r_max →
        ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ r ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_max →
            (∀ y w : Euc 2, 1 ≤ ‖y‖ → ‖y‖ ≤ R_tail → ‖w‖ ≤ 1 →
              euc2ProdToEuc4 (r • y, ρ • w) ∈ Metric.ball (0 : Euc4) r_H ∧
              (63.5 / 64 : ℝ) * r < ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (r • y, ρ • w)))).1‖) ∧
            ∃ A_col : Cdx25B2RegularAnnulus Euc4,
              (∀ q : attachingRegion,
                A_col.F (handleToEuc4 q.1) =
                  euc2ProdToEuc4 (((59 / 64 : ℝ) * r) • q.1.1.1, ρ • q.1.2.1)) ∧
              (∀ q : attachingRegion,
                A_col.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  H (euc2ProdToEuc4 (r • q.1.1.1, ρ • q.1.2.1))) ∧
              (∀ z ∈ cdx25B_annulus,
                (59 / 64 : ℝ) * r ≤ ‖(euc4ToEuc2Prod (A_col.F z)).1‖ ∧
                ‖(euc4ToEuc2Prod (A_col.F z)).1‖ ≤ C_bd * r ∧
                ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ≤ C_bd * ρ ∧
                (z ∈ cdx25B_openAnnulus →
                  ‖(euc4ToEuc2Prod (A_col.F z)).1‖ < (63.25 / 64 : ℝ) * r ∨
                  ∃ y : Euc 2, ‖y‖ < r ∧
                    A_col.F z = H (euc2ProdToEuc4 (y, ρ • (euc4ToEuc2Prod z).2)))) := by
  let A : Euc 2 →L[ℝ] Euc 2 :=
    euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))
  let C : Euc 2 →L[ℝ] Euc 2 :=
    euc4SndCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))
  let L : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((A.comp euc4FstCLM).prod (C.comp euc4SndCLM))
  obtain ⟨γC, hγC_cd, hγC0, hγC1, hγC_bij⟩ := exists_gl2_pos_path_to_id C hC_det
  let Φ : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, γC (radialCollarPsi ‖(euc4ToEuc2Prod z).1‖) (euc4ToEuc2Prod z).2)
  let U_col : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  let K_col : Set Euc4 := {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4}
  have hUcol_open : IsOpen U_col :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hKcol_cpt : IsCompact K_col := by
    have hcl : IsClosed K_col :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := sw04A1_euc4_norm_sq z
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
      hz.2.1, hz.2.2]
  have hKcol_sub : K_col ⊆ U_col := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_col := fun z hz => by
    have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod z).1‖ ≠ 0; linarith [hz.1])
    have hψ : ContDiffAt ℝ ∞ (fun x : Euc4 => radialCollarPsi ‖euc4FstCLM x‖) z :=
      contDiff_radialCollarPsi.contDiffAt.comp _
        ((contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt)
    have hf2 : ContDiffAt ℝ ∞ (fun x : Euc4 => γC (radialCollarPsi ‖euc4FstCLM x‖) (euc4SndCLM x)) z :=
      hγC_cd.contDiffAt.comp z (hψ.prodMk euc4SndCLM.contDiff.contDiffAt)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (euc4FstCLM.contDiff.contDiffAt.prodMk hf2)).contDiffWithinAt
  have hΦ_inj : Set.InjOn Φ K_col := fun z₁ _ z₂ _ hEq => by
    have h1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      simpa [Φ, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
    have h2 : γC (radialCollarPsi ‖(euc4ToEuc2Prod z₁).1‖) (euc4ToEuc2Prod z₁).2 =
        γC (radialCollarPsi ‖(euc4ToEuc2Prod z₂).1‖) (euc4ToEuc2Prod z₂).2 := by
      simpa [Φ, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).2) hEq
    rw [h1] at h2
    have hw := (hγC_bij _ (radialCollarPsi_mem_Icc _)).1 h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext h1 hw)
  have hΦ_bij : ∀ z ∈ K_col, Function.Bijective (fderiv ℝ Φ z) := fun z hz => by
    have hinj : Function.Injective (fderiv ℝ Φ z) := by
      rw [injective_iff_map_eq_zero]; intro dw hdw
      have hfd := (hΦ_cd.contDiffAt (hUcol_open.mem_nhds (hKcol_sub hz))).differentiableAt (by simp) |>.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => z + s • dw) dw (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add z).congr_deriv (one_smul _ _)
      have hfd0 : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • dw) := by
        simpa only [zero_smul, add_zero] using hfd
      have hγl : HasDerivAt (fun s : ℝ => Φ (z + s • dw)) 0 (0 : ℝ) := by
        have h1 := hfd0.comp_hasDerivAt (0 : ℝ) hline
        rwa [show (fderiv ℝ Φ z) dw = 0 from hdw] at h1
      have hdu : euc4FstCLM dw = 0 := by
        have h1 : HasDerivAt (fun s : ℝ => euc4FstCLM z + s • euc4FstCLM dw) (euc4FstCLM dw) (0 : ℝ) :=
          (((hasDerivAt_id (0 : ℝ)).smul_const (euc4FstCLM dw)).const_add _).congr_deriv (one_smul _ _)
        have h2 : HasDerivAt (fun s : ℝ => euc4FstCLM z + s • euc4FstCLM dw) 0 (0 : ℝ) := by
          have h2' := (euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγl).congr_deriv (map_zero euc4FstCLM)
          refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          change euc4FstCLM z + s • euc4FstCLM dw = (euc4ToEuc2Prod (Φ (z + s • dw))).1
          dsimp only [Φ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          change euc4FstCLM z + s • euc4FstCLM dw = euc4FstCLM (z + s • dw)
          rw [map_add, map_smul]
        exact h1.unique h2
      have hdv : euc4SndCLM dw = 0 := by
        let Gc := γC (radialCollarPsi ‖euc4FstCLM z‖)
        have hl : HasDerivAt (fun s : ℝ => euc4SndCLM z + s • euc4SndCLM dw) (euc4SndCLM dw) (0 : ℝ) :=
          (((hasDerivAt_id (0 : ℝ)).smul_const (euc4SndCLM dw)).const_add _).congr_deriv (one_smul _ _)
        have h1 := Gc.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
        have h2 : HasDerivAt (fun s : ℝ => Gc (euc4SndCLM z + s • euc4SndCLM dw)) 0 (0 : ℝ) := by
          have h2' := (euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγl).congr_deriv (map_zero euc4SndCLM)
          refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          have hus : (euc4ToEuc2Prod (z + s • dw)).1 = euc4FstCLM z := by
            change euc4FstCLM (z + s • dw) = _; rw [map_add, map_smul, hdu, smul_zero, add_zero]
          have hvs : (euc4ToEuc2Prod (z + s • dw)).2 = euc4SndCLM z + s • euc4SndCLM dw := by
            change euc4SndCLM (z + s • dw) = _; rw [map_add, map_smul]
          change _ = (euc4ToEuc2Prod (Φ (z + s • dw))).2
          dsimp only [Φ, Gc]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hus, hvs]
        exact (hγC_bij _ (radialCollarPsi_mem_Icc _)).1 ((h1.unique h2).trans (map_zero _).symm)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw]
      have h0 : euc4ToEuc2Prod dw = (0, 0) := Prod.ext hdu hdv
      rw [h0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨ε_stab, δ_nbhd, hε_stab, _, hK1_sub, hstab⟩ :=
    exists_c1_perturbation_injOn_bij hUcol_open hKcol_cpt hKcol_sub hΦ_cd hΦ_bij hΦ_inj
  have hK1_cpt : IsCompact (Metric.cthickening δ_nbhd K_col) := hKcol_cpt.cthickening
  let χ4 : Euc4 → ℝ := fun z => radialCollarChi ‖euc4FstCLM z‖
  have hχ4_cd : ContDiffOn ℝ ∞ χ4 U_col := fun z hz =>
    (contDiff_radialCollarChi.contDiffAt.comp _
      ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod z).1‖ ≠ 0; linarith [hz.1]))).comp
        z euc4FstCLM.contDiff.contDiffAt)).contDiffWithinAt
  obtain ⟨Bχ, hBχ⟩ := hK1_cpt.exists_bound_of_continuousOn
    ((hχ4_cd.continuousOn_fderiv_of_isOpen hUcol_open (by simp)).mono hK1_sub)
  let Mχ : ℝ := max 1 Bχ
  have hMχ : 0 < Mχ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨BΦ, hBΦ⟩ := hKcol_cpt.exists_bound_of_continuousOn (hΦ_cd.continuousOn.mono hKcol_sub)
  let C_bd : ℝ := max 1 BΦ + 1
  have hCbd_pos : 0 < C_bd := by positivity
  let ε_H : ℝ := min (ε_stab / (4 * Mχ)) (1 / 512)
  have hεH_pos : 0 < ε_H := lt_min (by positivity) (by norm_num)
  let R_dom : ℝ := R_tail + 2
  have hUcol_ball : U_col ⊆ Metric.closedBall (0 : Euc4) R_dom := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have hsq := sw04A1_euc4_norm_sq z
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
      hz.2.1, hz.2.2, hRtail]
  obtain ⟨r_max, hrmax_pos, hhad⟩ :=
    exists_hadamard_rescaled_c1_close hrH hH_cd hH0 hH2_zero (R_dom := R_dom) (by linarith) hεH_pos
  refine ⟨C_bd, r_max, hCbd_pos, hrmax_pos, fun r hr0 hrle => ?_⟩
  obtain ⟨ρ_max, hρmax_pos, hρmax_le, hhad_ρ⟩ := hhad r hr0 hrle
  refine ⟨ρ_max, hρmax_pos, hρmax_le, fun ρ hρ0 hρle => ?_⟩
  obtain ⟨hHsc_dom, hHsc_cd, hHsc_close⟩ := hhad_ρ ρ hρ0 hρle
  let H_sc : Euc4 → Euc4 := fun z =>
    let z' := euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z)
    euc2ProdToEuc4 (r⁻¹ • euc4FstCLM (H z'), ρ⁻¹ • euc4SndCLM (H z'))
  let Θ_sc : Euc4 → Euc4 := fun z => Φ z + χ4 z • (H_sc z - L z)
  let D_out : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((r • euc4FstCLM).prod (ρ • euc4SndCLM))
  let Θ : Euc4 → Euc4 := fun z => D_out (Θ_sc z)
  have hL_fst (z : Euc4) : euc4FstCLM (L z) = euc4FstCLM z := by
    have h1 : euc4FstCLM (L z) = A (euc4FstCLM z) := by
      simp [L, euc2ProdToEuc4CLM, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1]; dsimp only [A]; rw [hA_id]; rfl
  have hTail : ∀ y w : Euc 2, 1 ≤ ‖y‖ → ‖y‖ ≤ R_tail → ‖w‖ ≤ 1 →
      euc2ProdToEuc4 (r • y, ρ • w) ∈ Metric.ball (0 : Euc4) r_H ∧
      (63.5 / 64 : ℝ) * r < ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (r • y, ρ • w)))).1‖ := fun y w hy1 hyR hw1 => by
    let z : Euc4 := euc2ProdToEuc4 (y, w)
    have hz_mem : z ∈ Metric.closedBall (0 : Euc4) R_dom := by
      rw [mem_closedBall_zero_iff]
      have hsq := sw04A1_euc4_norm_sq z
      rw [show (euc4ToEuc2Prod z).1 = y by simp [z, euc4ToEuc2Prod_euc2ProdToEuc4],
          show (euc4ToEuc2Prod z).2 = w by simp [z, euc4ToEuc2Prod_euc2ProdToEuc4]] at hsq
      dsimp only [R_dom]
      nlinarith [norm_nonneg z, norm_nonneg y, norm_nonneg w, hRtail, hyR, hw1]
    have hdom := hHsc_dom z (Metric.closedBall_subset_closedBall (by linarith) hz_mem)
    have hclose := (hHsc_close z hz_mem).1
    have hfst_diff : ‖r⁻¹ • euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - y‖ < 1 / 512 := by
      have hle : ‖euc4FstCLM (H_sc z - L z)‖ ≤ ‖H_sc z - L z‖ := by
        have hsq := sw04A1_euc4_norm_sq (H_sc z - L z)
        change ‖(euc4ToEuc2Prod (H_sc z - L z)).1‖ ≤ ‖H_sc z - L z‖
        nlinarith [norm_nonneg (H_sc z - L z), norm_nonneg (euc4ToEuc2Prod (H_sc z - L z)).1,
          sq_nonneg ‖(euc4ToEuc2Prod (H_sc z - L z)).2‖]
      have hEq : euc4FstCLM (H_sc z - L z) = r⁻¹ • euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - y := by
        rw [map_sub, hL_fst]
        simp [H_sc, z, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [← hEq]; exact (hle.trans_lt hclose).trans_le (min_le_right _ _)
    have hrev' : ‖y‖ - ‖r⁻¹ • euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w)))‖ ≤
        ‖r⁻¹ • euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - y‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hnorm_sc : ‖r⁻¹ • euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w)))‖ =
        r⁻¹ * ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (r • y, ρ • w)))).1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]; rfl
    rw [hnorm_sc] at hrev'
    have hgt : (63.5 / 64 : ℝ) < r⁻¹ * ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (r • y, ρ • w)))).1‖ := by
      linarith
    refine ⟨by simpa [z, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hdom, ?_⟩
    have hmul := mul_lt_mul_of_pos_left hgt hr0
    rwa [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul, mul_comm r] at hmul
  -- `C¹`-closeness of `Θ_sc` to `Φ` on `cthickening δ_nbhd K_col`:
  have hHsc_cd_U : ContDiffOn ℝ ∞ H_sc U_col :=
    hHsc_cd.mono fun z hz => mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp (hUcol_ball hz)).trans_lt (by linarith))
  have hΘsc_cd : ContDiffOn ℝ ∞ Θ_sc U_col :=
    hΦ_cd.add (hχ4_cd.smul (hHsc_cd_U.sub L.contDiff.contDiffOn))
  have hΘsc_close : ∀ z ∈ Metric.cthickening δ_nbhd K_col,
      ‖Θ_sc z - Φ z‖ < ε_stab ∧ ‖fderiv ℝ Θ_sc z - fderiv ℝ Φ z‖ < ε_stab := fun z hz => by
    have hzU : z ∈ U_col := hK1_sub hz
    have hzm : z ∈ Metric.closedBall (0 : Euc4) R_dom := hUcol_ball hzU
    obtain ⟨h0, h1⟩ := hHsc_close z hzm
    have hχm := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
    have hχd : ‖fderiv ℝ χ4 z‖ ≤ Mχ := (hBχ z hz).trans (le_max_right _ _)
    have hε_le : ε_H ≤ ε_stab / (4 * Mχ) := min_le_left _ _
    have hε_mul : 4 * Mχ * ε_H ≤ ε_stab := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Mχ)).mp hε_le; linarith
    constructor
    · rw [show Θ_sc z - Φ z = χ4 z • (H_sc z - L z) by simp [Θ_sc],
        norm_smul, Real.norm_of_nonneg hχm.1]
      have h1' : χ4 z * ‖H_sc z - L z‖ ≤ 1 * ‖H_sc z - L z‖ :=
        mul_le_mul_of_nonneg_right hχm.2 (norm_nonneg _)
      have h2' : 1 ≤ 4 * Mχ := by linarith [le_max_left (1 : ℝ) Bχ]
      nlinarith
    · have hdΦ := (hΦ_cd.contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
      have hdχ := (hχ4_cd.contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
      have hdH := (hHsc_cd_U.contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
      have hdDiff : DifferentiableAt ℝ (fun x => H_sc x - L x) z := hdH.sub L.differentiableAt
      have hfd_sub : fderiv ℝ (fun x => H_sc x - L x) z = fderiv ℝ H_sc z - L := by
        exact (hdH.hasFDerivAt.sub L.hasFDerivAt).fderiv
      have hfd_prod : fderiv ℝ (fun x => χ4 x • (H_sc x - L x)) z =
          (fderiv ℝ χ4 z).smulRight (H_sc z - L z) + χ4 z • (fderiv ℝ H_sc z - L) := by
        have h := (hdχ.hasFDerivAt.smul hdDiff.hasFDerivAt).fderiv
        rw [hfd_sub, add_comm] at h; exact h
      have hfd_Θ : fderiv ℝ Θ_sc z = fderiv ℝ Φ z + fderiv ℝ (fun x => χ4 x • (H_sc x - L x)) z :=
        (hdΦ.hasFDerivAt.add (hdχ.smul hdDiff).hasFDerivAt).fderiv
      rw [hfd_Θ, add_sub_cancel_left, hfd_prod]
      have htri := norm_add_le ((fderiv ℝ χ4 z).smulRight (H_sc z - L z)) (χ4 z • (fderiv ℝ H_sc z - L))
      have ht1 : ‖(fderiv ℝ χ4 z).smulRight (H_sc z - L z)‖ ≤ Mχ * ‖H_sc z - L z‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right hχd (norm_nonneg _)
      have ht2 : ‖χ4 z • (fderiv ℝ H_sc z - L)‖ ≤ ‖fderiv ℝ H_sc z - L‖ := by
        rw [norm_smul, Real.norm_of_nonneg hχm.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hχm.2
      have hM1 : 1 ≤ Mχ := le_max_left _ _
      nlinarith
  obtain ⟨hΘsc_inj, hΘsc_bij⟩ := hstab Θ_sc hΘsc_cd hΘsc_close
  have hDout_bij : Function.Bijective D_out := by
    let D_inv : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((r⁻¹ • euc4FstCLM).prod (ρ⁻¹ • euc4SndCLM))
    refine ⟨Function.LeftInverse.injective (g := D_inv) fun z => ?_,
      Function.RightInverse.surjective (g := D_inv) fun z => ?_⟩ <;>
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      simp [D_out, D_inv, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4,
        smul_smul, inv_mul_cancel₀ hr0.ne', inv_mul_cancel₀ hρ0.ne',
        mul_inv_cancel₀ hr0.ne', mul_inv_cancel₀ hρ0.ne']
  -- Reparametrize `s ∈ [1, 3/2]` linearly onto `‖y‖ ∈ [59/64, 1]` with `snd = id`!
  let A_lin : Cdx25B2RegularAnnulus Euc4 := sw04A1RadAnn (59 / 64) 1 (by norm_num) (by norm_num)
  let U_int : Set Euc4 := {z : Euc4 | 57 / 64 < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hUint_open : IsOpen U_int :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hUint_sub : U_int ⊆ K_col := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hLin_sub : A_lin.F '' cdx25B_annulus ⊆ U_int := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := sw04A1RadAnn_fst_norm (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 1) hz
    have h2 := sw04A1RadAnn_snd (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 1) z
    exact ⟨by change 57 / 64 < ‖(euc4ToEuc2Prod ((sw04A1RadAnn _ _ _ _).F z)).1‖; linarith [hz.1],
      by change ‖(euc4ToEuc2Prod ((sw04A1RadAnn _ _ _ _).F z)).1‖ < 65 / 64; linarith [hz.2.1],
      by change ‖(euc4ToEuc2Prod ((sw04A1RadAnn _ _ _ _).F z)).2‖ < 5 / 4; rw [h2]; linarith [hz.2.2]⟩
  have hΘ_cd : ContDiffOn ℝ ∞ Θ U_int :=
    D_out.contDiff.comp_contDiffOn (hΘsc_cd.mono (hUint_sub.trans hKcol_sub))
  have hΘ_bij : ∀ z ∈ U_int, Function.Bijective (fderiv ℝ Θ z) := fun z hz => by
    have hd := (hΘsc_cd.contDiffAt (hUcol_open.mem_nhds (hKcol_sub (hUint_sub hz)))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (D_out ∘ Θ_sc) z)
    rw [fderiv_comp z D_out.differentiableAt hd, D_out.fderiv]
    exact hDout_bij.comp (hΘsc_bij z (hUint_sub hz))
  have hΘ_inj : Set.InjOn Θ U_int := fun z₁ hz₁ z₂ hz₂ hEq =>
    hΘsc_inj (hUint_sub hz₁) (hUint_sub hz₂) (hDout_bij.1 hEq)
  let A_col : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_lin hUint_open (contMDiffOn_iff_contDiffOn.mpr hΘ_cd)
      (fun z hz => by rw [chartAt_self_eq]; exact hΘ_bij z hz) hΘ_inj hLin_sub
  have hΘ_eq_hi : ∀ y w : Euc 2, 63 / 64 ≤ ‖y‖ → ‖y‖ ≤ 1 → ‖w‖ ≤ 1 →
      Θ (euc2ProdToEuc4 (y, w)) = H (euc2ProdToEuc4 (r • y, ρ • w)) := fun y w hy1 _ _ => by
    have hχ1 : χ4 (euc2ProdToEuc4 (y, w)) = 1 := by
      dsimp only [χ4]; rw [show euc4FstCLM (euc2ProdToEuc4 (y, w)) = y by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, w))).1 = y; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
      exact radialCollarChi_eq_one hy1
    have hψ1 : radialCollarPsi ‖y‖ = 1 := radialCollarPsi_eq_one (by linarith)
    have hΦ_L : Φ (euc2ProdToEuc4 (y, w)) = L (euc2ProdToEuc4 (y, w)) := by
      dsimp only [Φ, L]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hψ1, hγC1]
      have h1 : A y = y := by dsimp only [A]; rw [hA_id]; rfl
      change euc2ProdToEuc4 (y, C w) = euc2ProdToEuc4 (A (euc4FstCLM (euc2ProdToEuc4 (y, w))), C (euc4SndCLM (euc2ProdToEuc4 (y, w))))
      rw [show euc4FstCLM (euc2ProdToEuc4 (y, w)) = y by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
          show euc4SndCLM (euc2ProdToEuc4 (y, w)) = w by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4], h1]
    change D_out (Φ (euc2ProdToEuc4 (y, w)) + χ4 (euc2ProdToEuc4 (y, w)) •
      (H_sc (euc2ProdToEuc4 (y, w)) - L (euc2ProdToEuc4 (y, w)))) = _
    rw [hχ1, one_smul, hΦ_L, add_sub_cancel]
    simp only [D_out, H_sc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply]
    change euc2ProdToEuc4 (r • (euc4FstCLM (euc2ProdToEuc4 (r⁻¹ • euc4FstCLM (H (euc2ProdToEuc4 (r • euc4FstCLM (euc2ProdToEuc4 (y, w)), ρ • euc4SndCLM (euc2ProdToEuc4 (y, w))))),
        ρ⁻¹ • euc4SndCLM (H (euc2ProdToEuc4 (r • euc4FstCLM (euc2ProdToEuc4 (y, w)), ρ • euc4SndCLM (euc2ProdToEuc4 (y, w)))))))),
      ρ • (euc4SndCLM (euc2ProdToEuc4 (r⁻¹ • euc4FstCLM (H (euc2ProdToEuc4 (r • euc4FstCLM (euc2ProdToEuc4 (y, w)), ρ • euc4SndCLM (euc2ProdToEuc4 (y, w))))),
        ρ⁻¹ • euc4SndCLM (H (euc2ProdToEuc4 (r • euc4FstCLM (euc2ProdToEuc4 (y, w)), ρ • euc4SndCLM (euc2ProdToEuc4 (y, w))))))))) = _
    have hfst : ∀ a b : Euc 2, euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := fun a b => by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : ∀ a b : Euc 2, euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := fun a b => by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hfst, hsnd, hfst, hsnd, smul_smul, smul_smul, mul_inv_cancel₀ hr0.ne', mul_inv_cancel₀ hρ0.ne',
      one_smul, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod _
  refine ⟨hTail, A_col, ?_, ?_, ?_⟩
  · intro q
    change Θ (A_lin.F (handleToEuc4 q.1)) = _
    rw [sw04A1RadAnn_in (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 1) q]
    have hn : ‖(59 / 64 : ℝ) • q.1.1.1‖ = 59 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 59 / 64),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hχ0 : χ4 (euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1)) = 0 := by
      dsimp only [χ4]; rw [show euc4FstCLM (euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1)) =
        (59 / 64 : ℝ) • q.1.1.1 by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
      exact radialCollarChi_eq_zero (by rw [hn]; norm_num)
    have hψ0 : radialCollarPsi ‖(59 / 64 : ℝ) • q.1.1.1‖ = 0 := radialCollarPsi_eq_zero (by rw [hn])
    change D_out (Φ _ + χ4 _ • _) = _
    rw [hχ0, zero_smul, add_zero]
    have hΦ0 : Φ (euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1) := by
      dsimp only [Φ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hψ0, hγC0, ContinuousLinearMap.id_apply]
    rw [hΦ0]
    change euc2ProdToEuc4 (r • euc4FstCLM (euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1)),
      ρ • euc4SndCLM (euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [show euc4FstCLM (euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1)) = (59 / 64 : ℝ) • q.1.1.1 by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
        show euc4SndCLM (euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1)) = q.1.2.1 by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
        smul_smul, mul_comm r (59 / 64)]
  · intro q
    change Θ (A_lin.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [sw04A1RadAnn_out (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 1) q, one_smul]
    exact hΘ_eq_hi q.1.1.1 q.1.2.1
      (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
      (mem_sphere_zero_iff_norm.mp q.2).le (mem_closedBall_zero_iff.mp q.1.2.2)
  · intro z hz
    set w0 := A_lin.F z
    have hw0_K : w0 ∈ K_col := hUint_sub (hLin_sub ⟨z, hz, rfl⟩)
    have hw0_norm : ‖(euc4ToEuc2Prod w0).1‖ = 59 / 64 + (1 - 59 / 64 : ℝ) * (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) :=
      sw04A1RadAnn_fst_norm (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 1) hz
    have h1 : 59 / 64 ≤ ‖(euc4ToEuc2Prod w0).1‖ := by linarith [hz.1]
    have hw0_snd : (euc4ToEuc2Prod w0).2 = (euc4ToEuc2Prod z).2 :=
      sw04A1RadAnn_snd (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 1) z
    have h3 : ‖(euc4ToEuc2Prod w0).2‖ ≤ 1 := by rw [hw0_snd]; exact hz.2.2
    have hclose := (hHsc_close w0 (hUcol_ball (hKcol_sub hw0_K))).1
    have hχm := radialCollarChi_mem_Icc ‖euc4FstCLM w0‖
    have hfst_err : ‖(euc4ToEuc2Prod (Θ_sc w0)).1 - (euc4ToEuc2Prod w0).1‖ < 1 / 512 := by
      have hEq : (euc4ToEuc2Prod (Θ_sc w0)).1 - (euc4ToEuc2Prod w0).1 =
          χ4 w0 • euc4FstCLM (H_sc w0 - L w0) := by
        have h1' : (euc4ToEuc2Prod (Θ_sc w0)).1 = (euc4ToEuc2Prod (Φ w0)).1 +
            χ4 w0 • euc4FstCLM (H_sc w0 - L w0) := by
          change euc4FstCLM (Φ w0 + χ4 w0 • (H_sc w0 - L w0)) = _
          rw [map_add, map_smul]; rfl
        have h2' : (euc4ToEuc2Prod (Φ w0)).1 = (euc4ToEuc2Prod w0).1 := by
          simp [Φ, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1', h2', add_sub_cancel_left]
      rw [hEq, norm_smul, Real.norm_of_nonneg hχm.1]
      have hle : ‖euc4FstCLM (H_sc w0 - L w0)‖ ≤ ‖H_sc w0 - L w0‖ := by
        have hsq := sw04A1_euc4_norm_sq (H_sc w0 - L w0)
        change ‖(euc4ToEuc2Prod (H_sc w0 - L w0)).1‖ ≤ ‖H_sc w0 - L w0‖
        nlinarith [norm_nonneg (H_sc w0 - L w0), norm_nonneg (euc4ToEuc2Prod (H_sc w0 - L w0)).1,
          sq_nonneg ‖(euc4ToEuc2Prod (H_sc w0 - L w0)).2‖]
      calc χ4 w0 * ‖euc4FstCLM (H_sc w0 - L w0)‖
          ≤ 1 * ‖H_sc w0 - L w0‖ := mul_le_mul hχm.2 hle (norm_nonneg _) zero_le_one
        _ < ε_H := by linarith
        _ ≤ 1 / 512 := min_le_right _ _
    have hΘ_fst_norm : ‖(euc4ToEuc2Prod (A_col.F z)).1‖ = r * ‖(euc4ToEuc2Prod (Θ_sc w0)).1‖ := by
      change ‖(euc4ToEuc2Prod (D_out (Θ_sc w0))).1‖ = _
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (r • (euc4ToEuc2Prod (Θ_sc w0)).1,
        ρ • (euc4ToEuc2Prod (Θ_sc w0)).2))).1‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr0.le]
    have hΘ_snd_norm : ‖(euc4ToEuc2Prod (A_col.F z)).2‖ = ρ * ‖(euc4ToEuc2Prod (Θ_sc w0)).2‖ := by
      change ‖(euc4ToEuc2Prod (D_out (Θ_sc w0))).2‖ = _
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (r • (euc4ToEuc2Prod (Θ_sc w0)).1,
        ρ • (euc4ToEuc2Prod (Θ_sc w0)).2))).2‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ0.le]
    have hΘsc_bd : ‖Θ_sc w0‖ ≤ C_bd := by
      have hΦ_bd : ‖Φ w0‖ ≤ max 1 BΦ := (hBΦ w0 hw0_K).trans (le_max_right _ _)
      have hterm : ‖χ4 w0 • (H_sc w0 - L w0)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hχm.1]
        have hle := (min_le_right _ _ : ε_H ≤ 1 / 512)
        have := mul_le_mul hχm.2 hclose.le (norm_nonneg _) zero_le_one
        linarith
      change ‖Φ w0 + χ4 w0 • (H_sc w0 - L w0)‖ ≤ max 1 BΦ + 1
      linarith [norm_add_le (Φ w0) (χ4 w0 • (H_sc w0 - L w0))]
    have hsplit : ‖(euc4ToEuc2Prod (Θ_sc w0)).1‖ ≤ ‖Θ_sc w0‖ ∧ ‖(euc4ToEuc2Prod (Θ_sc w0)).2‖ ≤ ‖Θ_sc w0‖ := by
      have hsq := sw04A1_euc4_norm_sq (Θ_sc w0)
      exact ⟨by nlinarith [norm_nonneg (Θ_sc w0), norm_nonneg (euc4ToEuc2Prod (Θ_sc w0)).1,
          sq_nonneg ‖(euc4ToEuc2Prod (Θ_sc w0)).2‖],
        by nlinarith [norm_nonneg (Θ_sc w0), norm_nonneg (euc4ToEuc2Prod (Θ_sc w0)).2,
          sq_nonneg ‖(euc4ToEuc2Prod (Θ_sc w0)).1‖]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hΘ_fst_norm]
      by_cases h61 : ‖(euc4ToEuc2Prod w0).1‖ ≤ 61 / 64
      · have hχ0 : χ4 w0 = 0 := radialCollarChi_eq_zero h61
        have hEq : (euc4ToEuc2Prod (Θ_sc w0)).1 = (euc4ToEuc2Prod w0).1 := by
          simp [Θ_sc, hχ0, Φ, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hEq, mul_comm (59 / 64 : ℝ)]; exact mul_le_mul_of_nonneg_left h1 hr0.le
      · push Not at h61
        have hrev : ‖(euc4ToEuc2Prod w0).1‖ - ‖(euc4ToEuc2Prod (Θ_sc w0)).1‖ ≤
            ‖(euc4ToEuc2Prod (Θ_sc w0)).1 - (euc4ToEuc2Prod w0).1‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        nlinarith
    · rw [hΘ_fst_norm, mul_comm]; exact mul_le_mul_of_nonneg_right (hsplit.1.trans hΘsc_bd) hr0.le
    · rw [hΘ_snd_norm, mul_comm]; exact mul_le_mul_of_nonneg_right (hsplit.2.trans hΘsc_bd) hρ0.le
    · intro hzo
      have hw0_lt1 : ‖(euc4ToEuc2Prod w0).1‖ < 1 := by linarith [hzo.2.1]
      by_cases h63 : ‖(euc4ToEuc2Prod w0).1‖ < 63 / 64
      · left
        rw [hΘ_fst_norm]
        have hrev := norm_sub_norm_le (euc4ToEuc2Prod (Θ_sc w0)).1 (euc4ToEuc2Prod w0).1
        nlinarith
      · right; push Not at h63
        refine ⟨r • (euc4ToEuc2Prod w0).1, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith
        · change Θ w0 = _
          have hΘw := hΘ_eq_hi (euc4ToEuc2Prod w0).1 (euc4ToEuc2Prod w0).2 h63 hw0_lt1.le h3
          rw [euc2ProdToEuc4_euc4ToEuc2Prod w0, hw0_snd] at hΘw
          exact hΘw

end IdARadialCollar

/-! ## Section 3: 12-Line `GL₂` Un-Ellipsing Annulus (`swPosGenus04A1_gl2_unellipse_annulus_euc`) -/

section GL2Unellipse

private lemma sw04A1_exists_refl_det_pos {L : Euc 2 →L[ℝ] Euc 2} (hbij : Function.Bijective L) :
    ∃ b : Bool, 0 < det2D (L.comp (tgReflX2D b)) := by
  have hne := det2D_ne_zero_of_bijective hbij
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨false, ?_⟩; rw [det2D_comp_tgReflX2D L false]; simp; linarith
  · refine ⟨true, ?_⟩; rw [det2D_comp_tgReflX2D L true]; simp; linarith

/-- **12-Line `GL₂` Un-Ellipsing Annulus (`swPosGenus04A1_gl2_unellipse_annulus_euc`)**:
For any bijective `A : Euc 2 →L[ℝ] Euc 2`, builds `b_q : Bool`, `R_round > 1`, and a regular
embedded `Cdx25B2RegularAnnulus Euc4` going from `(A⁻¹ θ, ξ)` (`s = 1`) directly to
`(R_round • tgReflX2D b_q θ, ξ)` (`s = 3/2`) with `1 ≤ ‖A (fst (A_unell z))‖` (strict on
`1 < ‖u‖`) AND `‖fst (A_unell z)‖ ≤ R_round` (strict on `cdx25B_openAnnulus`)! -/
theorem swPosGenus04A1_gl2_unellipse_annulus_euc
    (A : Euc 2 →L[ℝ] Euc 2) (hA_bij : Function.Bijective A) :
    ∃ (b_q : Bool) (R_round : ℝ) (A_unell : Cdx25B2RegularAnnulus Euc4),
      1 < R_round ∧
      (∀ q : attachingRegion,
        A (euc4FstCLM (A_unell.F (handleToEuc4 q.1))) = q.1.1.1 ∧
        euc4SndCLM (A_unell.F (handleToEuc4 q.1)) = q.1.2.1) ∧
      (∀ q : attachingRegion,
        A_unell.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (R_round • tgReflX2D b_q q.1.1.1, q.1.2.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        1 ≤ ‖A (euc4FstCLM (A_unell.F z))‖ ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → 1 < ‖A (euc4FstCLM (A_unell.F z))‖) ∧
        ‖(euc4ToEuc2Prod (A_unell.F z)).1‖ ≤ R_round ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A_unell.F z)).1‖ < R_round) ∧
        (euc4ToEuc2Prod (A_unell.F z)).2 = (euc4ToEuc2Prod z).2) := by
  let eA : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hA_bij.1) (LinearMap.range_eq_top.mpr hA_bij.2)
  obtain ⟨b_q, hdet⟩ := sw04A1_exists_refl_det_pos hA_bij
  let L : Euc 2 →L[ℝ] Euc 2 := A.comp (tgReflX2D b_q)
  have hdetId : 0 < det2D (ContinuousLinearMap.id ℝ (Euc 2)) := by
    simp [det2D, euc2E0, euc2E1]
  obtain ⟨γL, hγL_cd, hγL0, hγL1, hγL_bij⟩ := exists_gl2_pos_path_to_id L hdet
  -- Smooth CLM curve `γL : ℝ → (Euc 2 →L[ℝ] Euc 2)` and uniform bounds on `[0, 1]`:
  have hγL_clm : ContDiff ℝ ∞ γL := by
    let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hEq : γL = fun t => p0.smulRight (γL t euc2E0) + p1.smulRight (γL t euc2E1) := by
      funext t; ext v
      have hv := euc2_decomp v
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
      simp [p0, p1]
    rw [hEq]
    exact ((ContinuousLinearMap.smulRightL ℝ (Euc 2) (Euc 2) p0).contDiff.comp
        (hγL_cd.comp (contDiff_id.prodMk contDiff_const))).add
      ((ContinuousLinearMap.smulRightL ℝ (Euc 2) (Euc 2) p1).contDiff.comp
        (hγL_cd.comp (contDiff_id.prodMk contDiff_const)))
  obtain ⟨p_min, hp_mem, hp_min⟩ :=
    (isCompact_Icc.prod (isCompact_sphere (0 : Euc 2) 1)).exists_isMinOn
      ⟨(0, euc2E0), ⟨⟨le_rfl, zero_le_one⟩, by
        rw [mem_sphere_zero_iff_norm]; simp [euc2E0, EuclideanSpace.norm_eq]⟩⟩
      (hγL_cd.continuous.norm.continuousOn)
  have hm_pos : 0 < ‖γL p_min.1 p_min.2‖ := norm_pos_iff.mpr fun h0 => by
    have hv0 : p_min.2 = 0 := (hγL_bij p_min.1 hp_mem.1).1 (h0.trans (map_zero _).symm)
    have h1 : ‖p_min.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp_mem.2
    rw [hv0, norm_zero] at h1; norm_num at h1
  let C_inv : ℝ := ‖γL p_min.1 p_min.2‖⁻¹
  have hCinv0 : 0 < C_inv := inv_pos.mpr hm_pos
  have hinv_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Euc 2, ‖v‖ ≤ C_inv * ‖γL t v‖ := fun t ht v => by
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Euc 2 := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hmin : ‖γL p_min.1 p_min.2‖ ≤ ‖γL t u‖ := isMinOn_iff.mp hp_min (t, u) ⟨ht, hu_mem⟩
      rw [show ‖γL t u‖ = ‖v‖⁻¹ * ‖γL t v‖ by
        dsimp only [u]; rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]] at hmin
      have h1 : ‖v‖ * ‖γL p_min.1 p_min.2‖ ≤ ‖γL t v‖ := by
        have := mul_le_mul_of_nonneg_left hmin hv_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul] at this
      dsimp only [C_inv]; rwa [inv_mul_eq_div, le_div_iff₀ hm_pos]
  obtain ⟨B_der, hB_der⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hγL_clm.continuous_deriv (by simp)).continuousOn
  let C_lip : ℝ := max 1 B_der
  have hClip0 : 0 < C_lip := zero_lt_one.trans_le (le_max_left _ _)
  have hder_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γL t‖ ≤ C_lip := fun t ht =>
    (hB_der t ht).trans (le_max_right _ _)
  have hlip_bd : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      ‖γL t₁ - γL t₂‖ ≤ C_lip * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ => by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := γL) (s := Set.Icc (0 : ℝ) 1)
      (C := C_lip) (fun t _ => hγL_clm.differentiable (by simp) t) hder_bd (convex_Icc _ _) ht₂ ht₁
    simpa [Real.norm_eq_abs] using hmv
  let M : ℝ := C_inv * C_lip + 1
  have hM0 : 0 < M := by positivity
  let ΦA : Euc 2 → Euc 2 := fun y =>
    Real.exp (M * (radialCollarPsi ‖y‖ - 1)) • γL (radialCollarPsi ‖y‖) y
  have hΦA_cd : ContDiffOn ℝ ∞ ΦA {y : Euc 2 | y ≠ 0} := fun y hy => by
    have hn : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) y := contDiffAt_norm ℝ hy
    have hψ : ContDiffAt ℝ ∞ (fun u : Euc 2 => radialCollarPsi ‖u‖) y :=
      contDiff_radialCollarPsi.contDiffAt.comp y hn
    have hexp : ContDiffAt ℝ ∞ (fun u : Euc 2 => Real.exp (M * (radialCollarPsi ‖u‖ - 1))) y :=
      Real.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul (hψ.sub contDiffAt_const))
    have hact : ContDiffAt ℝ ∞ (fun u : Euc 2 => γL (radialCollarPsi ‖u‖) u) y :=
      hγL_cd.contDiffAt.comp y (hψ.prodMk contDiffAt_id)
    exact (hexp.smul hact).contDiffWithinAt
  have hΦA_lo : ∀ y : Euc 2, ‖y‖ ≤ 59 / 64 → ΦA y = Real.exp (-M) • y := fun y hy => by
    simp only [ΦA, radialCollarPsi_eq_zero hy, hγL0, ContinuousLinearMap.id_apply]; congr 2; ring
  have hΦA_hi : ∀ y : Euc 2, 61 / 64 ≤ ‖y‖ → ΦA y = L y := fun y hy => by
    simp only [ΦA, radialCollarPsi_eq_one hy, hγL1, sub_self, mul_zero, Real.exp_zero, one_smul]
  have hΦA_inj : Set.InjOn ΦA {y : Euc 2 | y ≠ 0} := by
    have hstep : ∀ y₁ y₂ : Euc 2, y₁ ≠ 0 → y₂ ≠ 0 → ‖y₁‖ ≤ ‖y₂‖ → ΦA y₁ = ΦA y₂ → y₁ = y₂ := by
      intro y₁ y₂ hy₁ hy₂ hle hEq
      set r₁ := ‖y₁‖; set r₂ := ‖y₂‖
      have hr₁ : 0 < r₁ := norm_pos_iff.mpr hy₁
      set s₁ := radialCollarPsi r₁; set s₂ := radialCollarPsi r₂
      have hs₁_mem := radialCollarPsi_mem_Icc r₁
      have hs₂_mem := radialCollarPsi_mem_Icc r₂
      have hs_le : s₁ ≤ s₂ := radialCollarPsi_mono hle
      rcases eq_or_lt_of_le hle with hr_eq | hr_lt
      · have hs_eq : s₁ = s₂ := congrArg radialCollarPsi hr_eq
        dsimp only [ΦA] at hEq
        change Real.exp (M * (s₁ - 1)) • γL s₁ y₁ = Real.exp (M * (s₂ - 1)) • γL s₂ y₂ at hEq
        rw [hs_eq] at hEq
        exact (hγL_bij s₂ hs₂_mem).1 (smul_right_injective (Euc 2) (Real.exp_pos _).ne' hEq)
      · exfalso
        let c : ℝ := Real.exp (M * (s₁ - s₂))
        have hc_pos : 0 < c := Real.exp_pos _
        have hrel : γL s₂ y₂ = c • γL s₁ y₁ := by
          dsimp only [ΦA] at hEq
          change Real.exp (M * (s₁ - 1)) • γL s₁ y₁ = Real.exp (M * (s₂ - 1)) • γL s₂ y₂ at hEq
          have hmul := congrArg (Real.exp (-(M * (s₂ - 1))) • ·) hEq.symm
          rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
            smul_smul, ← Real.exp_add] at hmul
          have hexp_eq : -(M * (s₂ - 1)) + M * (s₁ - 1) = M * (s₁ - s₂) := by ring
          rwa [hexp_eq] at hmul
        have hdiff : γL s₂ (y₂ - c • y₁) = c • (γL s₁ - γL s₂) y₁ := by
          rw [map_sub, map_smul, hrel, sub_apply, smul_sub]
        have hnorm_diff : ‖y₂ - c • y₁‖ ≤ C_inv * ‖c • (γL s₁ - γL s₂) y₁‖ := by
          rw [← hdiff]; exact hinv_bd s₂ hs₂_mem _
        have htri : ‖y₂‖ ≤ ‖c • y₁‖ + ‖y₂ - c • y₁‖ := by
          have := norm_add_le (c • y₁) (y₂ - c • y₁); simpa [add_sub_cancel] using this
        have hnorm_rhs : ‖c • (γL s₁ - γL s₂) y₁‖ ≤ c * (C_lip * (s₂ - s₁)) * r₁ := by
          rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
          have h1 : ‖(γL s₁ - γL s₂) y₁‖ ≤ ‖γL s₁ - γL s₂‖ * r₁ := ContinuousLinearMap.le_opNorm _ _
          have h2 : ‖γL s₁ - γL s₂‖ ≤ C_lip * (s₂ - s₁) := by
            have := hlip_bd s₁ hs₁_mem s₂ hs₂_mem; rwa [abs_of_nonpos (by linarith), neg_sub] at this
          calc c * ‖(γL s₁ - γL s₂) y₁‖
              ≤ c * (‖γL s₁ - γL s₂‖ * r₁) := mul_le_mul_of_nonneg_left h1 hc_pos.le
            _ ≤ c * (C_lip * (s₂ - s₁) * r₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hr₁.le) hc_pos.le
            _ = c * (C_lip * (s₂ - s₁)) * r₁ := by ring
        have hcy1 : ‖c • y₁‖ = c * r₁ := by rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        have hr2_le : r₂ ≤ c * r₁ * (1 + C_inv * C_lip * (s₂ - s₁)) := by
          have h1 : ‖y₂ - c • y₁‖ ≤ C_inv * (c * (C_lip * (s₂ - s₁)) * r₁) :=
            hnorm_diff.trans (mul_le_mul_of_nonneg_left hnorm_rhs hCinv0.le)
          change r₂ ≤ _ at htri; rw [hcy1] at htri; linarith
        have hexp_le : 1 + C_inv * C_lip * (s₂ - s₁) ≤ Real.exp (C_inv * C_lip * (s₂ - s₁)) := by
          have := Real.add_one_le_exp (C_inv * C_lip * (s₂ - s₁)); linarith
        have hprod : c * (1 + C_inv * C_lip * (s₂ - s₁)) ≤ 1 := by
          calc c * (1 + C_inv * C_lip * (s₂ - s₁))
              ≤ Real.exp (M * (s₁ - s₂)) * Real.exp (C_inv * C_lip * (s₂ - s₁)) :=
                mul_le_mul_of_nonneg_left hexp_le hc_pos.le
            _ = Real.exp (-(s₂ - s₁)) := by rw [← Real.exp_add]; congr 1; dsimp only [M]; ring
            _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
            _ = 1 := Real.exp_zero
        have hr2_le_r1 : r₂ ≤ r₁ := by
          calc r₂ ≤ (c * (1 + C_inv * C_lip * (s₂ - s₁))) * r₁ := by linarith
            _ ≤ 1 * r₁ := mul_le_mul_of_nonneg_right hprod hr₁.le
            _ = r₁ := one_mul r₁
        linarith
    intro y₁ hy₁ y₂ hy₂ hEq
    rcases le_total ‖y₁‖ ‖y₂‖ with h | h
    · exact hstep y₁ y₂ hy₁ hy₂ h hEq
    · exact (hstep y₂ y₁ hy₂ hy₁ h hEq.symm).symm
  have hΦA_bij : ∀ y : Euc 2, y ≠ 0 → Function.Bijective (fderiv ℝ ΦA y) := fun y hy => by
    set r := ‖y‖
    have hr : 0 < r := norm_pos_iff.mpr hy
    let u : Euc 2 := r⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
    set s := radialCollarPsi r
    set dψ := deriv radialCollarPsi r
    have hs_mem := radialCollarPsi_mem_Icc r
    have hdψ_nn : 0 ≤ dψ := deriv_radialCollarPsi_nonneg r
    set E := Real.exp (M * (s - 1))
    have hE_pos : 0 < E := Real.exp_pos _
    have hn_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖) (innerSL ℝ u) y := by
      have hsq : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
        convert (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y) using 1
        · funext x; exact (real_inner_self_eq_norm_sq x).symm
        · ext w; simp [fderivInnerCLM_apply, real_inner_comm]; ring
      have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hr).ne').comp_hasFDerivAt y hsq
      have heq : (Real.sqrt ∘ fun x : Euc 2 => ‖x‖ ^ 2) = fun x : Euc 2 => ‖x‖ :=
        funext fun x => Real.sqrt_sq (norm_nonneg x)
      rw [heq, Real.sqrt_sq hr.le] at hsqrt
      refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [u, smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      field_simp [hr.ne']
    have hψ_at : HasDerivAt radialCollarPsi dψ ‖y‖ :=
      (contDiff_radialCollarPsi.differentiable (by simp) r).hasDerivAt
    have hψ_fd : HasFDerivAt (radialCollarPsi ∘ fun x : Euc 2 => ‖x‖) (dψ • innerSL ℝ u) y :=
      hψ_at.comp_hasFDerivAt y hn_fd
    have hE_fd : HasFDerivAt (fun x : Euc 2 => Real.exp (M * (radialCollarPsi ‖x‖ - 1)))
        ((E * M * dψ) • innerSL ℝ u) y := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (M * (t - 1))) (E * M) s := by
        have hlin : HasDerivAt (fun t : ℝ => M * (t - 1)) M s := by
          simpa using ((hasDerivAt_id s).sub_const 1).const_mul M
        exact (Real.hasDerivAt_exp (M * (s - 1))).comp s hlin
      refine (h1.comp_hasFDerivAt y hψ_fd).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [smul_apply, smul_eq_mul]; ring
    have hγ_fd : HasFDerivAt (fun x : Euc 2 => γL (radialCollarPsi ‖x‖))
        ((dψ • innerSL ℝ u).smulRight (deriv γL s)) y := by
      have hγ_at : HasFDerivAt γL ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv γL s)) s :=
        (hγL_clm.differentiable (by simp) s).hasDerivAt.hasFDerivAt
      refine (hγ_at.comp y hψ_fd).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [ContinuousLinearMap.smulRight_apply, smul_smul]
    have hact_fd : HasFDerivAt (fun x : Euc 2 => γL (radialCollarPsi ‖x‖) x)
        (((dψ • innerSL ℝ u).smulRight (deriv γL s y)) + γL s) y := by
      have h := hγ_fd.clm_apply (hasFDerivAt_id y)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [add_comm]; rfl
    have hΦA_fd : HasFDerivAt ΦA
        (((E * M * dψ) • innerSL ℝ u).smulRight (γL s y) +
          E • (((dψ • innerSL ℝ u).smulRight (deriv γL s y)) + γL s)) y := by
      have h := hE_fd.smul hact_fd
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
      rw [add_comm]
    have hinj : Function.Injective (fderiv ℝ ΦA y) := by
      rw [hΦA_fd.fderiv, injective_iff_map_eq_zero]; intro v hv
      have h0 : E • (γL s v + (dψ * ⟪u, v⟫) • (M • γL s y + deriv γL s y)) = 0 := by
        calc E • (γL s v + (dψ * ⟪u, v⟫) • (M • γL s y + deriv γL s y))
            = (((E * M * dψ) • innerSL ℝ u).smulRight (γL s y) +
                E • (((dψ • innerSL ℝ u).smulRight (deriv γL s y)) + γL s)) v := by
              simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
                innerSL_apply_apply, smul_eq_mul]; module
          _ = 0 := hv
      have h1 : γL s v + (dψ * ⟪u, v⟫) • (M • γL s y + deriv γL s y) = 0 :=
        (smul_eq_zero.mp h0).resolve_left hE_pos.ne'
      have hy_eq : y = r • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have h2 : γL s (v + (r * M * dψ * ⟪u, v⟫) • u) = -(r * dψ * ⟪u, v⟫) • deriv γL s u := by
        rw [map_add, map_smul]
        have h1' : γL s v + (r * M * dψ * ⟪u, v⟫) • γL s u + (r * dψ * ⟪u, v⟫) • deriv γL s u = 0 := by
          rw [show γL s y = r • γL s u by rw [hy_eq, map_smul],
              show deriv γL s y = r • deriv γL s u by rw [hy_eq, map_smul]] at h1
          calc γL s v + (r * M * dψ * ⟪u, v⟫) • γL s u + (r * dψ * ⟪u, v⟫) • deriv γL s u
              = γL s v + (dψ * ⟪u, v⟫) • (M • (r • γL s u) + r • deriv γL s u) := by module
            _ = 0 := h1
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1'
      have hnorm_lhs : ‖v + (r * M * dψ * ⟪u, v⟫) • u‖ ≤ C_inv * C_lip * (r * dψ * |⟪u, v⟫|) := by
        have h3 := hinv_bd s hs_mem (v + (r * M * dψ * ⟪u, v⟫) • u)
        rw [h2, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
          abs_of_pos hr, abs_of_nonneg hdψ_nn] at h3
        have h4 : ‖deriv γL s u‖ ≤ C_lip := by
          have := (ContinuousLinearMap.le_opNorm (deriv γL s) u).trans
            (mul_le_mul_of_nonneg_right (hder_bd s hs_mem) (norm_nonneg u))
          rwa [hu_norm, mul_one] at this
        have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ r * dψ * |⟪u, v⟫|)
        calc ‖v + (r * M * dψ * ⟪u, v⟫) • u‖
            ≤ C_inv * (r * dψ * |⟪u, v⟫| * ‖deriv γL s u‖) := h3
          _ ≤ C_inv * (r * dψ * |⟪u, v⟫| * C_lip) := mul_le_mul_of_nonneg_left h5 hCinv0.le
          _ = C_inv * C_lip * (r * dψ * |⟪u, v⟫|) := by ring
      have hcs : |⟪u, v⟫ * (1 + r * M * dψ)| ≤ ‖v + (r * M * dψ * ⟪u, v⟫) • u‖ := by
        have hinner : ⟪u, v + (r * M * dψ * ⟪u, v⟫) • u⟫ = ⟪u, v⟫ * (1 + r * M * dψ) := by
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; ring
        rw [← hinner]
        have := abs_real_inner_le_norm u (v + (r * M * dψ * ⟪u, v⟫) • u)
        rwa [hu_norm, one_mul] at this
      have huv0 : ⟪u, v⟫ = 0 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + r * M * dψ)] at hcs
        have hle' := hcs.trans hnorm_lhs
        have hstep' : |⟪u, v⟫| * (1 + r * dψ) ≤ 0 := by
          have : |⟪u, v⟫| * (1 + r * M * dψ) - C_inv * C_lip * (r * dψ * |⟪u, v⟫|) =
              |⟪u, v⟫| * (1 + r * dψ) := by dsimp only [M]; ring
          linarith
        exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left hstep' (by positivity)) (abs_nonneg _))
      rw [huv0, mul_zero, zero_smul, add_zero] at h1
      exact (hγL_bij s hs_mem).1 (h1.trans (map_zero _).symm)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let c_sc : ℝ := Real.exp M * (64 / 59)
  let R_round : ℝ := Real.exp M * (61 / 59)
  have hc_pos : 0 < c_sc := by positivity
  have hR1 : 1 < R_round := by
    have h1 : 1 < Real.exp M := Real.one_lt_exp_iff.mpr hM0
    dsimp only [R_round]; nlinarith
  let U_ne : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
  have hUne_open : IsOpen U_ne := isOpen_ne.preimage euc4FstCLM.continuous
  let Post : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (c_sc • eA.symm (ΦA (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)
  have hPost_cd : ContDiffOn ℝ ∞ Post U_ne := fun z hz => by
    have hΦA_at : ContDiffAt ℝ ∞ ΦA (euc4FstCLM z) := hΦA_cd.contDiffAt (isOpen_ne.mem_nhds hz)
    have hf1_comp : ContDiffAt ℝ ∞ (fun x : Euc4 => eA.symm (ΦA (euc4FstCLM x))) z :=
      (eA.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (euc4FstCLM z) hΦA_at).comp z
        euc4FstCLM.contDiff.contDiffAt
    have hf1 : ContDiffAt ℝ ∞ (fun x : Euc4 => c_sc • eA.symm (ΦA (euc4FstCLM x))) z :=
      hf1_comp.const_smul c_sc
    exact (contDiff_euc2ProdToEuc4.contDiffAt.comp z
      (hf1.prodMk euc4SndCLM.contDiff.contDiffAt)).contDiffWithinAt
  have hPost_bij : ∀ z ∈ U_ne, Function.Bijective (fderiv ℝ Post z) := fun z hz => by
    have hdΦA := (hΦA_cd.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
    have h1 : HasFDerivAt (ΦA ∘ euc4FstCLM)
        ((fderiv ℝ ΦA (euc4FstCLM z)).comp euc4FstCLM) z :=
      hdΦA.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
    have hf1_fd : HasFDerivAt (fun x : Euc4 => c_sc • eA.symm (ΦA (euc4FstCLM x)))
        ((c_sc • eA.symm.toContinuousLinearMap).comp ((fderiv ℝ ΦA (euc4FstCLM z)).comp euc4FstCLM)) z :=
      (c_sc • eA.symm.toContinuousLinearMap).hasFDerivAt.comp z h1
    have hPost_fd : HasFDerivAt Post
        (euc2ProdToEuc4CLM.comp (((c_sc • eA.symm.toContinuousLinearMap).comp
          ((fderiv ℝ ΦA (euc4FstCLM z)).comp euc4FstCLM)).prod euc4SndCLM)) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (hf1_fd.prodMk euc4SndCLM.hasFDerivAt)
    have hinj : Function.Injective (fderiv ℝ Post z) := by
      rw [hPost_fd.fderiv, injective_iff_map_eq_zero]; intro dw hdw
      have h1' : c_sc • eA.symm (fderiv ℝ ΦA (euc4FstCLM z) (euc4FstCLM dw)) = 0 := by
        have := congrArg (fun x => (euc4ToEuc2Prod x).1) hdw
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (c_sc • eA.symm (fderiv ℝ ΦA (euc4FstCLM z) (euc4FstCLM dw)),
          euc4SndCLM dw))).1 = (euc4ToEuc2Prod 0).1 at this
        rwa [euc4ToEuc2Prod_euc2ProdToEuc4, sw04A1_euc4ToEuc2Prod_zero] at this
      have h2' : euc4SndCLM dw = 0 := by
        have := congrArg (fun x => (euc4ToEuc2Prod x).2) hdw
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (c_sc • eA.symm (fderiv ℝ ΦA (euc4FstCLM z) (euc4FstCLM dw)),
          euc4SndCLM dw))).2 = (euc4ToEuc2Prod 0).2 at this
        rwa [euc4ToEuc2Prod_euc2ProdToEuc4, sw04A1_euc4ToEuc2Prod_zero] at this
      have h1'' : euc4FstCLM dw = 0 := (hΦA_bij _ hz).1
        (eA.symm.injective (((smul_eq_zero.mp h1').resolve_left hc_pos.ne').trans (map_zero _).symm) |>.trans (map_zero _).symm)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw]
      have h0 : euc4ToEuc2Prod dw = (0, 0) := Prod.ext h1'' h2'
      rw [h0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hPost_inj : Set.InjOn Post U_ne := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
    have h2 := congrArg (fun x => (euc4ToEuc2Prod x).2) hEq
    simp only [Post, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hy : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
      hΦA_inj hz₁ hz₂ (eA.symm.injective (smul_right_injective (Euc 2) hc_pos.ne' h1))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hy h2)
  let A_lin : Cdx25B2RegularAnnulus Euc4 := sw04A1RadAnn (59 / 64) (61 / 64) (by norm_num) (by norm_num)
  have hLin_sub : A_lin.F '' cdx25B_annulus ⊆ U_ne := by
    rintro _ ⟨z, hz, rfl⟩
    have hn := sw04A1RadAnn_fst_norm (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 61 / 64) hz
    exact norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod ((sw04A1RadAnn _ _ _ _).F z)).1‖ ≠ 0; linarith [hz.1])
  let A_unell : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_lin hUne_open (contMDiffOn_iff_contDiffOn.mpr hPost_cd)
      (fun z hz => by rw [chartAt_self_eq]; exact hPost_bij z hz) hPost_inj hLin_sub
  have hSep_lo : ∀ y : Euc 2, 59 / 64 < ‖y‖ → 1 < ‖c_sc • ΦA y‖ := fun y hy => by
    by_contra hle; push Not at hle
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hΦA_ne : ΦA y ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' fun h0 =>
      hy_ne ((hγL_bij _ (radialCollarPsi_mem_Icc _)).1 (h0.trans (map_zero _).symm))
    let y₁ : Euc 2 := Real.exp M • ΦA y
    have hy₁_ne : y₁ ≠ 0 := smul_ne_zero (Real.exp_pos M).ne' hΦA_ne
    have hy₁_norm : ‖y₁‖ ≤ 59 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le] at hle
      dsimp only [y₁]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos M).le]
      dsimp only [c_sc] at hle; linarith
    have hΦA_y₁ : ΦA y₁ = ΦA y := by
      rw [hΦA_lo y₁ hy₁_norm]; dsimp only [y₁]
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    have heq := hΦA_inj hy₁_ne hy_ne hΦA_y₁
    rw [heq] at hy₁_norm; linarith
  have hSep_hi : ∀ y : Euc 2, y ≠ 0 → ‖y‖ < 61 / 64 → ‖c_sc • eA.symm (ΦA y)‖ < R_round := fun y hy_ne hy => by
    by_contra hge; push Not at hge
    let y₂ : Euc 2 := c_sc⁻¹ • tgReflX2D b_q (c_sc • eA.symm (ΦA y))
    have hy₂_norm : 61 / 64 ≤ ‖y₂‖ := by
      dsimp only [y₂]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), tgReflX2D_norm]
      have h1 := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hc_pos.le)
      have h2 : c_sc⁻¹ * R_round = 61 / 64 := by dsimp only [c_sc, R_round]; field_simp [(Real.exp_pos M).ne']
      linarith
    have hy₂_ne : y₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hΦA_y₂ : ΦA y₂ = ΦA y := by
      rw [hΦA_hi y₂ hy₂_norm]
      change A (tgReflX2D b_q (c_sc⁻¹ • tgReflX2D b_q (c_sc • eA.symm (ΦA y)))) = ΦA y
      rw [map_smul, tgReflX2D_invol, map_smul, map_smul,
        show A (eA.symm (ΦA y)) = ΦA y from eA.apply_symm_apply _,
        smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    have heq := hΦA_inj hy₂_ne hy_ne hΦA_y₂
    rw [heq] at hy₂_norm; linarith
  have hLin_snd : ∀ z : Euc4, (euc4ToEuc2Prod (A_lin.F z)).2 = (euc4ToEuc2Prod z).2 := fun z =>
    sw04A1RadAnn_snd (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 61 / 64) z
  have hLin_fst_norm : ∀ z ∈ cdx25B_annulus,
      ‖(euc4ToEuc2Prod (A_lin.F z)).1‖ = 59 / 64 + (2 / 64 : ℝ) * (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) := fun z hz => by
    have hn := sw04A1RadAnn_fst_norm (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 61 / 64) hz
    change ‖(euc4ToEuc2Prod ((sw04A1RadAnn _ _ _ _).F z)).1‖ = _; linarith
  refine ⟨b_q, R_round, A_unell, hR1, ?_, ?_, ?_⟩
  · intro q
    change A (euc4FstCLM (Post (A_lin.F (handleToEuc4 q.1)))) = q.1.1.1 ∧
      euc4SndCLM (Post (A_lin.F (handleToEuc4 q.1))) = q.1.2.1
    rw [sw04A1RadAnn_in (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 61 / 64) q]
    have hn : ‖(59 / 64 : ℝ) • q.1.1.1‖ = 59 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 59 / 64),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hP : Post (euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 (c_sc • eA.symm (ΦA ((59 / 64 : ℝ) • q.1.1.1)), q.1.2.1) := by
      dsimp only [Post]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hP]
    constructor
    · rw [show euc4FstCLM (euc2ProdToEuc4 (c_sc • eA.symm (ΦA ((59 / 64 : ℝ) • q.1.1.1)), q.1.2.1)) =
        c_sc • eA.symm (ΦA ((59 / 64 : ℝ) • q.1.1.1)) by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
      rw [hΦA_lo _ hn.le, map_smul, show A (eA.symm _) = _ from eA.apply_symm_apply _,
        smul_smul, smul_smul]
      have hc1 : c_sc * Real.exp (-M) * (59 / 64) = 1 := by
        dsimp only [c_sc]; rw [show Real.exp M * (64 / 59) * Real.exp (-M) * (59 / 64) =
          (Real.exp M * Real.exp (-M)) * ((64 / 59) * (59 / 64)) by ring,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero]; norm_num
      rw [hc1, one_smul]
    · change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro q
    change Post (A_lin.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [sw04A1RadAnn_out (by norm_num : (0 : ℝ) < 59 / 64) (by norm_num : (59 / 64 : ℝ) < 61 / 64) q]
    dsimp only [Post]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hn : ‖(61 / 64 : ℝ) • q.1.1.1‖ = 61 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 61 / 64),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    rw [hΦA_hi _ hn.ge]
    change euc2ProdToEuc4 (c_sc • eA.symm (A (tgReflX2D b_q ((61 / 64 : ℝ) • q.1.1.1))), q.1.2.1) = _
    rw [show eA.symm (A _) = _ from eA.symm_apply_apply _, map_smul, smul_smul]
    congr 1; apply Prod.ext
    · dsimp only; congr 1; dsimp only [c_sc, R_round]; ring
    · rfl
  · intro z hz
    set y := (euc4ToEuc2Prod (A_lin.F z)).1
    have hy_norm := hLin_fst_norm z hz
    have hy_lo : 59 / 64 ≤ ‖y‖ := by linarith [hz.1]
    have hy_hi : ‖y‖ ≤ 61 / 64 := by linarith [hz.2.1]
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hFst_eq : (euc4ToEuc2Prod (A_unell.F z)).1 = c_sc • eA.symm (ΦA y) := by
      change (euc4ToEuc2Prod (Post (A_lin.F z))).1 = _
      simp [Post, euc4ToEuc2Prod_euc2ProdToEuc4, y]
    have hA_eq : A (euc4FstCLM (A_unell.F z)) = c_sc • ΦA y := by
      change A (euc4ToEuc2Prod (A_unell.F z)).1 = _
      rw [hFst_eq, map_smul, show A (eA.symm (ΦA y)) = ΦA y from eA.apply_symm_apply _]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hA_eq]
      rcases eq_or_lt_of_le hy_lo with hEq | hlt
      · rw [hΦA_lo y hEq.symm.le, smul_smul, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.exp_pos _).le), ← hEq]
        dsimp only [c_sc]
        rw [show Real.exp M * (64 / 59) * Real.exp (-M) * (59 / 64) =
          (Real.exp M * Real.exp (-M)) * ((64 / 59) * (59 / 64)) by ring,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        norm_num
      · exact (hSep_lo y hlt).le
    · intro h1lt
      rw [hA_eq]; exact hSep_lo y (by linarith)
    · rw [hFst_eq]
      rcases eq_or_lt_of_le hy_hi with hEq | hlt
      · rw [hΦA_hi y hEq.ge]
        change ‖c_sc • eA.symm (A (tgReflX2D b_q y))‖ ≤ R_round
        rw [show eA.symm (A _) = _ from eA.symm_apply_apply _, norm_smul,
          Real.norm_of_nonneg hc_pos.le, tgReflX2D_norm, hEq]
        dsimp only [c_sc, R_round]; linarith
      · exact (hSep_hi y hy_ne hlt).le
    · intro hzo
      rw [hFst_eq]
      exact hSep_hi y hy_ne (by linarith [hzo.2.1])
    · change (euc4ToEuc2Prod (Post (A_lin.F z))).2 = _
      simp only [Post, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact hLin_snd z

end GL2Unellipse

#print axioms swPosGenus04A1_pureShear_bridge_euc
#print axioms swPosGenus04A1_idA_radial_collar_euc
#print axioms swPosGenus04A1_gl2_unellipse_annulus_euc

end Poincare4DModern.Core
