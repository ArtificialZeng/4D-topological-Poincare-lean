/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckGlue4D_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `Sub24_08A`: Universal `Cdx25B2RegularAnnulus` ↔ Donor Punctured-Torus & Base-Puncture Seam Absorption
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_08A_AnnulusToDonorTorusGlue4D`)

Compact (<20 KB) zero-overlap geometric bridge connecting ANY regular exterior tube annulus
`A : Cdx25B2RegularAnnulus M` (e.g., from `ChildALead_08/10`, `Sub24Prot_04A/04B0/04C`,
`CdxAstraV3B_02C/02F1/02G`, `SwRSplice_01`, `Cdx25B2_02`) directly into `Sub24_07B` /
`SmoothModelSurfaceStage4D`:

1. **`sub24_08A_absorb_annulus_into_puncturedTorus`**:
   Absorbs `A : Cdx25B2RegularAnnulus M` (matching a regular punctured torus `T_map` along
   `A.F ((3/2) • θ, v) = T_map (torusChordMap ((1/4) • θ, v))`) directly into `T_map` on
   `modelPuncturedTorus4D`, producing `(torusF', U_T')` that:
   - is `ContMDiffOn ∞`, `Bijective fderiv`, `InjOn modelPuncturedTorus4D`,
   - satisfies `torusF' (torusChordMap (q, v)) = A.F (4 • q, v)` **identically on the entire
     collar `{1/4 ≤ ‖q‖ ≤ 9/32, ‖v‖ ≤ 1}`** (in particular, its boundary at `‖q‖ = 1/4` equals
     `A.F (handleToEuc4 q.1)` verbatim!),
   - **fixes `torusBasisAMap` and `torusBasisBMap` pointwise** (so all thinned donor top caps from
     `SwCaseAAlt_03` / `SwM1Donor_01` / `SwPosGenus_01` attach verbatim with zero modification!),
   - keeps its image inside `A.F '' cdx25B_annulus ∪ V_out ∪ T_map '' modelPuncturedTorus4D`
     (giving 1-line `hTor_clear` against full-width `v6StepDKbB Qv`, pairwise disjointness, and
     control diameters!).
2. **`sub24_08A_smooth_base_puncture_seam`**:
   Smoothly glues ONE base puncture `(u, δ)` of `(F, UF)` on `{δ ≤ ‖x - u‖ ≤ (1 + ε) * δ}` onto
   `A : Cdx25B2RegularAnnulus M` (matching `F` pointwise at `‖w‖ = 1` ↔ `‖x - u‖ = δ`), producing:
   - a smooth regular map `G` on an open neighborhood of `{1/2 ≤ ‖s‖ ≤ 1 + ε, ‖v‖ ≤ 1}` agreeing
     identically with `F (u + δ • s, v)` on `{1 + ε/2 ≤ ‖s‖}` (leaving `F` untouched outside
     `ball u ((1 + ε/2) * δ)`!),
   - a smoothed `A' : Cdx25B2RegularAnnulus M` with the EXACT same outer rim `A'.F ((3/2) • θ, v) =
     A.F ((3/2) • θ, v)` and matching `G` across `‖s‖ = 1` so `hseam_open` holds automatically with
     ZERO seam-germ assumption on `F` or `A`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Radial Diffeomorphisms (`sub24_08A_psi`, `sub24_08A_radMap4D`, `sub24_08A_revRad4D`) -/

section RadialHelpers

/-- Smooth strictly-increasing radial profile `ψ(r) = 4 r - (1/2) (1 - smoothTransition (16 (r - 9/32)))`:
equals `4 r - 1/2` on `r ≤ 9/32` (`ψ(1/4) = 1/2`), equals `4 r` on `r ≥ 11/32` (`ψ(3/8) = 3/2`),
and has `ψ'(r) ≥ 4 > 0` everywhere on `ℝ`. -/
def sub24_08A_psi (r : ℝ) : ℝ :=
  4 * r - (1 / 2 : ℝ) * (1 - Real.smoothTransition (16 * (r - 9 / 32)))

private lemma sub24_08A_psi_contDiff : ContDiff ℝ ∞ sub24_08A_psi := by
  unfold sub24_08A_psi
  exact (contDiff_const.mul contDiff_id).sub
    (contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))))

private lemma sub24_08A_psi_hasDerivAt (r : ℝ) :
    HasDerivAt sub24_08A_psi (4 + 8 * deriv Real.smoothTransition (16 * (r - 9 / 32))) r := by
  have hlin : HasDerivAt (fun x : ℝ => 16 * (x - 9 / 32)) 16 r := by
    simpa using ((hasDerivAt_id r).sub_const (9 / 32 : ℝ)).const_mul (16 : ℝ)
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (16 * (r - 9 / 32)))
      (16 * (r - 9 / 32)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt (Real.smoothTransition ∘ fun x : ℝ => 16 * (x - 9 / 32))
      (deriv Real.smoothTransition (16 * (r - 9 / 32)) * 16) r :=
    hst.comp r hlin
  have hsub : HasDerivAt (fun x : ℝ => 4 * x - (1 / 2 : ℝ) * (1 - Real.smoothTransition (16 * (x - 9 / 32))))
      (4 * 1 - (1 / 2 : ℝ) * (0 - deriv Real.smoothTransition (16 * (r - 9 / 32)) * 16)) r :=
    ((hasDerivAt_id r).const_mul (4 : ℝ)).sub (((hasDerivAt_const r (1 : ℝ)).sub hcomp).const_mul (1 / 2 : ℝ))
  have hring : 4 + 8 * deriv Real.smoothTransition (16 * (r - 9 / 32)) =
      4 * 1 - (1 / 2 : ℝ) * (0 - deriv Real.smoothTransition (16 * (r - 9 / 32)) * 16) := by ring
  rw [hring]; exact hsub

private lemma sub24_08A_psi_deriv_ge_four (r : ℝ) :
    4 ≤ 4 + 8 * deriv Real.smoothTransition (16 * (r - 9 / 32)) := by
  have hnn : 0 ≤ deriv Real.smoothTransition (16 * (r - 9 / 32)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  linarith

private lemma sub24_08A_psi_strictMono : StrictMono sub24_08A_psi :=
  strictMono_of_deriv_pos fun r => by
    rw [(sub24_08A_psi_hasDerivAt r).deriv]
    linarith [sub24_08A_psi_deriv_ge_four r]

private lemma sub24_08A_psi_eq_low {r : ℝ} (hr : r ≤ 9 / 32) :
    sub24_08A_psi r = 4 * r - 1 / 2 := by
  unfold sub24_08A_psi
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private lemma sub24_08A_psi_eq_high {r : ℝ} (hr : 11 / 32 ≤ r) :
    sub24_08A_psi r = 4 * r := by
  unfold sub24_08A_psi
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private lemma sub24_08A_psi_pos {r : ℝ} (hr : 1 / 8 < r) : 0 < sub24_08A_psi r := by
  have h0 := Real.smoothTransition.nonneg (16 * (r - 9 / 32))
  unfold sub24_08A_psi; linarith

private lemma sub24_08A_hasFDerivAt_norm_euc2 {u : Euc 2} (hu : 0 < ‖u‖) :
    HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
  have hinner : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have heq : (fun h : Euc 2 => ‖u + h‖ ^ 2 - ‖u‖ ^ 2 - ((2 : ℝ) • innerSL ℝ u) h) =
        fun h : Euc 2 => ‖h‖ ^ 2 := by
      funext h
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
        norm_add_sq_real]
      ring
    rw [heq, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : Euc 2) hc] with h hh
    rw [mem_ball_zero_iff] at hh
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    nlinarith [norm_nonneg h]
  have hpos : ‖u‖ ^ 2 ≠ 0 := by positivity
  have hsqrt := HasDerivAt.comp_hasFDerivAt (f := fun x : Euc 2 => ‖x‖ ^ 2) u
    (Real.hasDerivAt_sqrt hpos) hinner
  have heq : (Real.sqrt ∘ fun x : Euc 2 => ‖x‖ ^ 2) = fun x : Euc 2 => ‖x‖ := by
    funext x; exact Real.sqrt_sq (norm_nonneg x)
  rw [heq] at hsqrt
  convert hsqrt using 1
  ext v
  simp only [smul_apply, smul_eq_mul, Real.sqrt_sq hu.le]
  field_simp [hu.ne']

/-- 2D radial reparametrization `u ↦ (ψ(‖u‖) / ‖u‖) • u` on `{1/8 < ‖u‖}`. -/
def sub24_08A_radMap2D (u : Euc 2) : Euc 2 :=
  (sub24_08A_psi ‖u‖ / ‖u‖) • u

/-- 4D radial reparametrization `(q, v) ↦ (sub24_08A_radMap2D q, v)` on `{1/8 < ‖q‖}`. -/
def sub24_08A_radMap4D (w : Euc4) : Euc4 :=
  euc2ProdToEuc4 (sub24_08A_radMap2D (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)

private lemma sub24_08A_radMap2D_norm {u : Euc 2} (hu : 1 / 8 < ‖u‖) :
    ‖sub24_08A_radMap2D u‖ = sub24_08A_psi ‖u‖ := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hpsi : 0 < sub24_08A_psi ‖u‖ := sub24_08A_psi_pos hu
  unfold sub24_08A_radMap2D
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpsi.le hu0.le), div_mul_cancel₀ _ hu0.ne']

private lemma sub24_08A_radMap2D_contDiffOn :
    ContDiffOn ℝ ∞ sub24_08A_radMap2D {u : Euc 2 | (1 / 8 : ℝ) < ‖u‖} := by
  have hnorm : ContDiffOn ℝ ∞ (fun u : Euc 2 => ‖u‖) {u : Euc 2 | (1 / 8 : ℝ) < ‖u‖} :=
    fun u hu => (contDiffAt_norm ℝ (by intro h; simp [h] at hu; linarith)).contDiffWithinAt
  exact ((sub24_08A_psi_contDiff.comp_contDiffOn hnorm).div hnorm fun u hu => by
    have : (1 / 8 : ℝ) < ‖u‖ := hu; linarith).smul contDiffOn_id

private lemma sub24_08A_radMap2D_bij_fderiv {u : Euc 2} (hu : 1 / 8 < ‖u‖) :
    Function.Bijective (fderiv ℝ sub24_08A_radMap2D u) := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hpsi0 : 0 < sub24_08A_psi ‖u‖ := sub24_08A_psi_pos hu
  set f' : ℝ := 4 + 8 * deriv Real.smoothTransition (16 * (‖u‖ - 9 / 32))
  have hf'_pos : 0 < f' := by linarith [sub24_08A_psi_deriv_ge_four ‖u‖]
  have hg : HasDerivAt (fun r : ℝ => sub24_08A_psi r / r)
      ((f' * ‖u‖ - sub24_08A_psi ‖u‖ * 1) / ‖u‖ ^ 2) ‖u‖ :=
    (sub24_08A_psi_hasDerivAt ‖u‖).div (hasDerivAt_id ‖u‖) hu0.ne'
  have hgn : HasFDerivAt (fun x : Euc 2 => sub24_08A_psi ‖x‖ / ‖x‖)
      (((f' * ‖u‖ - sub24_08A_psi ‖u‖ * 1) / ‖u‖ ^ 2) • (‖u‖⁻¹ • innerSL ℝ u)) u :=
    hg.comp_hasFDerivAt u (sub24_08A_hasFDerivAt_norm_euc2 hu0)
  let L : Euc2 →L[ℝ] Euc2 :=
    (sub24_08A_psi ‖u‖ / ‖u‖) • ContinuousLinearMap.id ℝ Euc2 +
      (((f' * ‖u‖ - sub24_08A_psi ‖u‖ * 1) / ‖u‖ ^ 2) • (‖u‖⁻¹ • innerSL ℝ u)).smulRight u
  have hR : HasFDerivAt sub24_08A_radMap2D L u :=
    hgn.smul (hasFDerivAt_id u)
  rw [hR.fderiv]
  have hinj : Function.Injective L := by
    intro a b hab
    have hh : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    set h := a - b
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul] at hh
    have hdot := congrArg (fun w : Euc 2 => ⟪u, w⟫) hh
    simp only [inner_zero_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hdot
    have hfact : (sub24_08A_psi ‖u‖ / ‖u‖) * ⟪u, h⟫ +
        ((f' * ‖u‖ - sub24_08A_psi ‖u‖ * 1) / ‖u‖ ^ 2 * (‖u‖⁻¹ * ⟪u, h⟫)) * ‖u‖ ^ 2 =
        f' * ⟪u, h⟫ := by
      field_simp [hu0.ne']; ring
    have hinner0 : ⟪u, h⟫ = 0 := by
      have : f' * ⟪u, h⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hf'_pos.ne'
    rw [hinner0, mul_zero, mul_zero, zero_smul, add_zero] at hh
    have hh0 : h = 0 := (smul_eq_zero.mp hh).resolve_left (div_pos hpsi0 hu0).ne'
    exact sub_eq_zero.mp hh0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma sub24_08A_radMap4D_regular :
    ContDiffOn ℝ ∞ sub24_08A_radMap4D {w : Euc4 | (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod w).1‖} ∧
    (∀ w : Euc4, (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod w).1‖ → Function.Bijective (fderiv ℝ sub24_08A_radMap4D w)) ∧
    InjOn sub24_08A_radMap4D {w : Euc4 | (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod w).1‖} := by
  let U : Set Euc4 := {w : Euc4 | (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod w).1‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const euc4FstCLM.continuous.norm
  have hcd : ContDiffOn ℝ ∞ sub24_08A_radMap4D U :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((sub24_08A_radMap2D_contDiffOn.comp euc4FstCLM.contDiff.contDiffOn fun _ hw => hw).prodMk
        euc4SndCLM.contDiff.contDiffOn)
  refine ⟨hcd, ?_, ?_⟩
  · intro w hw
    have h1 : HasFDerivAt (sub24_08A_radMap2D ∘ euc4FstCLM)
        ((fderiv ℝ sub24_08A_radMap2D (euc4ToEuc2Prod w).1).comp euc4FstCLM) w :=
      ((sub24_08A_radMap2D_contDiffOn.contDiffAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.comp
        w euc4FstCLM.hasFDerivAt
    have hprod : HasFDerivAt sub24_08A_radMap4D
        (euc2ProdToEuc4CLM.comp
          (((fderiv ℝ sub24_08A_radMap2D (euc4ToEuc2Prod w).1).comp euc4FstCLM).prod euc4SndCLM)) w :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp w (h1.prodMk euc4SndCLM.hasFDerivAt)
    rw [hprod.fderiv]
    have hinj : Function.Injective (euc2ProdToEuc4CLM.comp
        (((fderiv ℝ sub24_08A_radMap2D (euc4ToEuc2Prod w).1).comp euc4FstCLM).prod euc4SndCLM)) := by
      intro a b hab
      have h12 := congrArg euc4ToEuc2Prod hab
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at h12
      change euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ sub24_08A_radMap2D (euc4ToEuc2Prod w).1) (euc4FstCLM a),
          euc4SndCLM a)) =
        euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ sub24_08A_radMap2D (euc4ToEuc2Prod w).1) (euc4FstCLM b),
          euc4SndCLM b)) at h12
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h12
      have h12' := Prod.mk.inj h12
      have hfst : euc4FstCLM a = euc4FstCLM b := (sub24_08A_radMap2D_bij_fderiv hw).1 h12'.1
      have hsnd : euc4SndCLM a = euc4SndCLM b := h12'.2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b]
      exact congrArg euc2ProdToEuc4 (Prod.ext hfst hsnd)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have hw1' : (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod w₁).1‖ := hw₁
    have h12 := congrArg euc4ToEuc2Prod heq
    simp only [sub24_08A_radMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at h12
    have hnorm := congrArg norm h12.1
    rw [sub24_08A_radMap2D_norm hw₁, sub24_08A_radMap2D_norm hw₂] at hnorm
    have hnr : ‖(euc4ToEuc2Prod w₁).1‖ = ‖(euc4ToEuc2Prod w₂).1‖ := sub24_08A_psi_strictMono.injective hnorm
    have hcoeff_pos : 0 < sub24_08A_psi ‖(euc4ToEuc2Prod w₁).1‖ / ‖(euc4ToEuc2Prod w₁).1‖ :=
      div_pos (sub24_08A_psi_pos hw₁) (by linarith)
    have hfst : (euc4ToEuc2Prod w₁).1 = (euc4ToEuc2Prod w₂).1 := by
      unfold sub24_08A_radMap2D at h12
      rw [← hnr] at h12
      exact smul_right_injective Euc2 hcoeff_pos.ne' h12.1
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod w₁, ← euc2ProdToEuc4_euc4ToEuc2Prod w₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hfst h12.2)

/-- Smooth radial reflection involution `(s, v) ↦ ((2 - ‖s‖) / ‖s‖ • s, v)` on `{0 < ‖s‖ < 2}`. -/
def sub24_08A_revRad4D (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (((2 - ‖(euc4ToEuc2Prod z).1‖) / ‖(euc4ToEuc2Prod z).1‖) •
    (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

lemma sub24_08A_revRad4D_norm {z : Euc4}
    (h0 : 0 < ‖(euc4ToEuc2Prod z).1‖) (h2 : ‖(euc4ToEuc2Prod z).1‖ < 2) :
    ‖(euc4ToEuc2Prod (sub24_08A_revRad4D z)).1‖ = 2 - ‖(euc4ToEuc2Prod z).1‖ := by
  unfold sub24_08A_revRad4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h0.le),
    div_mul_cancel₀ _ h0.ne']

lemma sub24_08A_revRad4D_invol {z : Euc4}
    (h0 : 0 < ‖(euc4ToEuc2Prod z).1‖) (h2 : ‖(euc4ToEuc2Prod z).1‖ < 2) :
    sub24_08A_revRad4D (sub24_08A_revRad4D z) = z := by
  have hn := sub24_08A_revRad4D_norm h0 h2
  have hpos : 0 < 2 - ‖(euc4ToEuc2Prod z).1‖ := by linarith
  dsimp only [sub24_08A_revRad4D] at hn ⊢
  rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hn ⊢
  rw [hn, smul_smul]
  have hc : (2 - (2 - ‖(euc4ToEuc2Prod z).1‖)) / (2 - ‖(euc4ToEuc2Prod z).1‖) *
      ((2 - ‖(euc4ToEuc2Prod z).1‖) / ‖(euc4ToEuc2Prod z).1‖) = 1 := by
    field_simp [h0.ne', hpos.ne']; ring
  rw [hc, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

private lemma sub24_08A_revRad4D_regular :
    let D : Set Euc4 := {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 2}
    IsOpen D ∧ ContDiffOn ℝ ∞ sub24_08A_revRad4D D ∧
    (∀ z ∈ D, Function.Bijective (fderiv ℝ sub24_08A_revRad4D z)) ∧
    InjOn sub24_08A_revRad4D D := by
  let D : Set Euc4 := {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 2}
  have hD : IsOpen D :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) D := fun z hz =>
    ((contDiffAt_norm ℝ (by
      intro h; have hz1 : 0 < ‖euc4FstCLM z‖ := hz.1
      rw [h, norm_zero] at hz1; linarith)).comp z
      euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hcd : ContDiffOn ℝ ∞ sub24_08A_revRad4D D :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((((contDiffOn_const.sub hnorm).div hnorm fun z hz => hz.1.ne').smul
        euc4FstCLM.contDiff.contDiffOn).prodMk euc4SndCLM.contDiff.contDiffOn)
  refine ⟨hD, hcd, ?_, ?_⟩
  · intro z hz
    have hmem : sub24_08A_revRad4D z ∈ D := by
      change 0 < ‖(euc4ToEuc2Prod (sub24_08A_revRad4D z)).1‖ ∧
        ‖(euc4ToEuc2Prod (sub24_08A_revRad4D z)).1‖ < 2
      rw [sub24_08A_revRad4D_norm hz.1 hz.2]
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hev : (sub24_08A_revRad4D ∘ sub24_08A_revRad4D) =ᶠ[𝓝 z] id := by
      filter_upwards [hD.mem_nhds hz] with x hx
      exact sub24_08A_revRad4D_invol hx.1 hx.2
    have hcomp : (fderiv ℝ sub24_08A_revRad4D (sub24_08A_revRad4D z)).comp
        (fderiv ℝ sub24_08A_revRad4D z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z ((hcd.contDiffAt (hD.mem_nhds hmem)).differentiableAt (by simp))
        ((hcd.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)), hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ sub24_08A_revRad4D z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [← sub24_08A_revRad4D_invol hz₁.1 hz₁.2, ← sub24_08A_revRad4D_invol hz₂.1 hz₂.2, heq]

private lemma sub24_08A_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  have hS1 : IsCompact (Metric.sphere (0 : Euc 2) 1) := isCompact_sphere 0 1
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp hS1
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hclosed : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
       (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
    unfold torusThickMap
    refine euc2ProdToEuc4CLM.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  exact (hclosed.isCompact.prod isCompact_univ).image hcont

private lemma sub24_08A_torusChordMap_mem_puncturedTorus {q v : Euc 2}
    (hq_lo : 1 / 4 ≤ ‖q‖) (hq_hi : ‖q‖ ≤ 3 / 8) (hv : ‖v‖ ≤ 1) :
    torusChordMap (euc2ProdToEuc4 (q, v)) ∈ modelPuncturedTorus4D := by
  have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq_hi).trans (by norm_num)
  have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq_hi).trans (by norm_num)
  refine ⟨((⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
    ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩),
    ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨?_, trivial⟩, by simp [torusChordMap]⟩
  change (1 / 16 : ℝ) ≤ ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
  rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
  have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
    have h := (EuclideanSpace.norm_sq_eq q).symm; rw [Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [hsq]; nlinarith

private lemma sub24_08A_norm_sq_euc4 (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, euc4ToEuc2Prod,
    mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma sub24_08A_unit_dist_sq {u : Euc 2} (hu : ‖u‖ = 1) :
    ‖u - torusBaseE0‖ ^ 2 = 2 * (1 - u 0) := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := (EuclideanSpace.norm_sq_eq u).symm
    rw [Fin.sum_univ_two, hu] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, sub_zero]
  nlinarith only [hsq]

private lemma sub24_08A_basisA_far (p : attachingRegion) :
    (3 / 8 : ℝ) ^ 2 < ‖torusThickInvTheta (torusBasisAMap p) - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi (torusBasisAMap p) - torusBaseE0‖ ^ 2 := by
  have hθ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusAntiE0, EuclideanSpace.norm_eq]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ ≤ 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  obtain ⟨_, k2, _⟩ := torusThickInv_leftInverse hθ hφ hv
  change (3 / 8 : ℝ) ^ 2 < _
  rw [show torusBasisAMap p = torusThickMap p.1.1.1
    (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0)
    (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) from rfl, k2]
  have hd := sub24_08A_unit_dist_sq hφ
  have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hcos : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    have h2 : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [mul_pow, ← sq_abs ((p.1.2 : Euc 2) 0)]; nlinarith [hw0, abs_nonneg ((p.1.2 : Euc 2) 0)]
    linarith
  have h0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0 =
      -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    simp [rotAngle2D, torusAntiE0]
  rw [hd, h0]; nlinarith [sq_nonneg ‖torusThickInvTheta (torusBasisAMap p) - torusBaseE0‖]

private lemma sub24_08A_basisB_far (p : attachingRegion) :
    (3 / 8 : ℝ) ^ 2 < ‖torusThickInvTheta (torusBasisBMap p) - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi (torusBasisBMap p) - torusBaseE0‖ ^ 2 := by
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusAntiE0, EuclideanSpace.norm_eq]
  have hφ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ ≤ 1 := by
    rw [norm_rotAngle2D]; simp [torusAntiE0, EuclideanSpace.norm_eq]
  obtain ⟨k1, _, _⟩ := torusThickInv_leftInverse hθ hφ hv
  change (3 / 8 : ℝ) ^ 2 < _
  rw [show torusBasisBMap p = torusThickMap
    (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) p.1.1.1
    (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) from rfl, k1]
  have hd := sub24_08A_unit_dist_sq hθ
  have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hcos : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    have h2 : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [mul_pow, ← sq_abs ((p.1.2 : Euc 2) 0)]; nlinarith [hw0, abs_nonneg ((p.1.2 : Euc 2) 0)]
    linarith
  have h0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0 =
      -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    simp [rotAngle2D, torusAntiE0]
  rw [hd, h0]; nlinarith [sq_nonneg ‖torusThickInvPhi (torusBasisBMap p) - torusBaseE0‖]

end RadialHelpers

/-! ## Section 2: Absorbing a `Cdx25B2RegularAnnulus` Into a Punctured Torus (`sub24_08A_absorb_annulus_into_puncturedTorus`) -/

section AbsorbAnnulusIntoTorus

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Universal Annulus-to-Punctured-Torus Absorption (`sub24_08A_absorb_annulus_into_puncturedTorus`)**:
Given ANY regular embedded punctured torus `(T_map, U_T)` on `modelPuncturedTorus4D` and ANY
`A : Cdx25B2RegularAnnulus M` whose outer rim (`‖w‖ = 3/2`) matches `T_map (torusChordMap ((1/4) • θ, v))`
with `A.F '' cdx25B_openAnnulus` disjoint from `T_map '' modelPuncturedTorus4D`, absorbs `A` cleanly into
`T_map` on `modelPuncturedTorus4D` while:
- keeping `torusBasisAMap` and `torusBasisBMap` **100% unchanged pointwise**,
- matching `A.F (4 • q, v)` **identically on the entire collar `{1/4 ≤ ‖q‖ ≤ 9/32, ‖v‖ ≤ 1}`**,
- confining the entire image to `A.F '' cdx25B_annulus ∪ V_out ∪ T_map '' modelPuncturedTorus4D`! -/
theorem sub24_08A_absorb_annulus_into_puncturedTorus
    {T_map : Euc4 → M} {U_T : Set Euc4}
    (hUT_open : IsOpen U_T)
    (hT_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T_map U_T)
    (hT_bij : ∀ z ∈ U_T, Function.Bijective (fderiv ℝ (chartAt Euc4 (T_map z) ∘ T_map) z))
    (hT_dom : modelPuncturedTorus4D ⊆ U_T)
    (hT_inj : Set.InjOn T_map modelPuncturedTorus4D)
    (A : Cdx25B2RegularAnnulus M)
    (hSeam : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T_map (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))))
    (hDisj : Disjoint (A.F '' cdx25B_openAnnulus) (T_map '' modelPuncturedTorus4D))
    {V_out : Set M} (hV_open : IsOpen V_out)
    (hV_seam : ∀ q : attachingRegion,
      T_map (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ V_out) :
    ∃ (torusF' : Euc4 → M) (U_T' : Set Euc4),
      IsOpen U_T' ∧ modelPuncturedTorus4D ⊆ U_T' ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusF' U_T' ∧
      (∀ z ∈ U_T', Function.Bijective (fderiv ℝ (chartAt Euc4 (torusF' z) ∘ torusF') z)) ∧
      Set.InjOn torusF' modelPuncturedTorus4D ∧
      (∀ q v : Euc 2, 1 / 4 ≤ ‖q‖ → ‖q‖ ≤ 9 / 32 → ‖v‖ ≤ 1 →
        torusF' (torusChordMap (euc2ProdToEuc4 (q, v))) = A.F (euc2ProdToEuc4 ((4 : ℝ) • q, v))) ∧
      (∀ p : attachingRegion,
        torusF' (torusThickMap (swarmNeckSeamParam true ⟨p.1.1.1, p.2⟩).1.1.1
          (swarmNeckSeamParam true ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) = A.F (handleToEuc4 p.1)) ∧
      (∀ p : attachingRegion,
        torusF' (torusBasisAMap p) = T_map (torusBasisAMap p) ∧
        torusF' (torusBasisBMap p) = T_map (torusBasisBMap p)) ∧
      torusF' '' modelPuncturedTorus4D ⊆
        A.F '' cdx25B_annulus ∪ V_out ∪ T_map '' modelPuncturedTorus4D ∧
      torusF' '' (modelPuncturedTorus4D \
          torusChordMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆
        A.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out ∪ T_map '' modelPuncturedTorus4D := by
  classical
  -- Step 1: Compact far-torus complement so `V_eff ⊆ V_out` avoids `T_map '' K_far` automatically.
  let K_far_dom : Set Euc4 := modelPuncturedTorus4D ∩
    {z : Euc4 | (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}
  have hInvCont := contDiffOn_torusThickInv.continuousOn
  have hDistCont : ContinuousOn
      (fun z : Euc4 => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) torusThickOpenDom :=
    ((((continuous_fst.comp_continuousOn hInvCont).sub continuousOn_const).norm.pow 2).add
     ((((continuous_fst.comp continuous_snd).comp_continuousOn hInvCont).sub continuousOn_const).norm.pow 2))
  have hKfar_cpt : IsCompact K_far_dom := by
    have hcl_sub : IsClosed {z : Euc4 | z ∈ modelPuncturedTorus4D ∧
        (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2} := by
      have hopen : IsOpen (torusThickOpenDom ∩
          {z : Euc4 | ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2}) :=
        hDistCont.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio
      have heq : {z : Euc4 | z ∈ modelPuncturedTorus4D ∧
          (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi z - torusBaseE0‖ ^ 2} =
          modelPuncturedTorus4D \ (torusThickOpenDom ∩
            {z : Euc4 | ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
              ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2}) := by
        ext z; constructor
        · rintro ⟨hm, hge⟩; exact ⟨hm, fun ⟨_, hlt⟩ => not_lt_of_ge hge hlt⟩
        · rintro ⟨hm, hnot⟩
          refine ⟨hm, not_lt.mp fun hlt => hnot ⟨modelPuncturedTorus4D_subset_openDom hm, hlt⟩⟩
      rw [heq]
      exact sub24_08A_isCompact_modelPuncturedTorus4D.isClosed.sdiff hopen
    exact sub24_08A_isCompact_modelPuncturedTorus4D.of_isClosed_subset hcl_sub inter_subset_left
  let K_far : Set M := T_map '' K_far_dom
  have hKfar_cl : IsClosed K_far :=
    (hKfar_cpt.image_of_continuousOn (hT_cd.continuousOn.mono (inter_subset_left.trans hT_dom))).isClosed
  let V_eff : Set M := V_out ∩ K_farᶜ
  have hVeff_open : IsOpen V_eff := hV_open.inter hKfar_cl.isOpen_compl
  -- Step 2: Set up `F_in` (on `[1/2, 1]`) and `F_out` (on `[1, 3/2]`) for `glueSmooth4DAlongSeamWithInner_injOn`.
  let J_in := cdx25B2_radAffine (3 / 2) (2 / 3)
  let D_in := cdx25B2_radAffineDom (2 / 3)
  let U_in := D_in ∩ J_in ⁻¹' A.U
  let K_in := cdx25B2_annBand (1 / 2) 1
  let F_in := A.F ∘ J_in
  obtain ⟨hJin_cd, hJin_bij, hJin_inj⟩ :=
    cdx25B2_radAffine_regular (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 2 / 3)
  obtain ⟨hUin_open, hFin_cd, hFin_bij⟩ :=
    cdx25B2_precomp_regular (cdx25B2_radAffineDom_open (2 / 3)) A.hU A.hcd A.hbij hJin_cd hJin_bij
  have hJin_data (z : Euc4) (hz : z ∈ K_in) :
      z ∈ D_in ∧ J_in z ∈ cdx25B_annulus ∧
        ‖(euc4ToEuc2Prod (J_in z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ + 1 / 2 := by
    have hDz : z ∈ D_in := ⟨by linarith [hz.1], by linarith [hz.1]⟩
    have hn := cdx25B2_radAffine_norm (by norm_num : (0 : ℝ) < 3 / 2) hDz
    have he : ‖(euc4ToEuc2Prod (J_in z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ + 1 / 2 := by
      change ‖(euc4ToEuc2Prod (J_in z)).1‖ = _ at hn; linarith
    exact ⟨hDz, ⟨by linarith [hz.1], by linarith [hz.2.1],
      by rw [cdx25B2_radAffine_snd]; exact hz.2.2⟩, he⟩
  have hKin_sub : K_in ⊆ U_in := fun z hz => ⟨(hJin_data z hz).1, A.hSub (hJin_data z hz).2.1⟩
  have hFin_inj : InjOn F_in K_in := fun z hz w hw he =>
    hJin_inj (hJin_data z hz).1 (hJin_data w hw).1 (A.hinj (hJin_data z hz).2.1 (hJin_data w hw).2.1 he)
  have hKin_cpt : IsCompact K_in := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
      ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    have hs := sub24_08A_norm_sq_euc4 z
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
      hz.2.1, hz.2.2]
  let J_out := cdx25B2_radScale (1 / 4)
  let S_ch : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 2}
  have hSch_open : IsOpen S_ch :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  let U_ch : Set Euc4 := S_ch ∩ torusChordMap ⁻¹' U_T
  obtain ⟨hUch_open, hTch_cd, hTch_bij⟩ := cdx25B2_precomp_regular hSch_open hUT_open hT_cd hT_bij
    (contDiffOn_torusChordMap.mono fun _ hw => hw.1)
    (fun w hw => swarmNeckGlue_torusChordMap_bijective_fderiv hw.1 hw.2)
  let U_out : Set Euc4 := Set.univ ∩ J_out ⁻¹' U_ch
  let F_out : Euc4 → M := (T_map ∘ torusChordMap) ∘ J_out
  obtain ⟨hUout_open, hFout_cd, hFout_bij⟩ := cdx25B2_precomp_regular isOpen_univ hUch_open
    hTch_cd hTch_bij J_out.contDiff.contDiffOn (fun _ _ => by
      rw [ContinuousLinearMap.fderiv]; exact cdx25B2_radScale_bij (by norm_num))
  let K_out : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 2 : ℝ) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hJout_mem (z : Euc4) (hz : z ∈ K_out) :
      torusChordMap (J_out z) ∈ modelPuncturedTorus4D ∧ J_out z ∈ S_ch := by
    have hq_norm : ‖(euc4ToEuc2Prod (J_out z)).1‖ = (1 / 4 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      simp [J_out, cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul]
    have hv_eq : (euc4ToEuc2Prod (J_out z)).2 = (euc4ToEuc2Prod z).2 := by
      simp [J_out, cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨?_, ⟨by linarith [hz.2.1], by rw [hv_eq]; linarith [hz.2.2]⟩⟩
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (J_out z)]
    exact sub24_08A_torusChordMap_mem_puncturedTorus
      (q := (euc4ToEuc2Prod (J_out z)).1) (v := (euc4ToEuc2Prod (J_out z)).2)
      (by rw [hq_norm]; linarith [hz.1]) (by rw [hq_norm]; linarith [hz.2.1])
      (by rw [hv_eq]; exact hz.2.2)
  have hKout_sub : K_out ⊆ U_out := fun z hz => ⟨trivial, (hJout_mem z hz).2, hT_dom (hJout_mem z hz).1⟩
  have hFout_inj : InjOn F_out K_out := fun z hz w hw he => by
    have hch := hT_inj (hJout_mem z hz).1 (hJout_mem w hw).1 he
    have hJ : J_out z = J_out w := by
      have h1 := congrArg torusChordInv hch
      rw [(torusChordInv_torusChordMap (hJout_mem z hz).2.1 (hJout_mem z hz).2.2).2,
        (torusChordInv_torusChordMap (hJout_mem w hw).2.1 (hJout_mem w hw).2.2).2] at h1
      exact h1
    exact (cdx25B2_radScale_bij (by norm_num : (1 / 4 : ℝ) ≠ 0)).1 hJ
  have hAgree (z : Euc4) (hz1 : ‖(euc4ToEuc2Prod z).1‖ = 1) (hzv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
      F_in z = F_out z := by
    obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one hz1 hzv
    change A.F (J_in _) = T_map (torusChordMap (J_out _))
    have h1 : J_in (euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) := by
      unfold J_in; rw [cdx25B2_radAffine_boundary _ _ zero_lt_one]; norm_num
    have h2 : J_out (euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1) := by
      simp [J_out, cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, h2]; exact hSeam q
  have hDisj_glue : Disjoint (F_in '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' K_out) := by
    refine hDisj.mono ?_ ?_
    · rintro _ ⟨z, ⟨hz, hlt⟩, rfl⟩
      have hd := hJin_data z hz
      have hlt' : ‖(euc4ToEuc2Prod z).1‖ < 1 := hlt
      exact ⟨J_in z, ⟨hd.2.1.1, by linarith [hd.2.2, hlt'], hd.2.1.2.2⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨torusChordMap (J_out z), (hJout_mem z hz).1, rfl⟩
  have hSeam_Veff : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_eff := by
    rintro _ ⟨z, ⟨hz1, hzv⟩, rfl⟩
    obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one hz1 hzv
    have hJ : J_out (euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1) := by
      simp [J_out, cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨by change T_map (torusChordMap (J_out _)) ∈ V_out; rw [hJ]; exact hV_seam q, ?_⟩
    rintro ⟨w, ⟨hwM, hwFar⟩, hwEq⟩
    have hq_norm : ‖(1 / 4 : ℝ) • q.1.1.1‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hch_mem : torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ modelPuncturedTorus4D :=
      sub24_08A_torusChordMap_mem_puncturedTorus hq_norm.ge (by linarith) (mem_closedBall_zero_iff.mp q.1.2.2)
    have hch_inv := torusChordInv_torusChordMap (w := euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq_norm]; norm_num)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp q.1.2.2])
    have hw_eq : w = torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) := by
      apply hT_inj hwM hch_mem
      change T_map w = T_map (torusChordMap _)
      rw [hwEq]; change T_map (torusChordMap (J_out _)) = _; rw [hJ]
    rw [hw_eq] at hwFar
    have hwFar' : (3 / 8 : ℝ) ^ 2 ≤
        ‖torusThickInvTheta (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) - torusBaseE0‖ ^ 2 :=
      hwFar
    have hnsq := torusChordInv_fst_norm_sq hch_inv.1
    rw [hch_inv.2, euc4ToEuc2Prod_euc2ProdToEuc4, hq_norm] at hnsq
    linarith
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, _, hKW_sub, hFglue_cd, hFglue_bij,
      hEqIn, hEqOut, hFV, hFB, hFinj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 2) (ρ := 1)
      le_rfl (by norm_num) le_rfl zero_lt_one le_rfl hUout_open hUin_open hVeff_open
      hKin_cpt hKin_sub (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) (fun _ hz => hz)
      hKout_sub hFout_cd hFout_bij hFout_inj hFin_cd hFin_bij hFin_inj hAgree hDisj_glue hSeam_Veff
  -- Step 3: Compose `F_glue ∘ sub24_08A_radMap4D ∘ torusChordInv` on the inner patch & stitch with `T_map`.
  obtain ⟨hRad_cd, hRad_bij, hRad_inj⟩ := sub24_08A_radMap4D_regular
  let S_rad : Set Euc4 := {w : Euc4 | (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod w).1‖}
  have hSrad_open : IsOpen S_rad := isOpen_lt continuous_const euc4FstCLM.continuous.norm
  obtain ⟨hU1_open, hF1_cd, hF1_bij⟩ :=
    cdx25B2_precomp_regular hSrad_open hW_open hFglue_cd hFglue_bij hRad_cd hRad_bij
  let U_ch_small : Set Euc4 := torusChordOpenDom ∩
    {z : Euc4 | ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 3 / 8 ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ < 2}
  have hQ_cont : ContinuousOn (fun z => (euc4ToEuc2Prod (torusChordInv z)).1) torusChordOpenDom :=
    euc4FstCLM.continuous.comp_continuousOn contDiffOn_torusChordInv.continuousOn
  have hV_cont : ContinuousOn (fun z => (euc4ToEuc2Prod (torusChordInv z)).2) torusChordOpenDom :=
    euc4SndCLM.continuous.comp_continuousOn contDiffOn_torusChordInv.continuousOn
  have hUch_small_open : IsOpen U_ch_small := by
    have h1 := (hQ_cont.norm).isOpen_inter_preimage isOpen_torusChordOpenDom isOpen_Iio (t := Iio (3 / 8 : ℝ))
    have h2 := (hV_cont.norm).isOpen_inter_preimage isOpen_torusChordOpenDom isOpen_Iio (t := Iio (2 : ℝ))
    convert h1.inter h2 using 1; ext z; simp [U_ch_small]; tauto
  let U_patch : Set Euc4 := U_ch_small ∩ torusChordInv ⁻¹' (S_rad ∩ sub24_08A_radMap4D ⁻¹' W)
  obtain ⟨hUpatch_open, hPatch_cd, hPatch_bij⟩ :=
    cdx25B2_precomp_regular hUch_small_open hU1_open hF1_cd hF1_bij
      (contDiffOn_torusChordInv.mono inter_subset_left)
      (fun z hz => torusChordInv_bijective_fderiv hz.1 (hz.2.1.trans (by norm_num)) hz.2.2)
  let U_outer : Set Euc4 := U_T ∩ (torusThickOpenDom ∩
    {z : Euc4 | (11 / 32 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2})
  have hUouter_open : IsOpen U_outer :=
    hUT_open.inter (hDistCont.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)
  let U_T' : Set Euc4 := U_patch ∪ U_outer
  have hUT'_open : IsOpen U_T' := hUpatch_open.union hUouter_open
  let torusF' : Euc4 → M := fun z =>
    if z ∈ U_patch then F_glue (sub24_08A_radMap4D (torusChordInv z)) else T_map z
  -- Overlap identity: on `U_patch ∩ U_outer`, `F_glue ∘ radMap4D ∘ chordInv = T_map`!
  have hOverlap (z : Euc4) (hzP : z ∈ U_patch) (hzO : z ∈ U_outer) :
      F_glue (sub24_08A_radMap4D (torusChordInv z)) = T_map z := by
    have hq_sq := torusChordInv_fst_norm_sq hzP.1.1
    have hq_gt : 11 / 32 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by
      have hgt : (11 / 32 : ℝ) ^ 2 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ^ 2 := by rw [hq_sq]; exact hzO.2.2
      nlinarith [norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).1]
    have hrad_eq : sub24_08A_radMap4D (torusChordInv z) =
        euc2ProdToEuc4 ((4 : ℝ) • (euc4ToEuc2Prod (torusChordInv z)).1, (euc4ToEuc2Prod (torusChordInv z)).2) := by
      have hq0 : 0 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by linarith
      simp only [sub24_08A_radMap4D, sub24_08A_radMap2D]
      rw [sub24_08A_psi_eq_high hq_gt.le, mul_div_cancel_right₀ _ hq0.ne']
    have hnorm_ge : 1 + (1 / 2 : ℝ) / 2 ≤ ‖(euc4ToEuc2Prod (sub24_08A_radMap4D (torusChordInv z))).1‖ := by
      rw [hrad_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    rw [hEqOut _ hzP.2.2 hnorm_ge, hrad_eq]
    change T_map (torusChordMap (J_out _)) = T_map z
    have hJ : J_out (euc2ProdToEuc4 ((4 : ℝ) • (euc4ToEuc2Prod (torusChordInv z)).1,
        (euc4ToEuc2Prod (torusChordInv z)).2)) = torusChordInv z := by
      simp only [J_out, cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
      rw [show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hJ, torusChordMap_torusChordInv hzP.1.1]
  have hTor_eq_patch (z : Euc4) (hz : z ∈ U_patch) :
      torusF' z = F_glue (sub24_08A_radMap4D (torusChordInv z)) := by
    dsimp only [torusF']; simp [hz]
  have hTor_eq_not_patch (z : Euc4) (hz : z ∉ U_patch) : torusF' z = T_map z := by
    dsimp only [torusF']; simp [hz]
  have hTor_eq_outer (z : Euc4) (hz : z ∈ U_outer) : torusF' z = T_map z := by
    dsimp only [torusF']; split_ifs with hp
    · exact hOverlap z hp hz
    · rfl
  -- Helper: any `z ∈ modelPuncturedTorus4D` with `dist² < (3/8)²` lies in `U_patch`, and `radMap4D (chordInv z) ∈ K_in ∪ K_out`.
  have hMem_patch_data (z : Euc4) (hzM : z ∈ modelPuncturedTorus4D)
      (hdist : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2) :
      z ∈ U_patch ∧ sub24_08A_radMap4D (torusChordInv z) ∈ K_in ∪ K_out ∧
      1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 3 / 8 ∧
      ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ ≤ 1 := by
    rcases hzM with ⟨⟨⟨θ, φ⟩, v⟩, ⟨h2d, _⟩, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv := mem_closedBall_zero_iff.mp v.2
    have hopen := torusThickMap_mem_openDom hθ hφ hv
    obtain ⟨k1, k2, k3⟩ := torusThickInv_leftInverse hθ hφ hv
    have hcd : torusThickMap θ.1 φ.1 v.1 ∈ torusChordOpenDom :=
      mem_torusChordOpenDom_of_dist_sq_lt_one hopen (hdist.trans (by norm_num))
    have hqsq := torusChordInv_fst_norm_sq hcd
    have hq_lo : 1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ := by
      have hge : (1 / 16 : ℝ) ≤ ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ ^ 2 := by
        rw [hqsq, k1, k2]; exact h2d
      nlinarith [norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1]
    have hq_hi : ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ < 3 / 8 := by
      have hlt : ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ ^ 2 < (3 / 8 : ℝ) ^ 2 := by
        rw [hqsq]; exact hdist
      nlinarith [norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1]
    have hv_le : ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).2‖ ≤ 1 := by
      simp only [torusChordInv, euc4ToEuc2Prod_euc2ProdToEuc4, k3]; exact hv
    have hrad_norm : ‖(euc4ToEuc2Prod (sub24_08A_radMap4D (torusChordInv (torusThickMap θ.1 φ.1 v.1)))).1‖ =
        sub24_08A_psi ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ := by
      simp only [sub24_08A_radMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact sub24_08A_radMap2D_norm (by linarith)
    have hpsi_lo : 1 / 2 ≤ sub24_08A_psi ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ := by
      have h14 : sub24_08A_psi (1 / 4) = 1 / 2 := by rw [sub24_08A_psi_eq_low (by norm_num)]; norm_num
      rw [← h14]; exact sub24_08A_psi_strictMono.monotone hq_lo
    have hpsi_hi : sub24_08A_psi ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ < 3 / 2 := by
      have h38 : sub24_08A_psi (3 / 8) = 3 / 2 := by rw [sub24_08A_psi_eq_high (by norm_num)]; norm_num
      rw [← h38]; exact sub24_08A_psi_strictMono hq_hi
    have hrad_v : ‖(euc4ToEuc2Prod (sub24_08A_radMap4D (torusChordInv (torusThickMap θ.1 φ.1 v.1)))).2‖ ≤ 1 := by
      simpa [sub24_08A_radMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hv_le
    have hmemK : sub24_08A_radMap4D (torusChordInv (torusThickMap θ.1 φ.1 v.1)) ∈ K_in ∪ K_out := by
      by_cases h1 : sub24_08A_psi ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ ≤ 1
      · exact Or.inl ⟨by linarith [hrad_norm], by linarith [hrad_norm], hrad_v⟩
      · exact Or.inr ⟨by linarith [hrad_norm], by linarith [hrad_norm], hrad_v⟩
    refine ⟨⟨⟨hcd, hq_hi, by linarith⟩, show (1 / 8 : ℝ) < _ by linarith, hKW_sub hmemK⟩,
      hmemK, hq_lo, hq_hi, hv_le⟩
  have hMod_sub : modelPuncturedTorus4D ⊆ U_T' := fun z hzM => by
    by_cases hdist : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2
    · exact Or.inl (hMem_patch_data z hzM hdist).1
    · exact Or.inr ⟨hT_dom hzM, modelPuncturedTorus4D_subset_openDom hzM, by
        change (11 / 32 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2
        have hge : (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := le_of_not_gt hdist
        linarith⟩
  have hTor'_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusF' U_T' := fun z hz => by
    rcases hz with hzP | hzO
    · exact ((hPatch_cd.contMDiffAt (hUpatch_open.mem_nhds hzP)).congr_of_eventuallyEq
        (Filter.Eventually.mono (hUpatch_open.mem_nhds hzP) hTor_eq_patch)).contMDiffWithinAt
    · exact ((hT_cd.contMDiffAt (hUT_open.mem_nhds hzO.1)).congr_of_eventuallyEq
        (Filter.Eventually.mono (hUouter_open.mem_nhds hzO) hTor_eq_outer)).contMDiffWithinAt
  have hTor'_bij : ∀ z ∈ U_T', Function.Bijective (fderiv ℝ (chartAt Euc4 (torusF' z) ∘ torusF') z) := fun z hz => by
    rcases hz with hzP | hzO
    · have hev : (chartAt Euc4 (torusF' z) ∘ torusF') =ᶠ[𝓝 z]
          (chartAt Euc4 (F_glue (sub24_08A_radMap4D (torusChordInv z))) ∘
            ((F_glue ∘ sub24_08A_radMap4D) ∘ torusChordInv)) := by
        filter_upwards [hUpatch_open.mem_nhds hzP] with x hx
        simp only [Function.comp_apply, hTor_eq_patch x hx, hTor_eq_patch z hzP]
      rw [hev.fderiv_eq]; exact hPatch_bij z hzP
    · have hev : (chartAt Euc4 (torusF' z) ∘ torusF') =ᶠ[𝓝 z] (chartAt Euc4 (T_map z) ∘ T_map) := by
        filter_upwards [hUouter_open.mem_nhds hzO] with x hx
        simp only [Function.comp_apply, hTor_eq_outer x hx, hTor_eq_outer z hzO]
      rw [hev.fderiv_eq]; exact hT_bij z hzO.1
  -- Global injectivity on `modelPuncturedTorus4D`!
  have hCross_disj (z₁ z₂ : Euc4) (hz₁M : z₁ ∈ modelPuncturedTorus4D) (hz₁P : z₁ ∈ U_patch)
      (hz₂M : z₂ ∈ modelPuncturedTorus4D) (hz₂nP : z₂ ∉ U_patch) :
      torusF' z₁ ≠ torusF' z₂ := by
    have hz₂Far : z₂ ∈ K_far_dom := ⟨hz₂M, by
      change (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z₂ - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z₂ - torusBaseE0‖ ^ 2
      by_contra! hlt; exact hz₂nP (hMem_patch_data z₂ hz₂M hlt).1⟩
    have h1_dist : ‖torusThickInvTheta z₁ - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z₁ - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2 := by
      rw [← torusChordInv_fst_norm_sq hz₁P.1.1]
      nlinarith [hz₁P.1.2.1, norm_nonneg (euc4ToEuc2Prod (torusChordInv z₁)).1]
    obtain ⟨_, hw₁K, hq1_lo, hq1_hi, hv1_le⟩ := hMem_patch_data z₁ hz₁M h1_dist
    set w₁ := sub24_08A_radMap4D (torusChordInv z₁)
    have hw₁_norm : ‖(euc4ToEuc2Prod w₁).1‖ = sub24_08A_psi ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ := by
      simp only [w₁, sub24_08A_radMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact sub24_08A_radMap2D_norm (by linarith)
    have hw₁_lt32 : ‖(euc4ToEuc2Prod w₁).1‖ < 3 / 2 := by
      rw [hw₁_norm]
      have h38 : sub24_08A_psi (3 / 8) = 3 / 2 := by rw [sub24_08A_psi_eq_high (by norm_num)]; norm_num
      rw [← h38]; exact sub24_08A_psi_strictMono hq1_hi
    have hw₁_v : ‖(euc4ToEuc2Prod w₁).2‖ ≤ 1 := by
      simpa [w₁, sub24_08A_radMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hv1_le
    intro hEq
    rw [hTor_eq_patch z₁ hz₁P, hTor_eq_not_patch z₂ hz₂nP] at hEq
    by_cases hle1 : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1
    · by_cases hleδ : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1 - δ
      · rw [hEqIn w₁ (hKW_sub hw₁K) hleδ] at hEq
        have hKin1 : w₁ ∈ K_in := hw₁K.elim id fun h => ⟨by linarith [h.1], hle1, h.2.2⟩
        have hmemA : F_in w₁ ∈ A.F '' cdx25B_openAnnulus := by
          have hd := hJin_data w₁ hKin1
          exact ⟨J_in w₁, ⟨hd.2.1.1, by linarith [hd.2.2, hδ0], hd.2.1.2.2⟩, rfl⟩
        exact Set.disjoint_left.mp hDisj hmemA ⟨z₂, hz₂M, hEq.symm⟩
      · have hV : F_glue w₁ ∈ V_eff := hFV w₁ (le_of_not_ge hleδ) hle1 hw₁_v
        exact hV.2 ⟨z₂, hz₂Far, hEq.symm⟩
    · have hge1 : 1 ≤ ‖(euc4ToEuc2Prod w₁).1‖ := le_of_not_ge hle1
      obtain ⟨w₂, hw₂K, hw₂Eq⟩ := hFB w₁ hge1 (by linarith) hw₁_v
      have h2_mem : torusChordMap (J_out w₂) ∈ modelPuncturedTorus4D := (hJout_mem w₂ hw₂K).1
      have h2_inv := torusChordInv_torusChordMap (hJout_mem w₂ hw₂K).2.1 (hJout_mem w₂ hw₂K).2.2
      by_cases hw₂_lt : ‖(euc4ToEuc2Prod w₂).1‖ < 3 / 2
      · have hz₂_eq : z₂ = torusChordMap (J_out w₂) := hT_inj hz₂M h2_mem (hEq.symm.trans hw₂Eq.symm)
        have hnsq := torusChordInv_fst_norm_sq h2_inv.1
        rw [h2_inv.2] at hnsq
        have hnormJ : ‖(euc4ToEuc2Prod (J_out w₂)).1‖ = (1 / 4 : ℝ) * ‖(euc4ToEuc2Prod w₂).1‖ := by
          simp [J_out, cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul]
        rw [hnormJ] at hnsq
        rw [hz₂_eq] at hz₂Far
        have hlt38 : ((1 / 4 : ℝ) * ‖(euc4ToEuc2Prod w₂).1‖) ^ 2 < (3 / 8 : ℝ) ^ 2 := by
          nlinarith [norm_nonneg (euc4ToEuc2Prod w₂).1]
        have hfar : (3 / 8 : ℝ) ^ 2 ≤
            ‖torusThickInvTheta (torusChordMap (J_out w₂)) - torusBaseE0‖ ^ 2 +
              ‖torusThickInvPhi (torusChordMap (J_out w₂)) - torusBaseE0‖ ^ 2 := hz₂Far.2
        linarith
      · have hw₂_ge : 1 + (1 / 2 : ℝ) / 2 ≤ ‖(euc4ToEuc2Prod w₂).1‖ := by linarith
        have hF2 : F_glue w₂ = F_out w₂ := hEqOut w₂ (hKW_sub (Or.inr hw₂K)) hw₂_ge
        have hw12 : w₁ = w₂ := hFinj hw₁K (Or.inr hw₂K) (hw₂Eq.symm.trans hF2.symm)
        rw [hw12] at hw₁_lt32; exact hw₂_lt hw₁_lt32
  have hTor'_inj : Set.InjOn torusF' modelPuncturedTorus4D := fun z₁ hz₁ z₂ hz₂ hEq => by
    by_cases h1 : z₁ ∈ U_patch <;> by_cases h2 : z₂ ∈ U_patch
    · rw [hTor_eq_patch z₁ h1, hTor_eq_patch z₂ h2] at hEq
      have hd1 : ‖torusThickInvTheta z₁ - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z₁ - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2 := by
        rw [← torusChordInv_fst_norm_sq h1.1.1]; nlinarith [h1.1.2.1, norm_nonneg (euc4ToEuc2Prod (torusChordInv z₁)).1]
      have hd2 : ‖torusThickInvTheta z₂ - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z₂ - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2 := by
        rw [← torusChordInv_fst_norm_sq h2.1.1]; nlinarith [h2.1.2.1, norm_nonneg (euc4ToEuc2Prod (torusChordInv z₂)).1]
      have hwEq := hFinj (hMem_patch_data z₁ hz₁ hd1).2.1 (hMem_patch_data z₂ hz₂ hd2).2.1 hEq
      have hchEq := hRad_inj h1.2.1 h2.2.1 hwEq
      rw [← torusChordMap_torusChordInv h1.1.1, ← torusChordMap_torusChordInv h2.1.1, hchEq]
    · exact False.elim (hCross_disj z₁ z₂ hz₁ h1 hz₂ h2 hEq)
    · exact False.elim (hCross_disj z₂ z₁ hz₂ h2 hz₁ h1 hEq.symm)
    · rw [hTor_eq_not_patch z₁ h1, hTor_eq_not_patch z₂ h2] at hEq; exact hT_inj hz₁ hz₂ hEq
  -- Exact collar agreement on `1/4 ≤ ‖q‖ ≤ 9/32`: `torusF' (torusChordMap (q, v)) = A.F (4 • q, v)`!
  have hCollar_eq (q v : Euc 2) (hq_lo : 1 / 4 ≤ ‖q‖) (hq_hi : ‖q‖ ≤ 9 / 32) (hv : ‖v‖ ≤ 1) :
      torusF' (torusChordMap (euc2ProdToEuc4 (q, v))) = A.F (euc2ProdToEuc4 ((4 : ℝ) • q, v)) := by
    have hzM := sub24_08A_torusChordMap_mem_puncturedTorus hq_lo (hq_hi.trans (by norm_num)) hv
    have hinv := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖q‖ < 2))
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖v‖ < 2))
    have hdist : ‖torusThickInvTheta (torusChordMap (euc2ProdToEuc4 (q, v))) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusChordMap (euc2ProdToEuc4 (q, v))) - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2 := by
      rw [← torusChordInv_fst_norm_sq hinv.1, hinv.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      nlinarith [norm_nonneg q]
    have hzP := (hMem_patch_data _ hzM hdist).1
    rw [hTor_eq_patch _ hzP, hinv.2]
    have hq0 : 0 < ‖q‖ := by linarith
    have hrad_norm : ‖(euc4ToEuc2Prod (sub24_08A_radMap4D (euc2ProdToEuc4 (q, v)))).1‖ = 4 * ‖q‖ - 1 / 2 := by
      simp only [sub24_08A_radMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [sub24_08A_radMap2D_norm (by linarith), sub24_08A_psi_eq_low hq_hi]
    have hleδ : ‖(euc4ToEuc2Prod (sub24_08A_radMap4D (euc2ProdToEuc4 (q, v)))).1‖ ≤ 1 - δ := by
      rw [hrad_norm]; linarith
    rw [hEqIn _ (by simpa [hinv.2] using hzP.2.2) hleδ]
    change A.F (J_in (sub24_08A_radMap4D (euc2ProdToEuc4 (q, v)))) = _
    congr 1
    have hrad_val : sub24_08A_radMap4D (euc2ProdToEuc4 (q, v)) =
        euc2ProdToEuc4 (((4 * ‖q‖ - 1 / 2) / ‖q‖) • q, v) := by
      simp only [sub24_08A_radMap4D, sub24_08A_radMap2D, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [sub24_08A_psi_eq_low hq_hi]
    rw [hrad_val]
    have hpos_r : 0 < 4 * ‖q‖ - 1 / 2 := by linarith
    have hnr : ‖((4 * ‖q‖ - 1 / 2) / ‖q‖) • q‖ = 4 * ‖q‖ - 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le hq0.le), div_mul_cancel₀ _ hq0.ne']
    simp only [J_in, cdx25B2_radAffine, Function.comp_apply, cdx25B2_radScale_eq, collarLinMap,
      euc4ToEuc2Prod_euc2ProdToEuc4, hnr, smul_smul]
    congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
    congr 1
    set r : ℝ := 4 * ‖q‖ - 1 / 2
    have hr : r ≠ 0 := hpos_r.ne'
    field_simp [hq0.ne', hr]
    dsimp only [r]; ring
  -- Basis A & B invariance!
  have hBasis_eq (p : attachingRegion) :
      torusF' (torusBasisAMap p) = T_map (torusBasisAMap p) ∧
      torusF' (torusBasisBMap p) = T_map (torusBasisBMap p) := by
    constructor
    · apply hTor_eq_not_patch; intro hp
      have hsq := torusChordInv_fst_norm_sq hp.1.1
      have hlt : ‖(euc4ToEuc2Prod (torusChordInv (torusBasisAMap p))).1‖ ^ 2 < (3 / 8 : ℝ) ^ 2 := by
        nlinarith [hp.1.2.1, norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusBasisAMap p))).1]
      linarith [sub24_08A_basisA_far p]
    · apply hTor_eq_not_patch; intro hp
      have hsq := torusChordInv_fst_norm_sq hp.1.1
      have hlt : ‖(euc4ToEuc2Prod (torusChordInv (torusBasisBMap p))).1‖ ^ 2 < (3 / 8 : ℝ) ^ 2 := by
        nlinarith [hp.1.2.1, norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusBasisBMap p))).1]
      linarith [sub24_08A_basisB_far p]
  -- Image containment (both full and open-puncture)!
  have hImg_sub : torusF' '' modelPuncturedTorus4D ⊆
      A.F '' cdx25B_annulus ∪ V_out ∪ T_map '' modelPuncturedTorus4D := by
    rintro _ ⟨z, hzM, rfl⟩
    by_cases hzP : z ∈ U_patch
    · rw [hTor_eq_patch z hzP]
      have hdist : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2 := by
        rw [← torusChordInv_fst_norm_sq hzP.1.1]
        nlinarith [hzP.1.2.1, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).1]
      obtain ⟨_, hwK, _, _, hv_le⟩ := hMem_patch_data z hzM hdist
      set w := sub24_08A_radMap4D (torusChordInv z)
      have hw_v : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
        simpa [w, sub24_08A_radMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hv_le
      by_cases hle1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · by_cases hleδ : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
        · left; left; rw [hEqIn w (hKW_sub hwK) hleδ]
          have hKin : w ∈ K_in := hwK.elim id fun h => ⟨by linarith [h.1], hle1, h.2.2⟩
          exact ⟨J_in w, (hJin_data w hKin).2.1, rfl⟩
        · exact Or.inl (Or.inr (hFV w (le_of_not_ge hleδ) hle1 hw_v).1)
      · right
        have hKout_w : w ∈ K_out := hwK.elim (fun h => absurd h.2.1 hle1) id
        obtain ⟨w', hw'K, hw'Eq⟩ := hFB w hKout_w.1 hKout_w.2.1 hw_v
        exact ⟨torusChordMap (J_out w'), (hJout_mem w' hw'K).1, hw'Eq⟩
    · rw [hTor_eq_not_patch z hzP]; exact Or.inr ⟨z, hzM, rfl⟩
  have hImg_open : torusF' '' (modelPuncturedTorus4D \
        torusChordMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆
      A.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out ∪ T_map '' modelPuncturedTorus4D := by
    rintro _ ⟨z, ⟨hzM, hzNot⟩, rfl⟩
    by_cases hzP : z ∈ U_patch
    · rw [hTor_eq_patch z hzP]
      have hdist : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (3 / 8 : ℝ) ^ 2 := by
        rw [← torusChordInv_fst_norm_sq hzP.1.1]
        nlinarith [hzP.1.2.1, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).1]
      obtain ⟨_, hwK, hq_lo, _, hv_le⟩ := hMem_patch_data z hzM hdist
      have hq_gt : 1 / 4 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := lt_of_le_of_ne hq_lo fun hEq => hzNot
        ⟨torusChordInv z, ⟨hEq.symm, hv_le⟩, torusChordMap_torusChordInv hzP.1.1⟩
      set w := sub24_08A_radMap4D (torusChordInv z)
      have hw_norm : ‖(euc4ToEuc2Prod w).1‖ = sub24_08A_psi ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by
        simp only [w, sub24_08A_radMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact sub24_08A_radMap2D_norm (by linarith)
      have hw_gt_half : 1 / 2 < ‖(euc4ToEuc2Prod w).1‖ := by
        rw [hw_norm]
        have h14 : sub24_08A_psi (1 / 4) = 1 / 2 := by rw [sub24_08A_psi_eq_low (by norm_num)]; norm_num
        rw [← h14]; exact sub24_08A_psi_strictMono hq_gt
      have hw_v : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
        simpa [w, sub24_08A_radMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hv_le
      by_cases hle1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · by_cases hleδ : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
        · left; left; rw [hEqIn w (hKW_sub hwK) hleδ]
          have hKin : w ∈ K_in := hwK.elim id fun h => ⟨by linarith [h.1], hle1, h.2.2⟩
          have hd := hJin_data w hKin
          exact ⟨J_in w, ⟨hd.2.1, by linarith [hd.2.2, hw_gt_half]⟩, rfl⟩
        · exact Or.inl (Or.inr (hFV w (le_of_not_ge hleδ) hle1 hw_v).1)
      · right
        have hKout_w : w ∈ K_out := hwK.elim (fun h => absurd h.2.1 hle1) id
        obtain ⟨w', hw'K, hw'Eq⟩ := hFB w hKout_w.1 hKout_w.2.1 hw_v
        exact ⟨torusChordMap (J_out w'), (hJout_mem w' hw'K).1, hw'Eq⟩
    · rw [hTor_eq_not_patch z hzP]; exact Or.inr ⟨z, hzM, rfl⟩
  refine ⟨torusF', U_T', hUT'_open, hMod_sub, hTor'_cd, hTor'_bij, hTor'_inj,
    hCollar_eq, ?_, hBasis_eq, hImg_sub, hImg_open⟩
  intro p
  have hp1 : ‖(1 / 4 : ℝ) • p.1.1.1‖ = 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp p.2, mul_one]
  have hseam_eq : torusThickMap (swarmNeckSeamParam true ⟨p.1.1.1, p.2⟩).1.1.1
      (swarmNeckSeamParam true ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 =
      torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • p.1.1.1, p.1.2.1)) := by
    have ht : tgReflX2D true p.1.1.1 = p.1.1.1 := by ext i; fin_cases i <;> simp [tgReflX2D]
    change torusThickMap (chordS1 (((1 / 4 : ℝ) • tgReflX2D true p.1.1.1) 0))
      (chordS1 (((1 / 4 : ℝ) • tgReflX2D true p.1.1.1) 1)) p.1.2.1 =
      torusThickMap (chordS1 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((1 / 4 : ℝ) • p.1.1.1, p.1.2.1))).1 0))
        (chordS1 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((1 / 4 : ℝ) • p.1.1.1, p.1.2.1))).1 1))
        (euc4ToEuc2Prod (euc2ProdToEuc4 ((1 / 4 : ℝ) • p.1.1.1, p.1.2.1))).2
    rw [ht, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hseam_eq, hCollar_eq ((1 / 4 : ℝ) • p.1.1.1) p.1.2.1 hp1.ge (by linarith)
    (mem_closedBall_zero_iff.mp p.1.2.2), smul_smul]
  norm_num; rfl

end AbsorbAnnulusIntoTorus

/-! ## Section 3: Base-Puncture Seam Smoothing (`sub24_08A_smooth_base_puncture_seam`) -/

section SmoothBasePunctureSeam

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Base-Puncture ↔ `Cdx25B2RegularAnnulus` Seam Smoothing (`sub24_08A_smooth_base_puncture_seam`)**:
Given a base map `(F, UF)` around a puncture `(u, δ)` (`0 < δ`) with a collar margin `ε ∈ (0, 1/2]`
and `A : Cdx25B2RegularAnnulus M` matching `F` pointwise on the puncture rim
`A.F (handleToEuc4 q.1) = F (u + δ • q.1.1.1, q.1.2.1)` with `A.F '' {1 < ‖w‖ ≤ 3/2, ‖v‖ ≤ 1}`
disjoint from `F '' {δ ≤ ‖x - u‖ ≤ (1 + ε) * δ, ‖v‖ ≤ 1}`, produces:
- an open set `W ⊇ {1/2 ≤ ‖s‖ ≤ 1 + ε, ‖v‖ ≤ 1}` and smooth regular map `G : Euc4 → M` on `W`
  agreeing identically with `F (u + δ • s, v)` on `{1 + ε/2 ≤ ‖s‖ ≤ 1 + ε}`,
- a smoothed `A' : Cdx25B2RegularAnnulus M` with the EXACT SAME outer rim
  `A'.F ((3/2) • θ, v) = A.F ((3/2) • θ, v)` and matching `G` across `‖s‖ = 1`
  (`A'.F (w, v) = G (revRad w, v)` for ALL `w ∈ cdx25B_annulus`) — so `hseam_open` across the base
  puncture holds automatically by `isOpen_image_of_contMDiffOn_bijective_fderiv`! -/
theorem sub24_08A_smooth_base_puncture_seam
    {F : Euc4 → M} {UF : Set Euc4}
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (u : Euc 2) {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hCol_sub : {z : Euc4 | δ ≤ ‖(euc4ToEuc2Prod z).1 - u‖ ∧
      ‖(euc4ToEuc2Prod z).1 - u‖ ≤ (1 + ε) * δ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ UF)
    (hCol_inj : Set.InjOn F {z : Euc4 | δ ≤ ‖(euc4ToEuc2Prod z).1 - u‖ ∧
      ‖(euc4ToEuc2Prod z).1 - u‖ ≤ (1 + ε) * δ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (A : Cdx25B2RegularAnnulus M)
    (hRim : ∀ q : attachingRegion,
      A.F (handleToEuc4 q.1) = F (euc2ProdToEuc4 (u + δ • q.1.1.1, q.1.2.1)))
    (hDisj : Disjoint (A.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
      (F '' {z : Euc4 | δ ≤ ‖(euc4ToEuc2Prod z).1 - u‖ ∧
        ‖(euc4ToEuc2Prod z).1 - u‖ ≤ (1 + ε) * δ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    {V_in : Set M} (hVin_open : IsOpen V_in)
    (hVin_rim : ∀ q : attachingRegion, F (euc2ProdToEuc4 (u + δ • q.1.1.1, q.1.2.1)) ∈ V_in) :
    ∃ (W : Set Euc4) (G : Euc4 → M) (A' : Cdx25B2RegularAnnulus M),
      IsOpen W ∧
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z)) ∧
      Set.InjOn G {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
      (∀ z ∈ W, 1 + ε / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ →
        G z = F (euc2ProdToEuc4 (u + δ • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) ∧
      (∀ z ∈ cdx25B_annulus, A'.F z = G (sub24_08A_revRad4D z)) ∧
      (∀ q : attachingRegion, A'.F (handleToEuc4 q.1) = G (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        A'.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      (∀ z, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        G z ∈ F '' {w : Euc4 | δ ≤ ‖(euc4ToEuc2Prod w).1 - u‖ ∧
          ‖(euc4ToEuc2Prod w).1 - u‖ ≤ (1 + ε) * δ ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) ∧
      A'.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus ∪ V_in ∧
      A'.F '' cdx25B_openAnnulus ⊆ A.F '' cdx25B_openAnnulus ∪ V_in := by
  classical
  -- Affine shift `aff (s, v) = (u + δ • s, v)` for `F_out = F ∘ aff`.
  let aff : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (u + δ • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have haff_eq : aff = fun z => euc2ProdToEuc4 (u, 0) + cdx25B2_radScale δ z := by
    funext z
    dsimp only [aff]
    rw [cdx25B2_radScale_eq]
    change euc2ProdToEuc4CLM (u + δ • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
      euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (δ • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    rw [← map_add]
    simp [Prod.mk_add_mk]
  have haff_cd : ContDiffOn ℝ ∞ aff Set.univ := by
    rw [haff_eq]; exact (contDiff_const.add (cdx25B2_radScale δ).contDiff).contDiffOn
  have haff_bij (z : Euc4) : Function.Bijective (fderiv ℝ aff z) := by
    rw [haff_eq]
    have hfd : HasFDerivAt (fun x => euc2ProdToEuc4 (u, 0) + cdx25B2_radScale δ x)
        (0 + cdx25B2_radScale δ) z :=
      (hasFDerivAt_const (euc2ProdToEuc4 (u, 0)) z).add (cdx25B2_radScale δ).hasFDerivAt
    rw [zero_add] at hfd
    rw [hfd.fderiv]; exact cdx25B2_radScale_bij hδ0.ne'
  have haff_inj : Function.Injective aff := fun z₁ z₂ h => by
    rw [haff_eq] at h
    exact (cdx25B2_radScale_bij hδ0.ne').1 (add_left_cancel h)
  let U_out := Set.univ ∩ aff ⁻¹' UF
  let F_out := F ∘ aff
  obtain ⟨hUout_open, hFout_cd, hFout_bij⟩ :=
    cdx25B2_precomp_regular isOpen_univ hUF_open hF_cd hF_bij haff_cd (fun z _ => haff_bij z)
  let K_out : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let K_col : Set Euc4 := {z : Euc4 | δ ≤ ‖(euc4ToEuc2Prod z).1 - u‖ ∧
    ‖(euc4ToEuc2Prod z).1 - u‖ ≤ (1 + ε) * δ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have haff_mem (z : Euc4) (hz : z ∈ K_out) : aff z ∈ K_col := by
    refine ⟨?_, ?_, by simpa [aff, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.2.2⟩
    · simp only [aff, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ0.le]; nlinarith [hz.1]
    · simp only [aff, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ0.le]; nlinarith [hz.2.1]
  have hKout_sub : K_out ⊆ U_out := fun z hz => ⟨trivial, hCol_sub (haff_mem z hz)⟩
  have hFout_inj : InjOn F_out K_out := fun z hz w hw h =>
    haff_inj (hCol_inj (haff_mem z hz) (haff_mem w hw) h)
  -- `F_in = A.F ∘ revRad4D` on `K_in = [1/2, 1] × ClosedD2`.
  obtain ⟨hD_open, hRev_cd, hRev_bij, hRev_inj⟩ := sub24_08A_revRad4D_regular
  let D_rev : Set Euc4 := {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 2}
  let U_in := D_rev ∩ sub24_08A_revRad4D ⁻¹' A.U
  let K_in := cdx25B2_annBand (1 / 2) 1
  let F_in := A.F ∘ sub24_08A_revRad4D
  obtain ⟨hUin_open, hFin_cd, hFin_bij⟩ :=
    cdx25B2_precomp_regular hD_open A.hU A.hcd A.hbij hRev_cd hRev_bij
  have hRev_data (z : Euc4) (hz : z ∈ K_in) :
      z ∈ D_rev ∧ sub24_08A_revRad4D z ∈ cdx25B_annulus ∧
        ‖(euc4ToEuc2Prod (sub24_08A_revRad4D z)).1‖ = 2 - ‖(euc4ToEuc2Prod z).1‖ := by
    have hDz : z ∈ D_rev := ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
    have hn := sub24_08A_revRad4D_norm hDz.1 hDz.2
    exact ⟨hDz, ⟨by linarith [hz.2.1], by linarith [hz.1],
      by simpa [sub24_08A_revRad4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.2.2⟩, hn⟩
  have hKin_sub : K_in ⊆ U_in := fun z hz => ⟨(hRev_data z hz).1, A.hSub (hRev_data z hz).2.1⟩
  have hFin_inj : InjOn F_in K_in := fun z hz w hw h =>
    hRev_inj (hRev_data z hz).1 (hRev_data w hw).1 (A.hinj (hRev_data z hz).2.1 (hRev_data w hw).2.1 h)
  have hKin_cpt : IsCompact K_in := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
      ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    have hs := sub24_08A_norm_sq_euc4 z
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
      hz.2.1, hz.2.2]
  have hAgree (z : Euc4) (hz1 : ‖(euc4ToEuc2Prod z).1‖ = 1) (hzv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
      F_in z = F_out z := by
    obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one hz1 hzv
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hrev1 : sub24_08A_revRad4D (euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1)) = handleToEuc4 q.1 := by
      simp only [sub24_08A_revRad4D, one_smul, euc4ToEuc2Prod_euc2ProdToEuc4, hq1, handleToEuc4]
      norm_num
    change A.F (sub24_08A_revRad4D _) = F (aff _)
    rw [hrev1, hRim q]
    simp [aff, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hDisj_glue : Disjoint (F_in '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1})) (F_out '' K_out) := by
    refine hDisj.mono ?_ ?_
    · rintro _ ⟨z, ⟨hz, hlt⟩, rfl⟩
      have hd := hRev_data z hz
      have hlt' : ‖(euc4ToEuc2Prod z).1‖ < 1 := hlt
      exact ⟨sub24_08A_revRad4D z, ⟨hd.2.1, by linarith [hd.2.2, hlt']⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨aff z, haff_mem z hz, rfl⟩
  have hSeam_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_in := by
    rintro _ ⟨z, ⟨hz1, hzv⟩, rfl⟩
    obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one hz1 hzv
    simpa [F_out, aff, euc4ToEuc2Prod_euc2ProdToEuc4] using hVin_rim q
  obtain ⟨δ_g, W, G, hδg0, hδg8, hW_open, _, hKW_sub, hG_cd, hG_bij,
      hEqIn, hEqOut, hGV, hGB, hGinj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := ε) (ρ := 1)
      le_rfl hε0 hε_le zero_lt_one le_rfl hUout_open hUin_open hVin_open
      hKin_cpt hKin_sub (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) (fun _ hz => hz)
      hKout_sub hFout_cd hFout_bij hFout_inj hFin_cd hFin_bij hFin_inj hAgree hDisj_glue hSeam_V
  -- Package `A' := G ∘ revRad4D` on `D_rev ∩ revRad4D ⁻¹' W`!
  obtain ⟨hU'_open, hA'_cd, hA'_bij⟩ :=
    cdx25B2_precomp_regular hD_open hW_open hG_cd hG_bij hRev_cd hRev_bij
  have hAnn_rev (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      z ∈ D_rev ∧ sub24_08A_revRad4D z ∈ K_in ∧
        ‖(euc4ToEuc2Prod (sub24_08A_revRad4D z)).1‖ = 2 - ‖(euc4ToEuc2Prod z).1‖ := by
    have hDz : z ∈ D_rev := ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
    have hn := sub24_08A_revRad4D_norm hDz.1 hDz.2
    exact ⟨hDz, ⟨by linarith [hz.2.1], by linarith [hz.1],
      by simpa [sub24_08A_revRad4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.2.2⟩, hn⟩
  let A' : Cdx25B2RegularAnnulus M :=
    { U := D_rev ∩ sub24_08A_revRad4D ⁻¹' W
      F := G ∘ sub24_08A_revRad4D
      hU := hU'_open
      hSub := fun z hz => ⟨(hAnn_rev z hz).1, hKW_sub (Or.inl (hAnn_rev z hz).2.1)⟩
      hcd := hA'_cd
      hbij := hA'_bij
      hinj := fun z hz w hw h =>
        hRev_inj (hAnn_rev z hz).1 (hAnn_rev w hw).1
          (hGinj (Or.inl (hAnn_rev z hz).2.1) (Or.inl (hAnn_rev w hw).2.1) h) }
  have hBand_eq : {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} = K_in ∪ K_out := by
    ext z; constructor
    · rintro ⟨h1, h2, hv⟩
      by_cases h : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
      · exact Or.inl ⟨h1, h, hv⟩
      · exact Or.inr ⟨le_of_not_ge h, h2, hv⟩
    · rintro (⟨h1, h2, hv⟩ | ⟨h1, h2, hv⟩)
      · exact ⟨h1, by linarith, hv⟩
      · exact ⟨by linarith, h2, hv⟩
  refine ⟨W, G, A', hW_open, hBand_eq ▸ hKW_sub, hG_cd, hG_bij, hBand_eq ▸ hGinj,
    fun z hz hge => hEqOut z hz hge, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change G (sub24_08A_revRad4D (handleToEuc4 q.1)) = G (handleToEuc4 q.1)
    congr 1
    simp only [sub24_08A_revRad4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hq1]
    norm_num
  · intro q
    let z := euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)
    have hz : z ∈ cdx25B_annulus := cdx25B2_param_mem (by norm_num) le_rfl q
    have hrev := hAnn_rev z hz
    have hnormz : ‖(euc4ToEuc2Prod z).1‖ = 3 / 2 := by
      simp [z, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, mem_sphere_zero_iff_norm.mp q.2]
    change G (sub24_08A_revRad4D z) = A.F z
    rw [hEqIn _ (hKW_sub (Or.inl hrev.2.1)) (by rw [hrev.2.2, hnormz]; linarith)]
    change A.F (sub24_08A_revRad4D (sub24_08A_revRad4D z)) = A.F z
    rw [sub24_08A_revRad4D_invol hrev.1.1 hrev.1.2]
  · intro z h1 h2 hv
    obtain ⟨w, hwK, hwEq⟩ := hGB z h1 h2 hv
    exact ⟨aff w, haff_mem w hwK, hwEq⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hr := hAnn_rev z hz
    by_cases hle : ‖(euc4ToEuc2Prod (sub24_08A_revRad4D z)).1‖ ≤ 1 - δ_g
    · left; change G (sub24_08A_revRad4D z) ∈ A.F '' cdx25B_annulus
      rw [hEqIn _ (hKW_sub (Or.inl hr.2.1)) hle]
      change A.F (sub24_08A_revRad4D (sub24_08A_revRad4D z)) ∈ _
      rw [sub24_08A_revRad4D_invol hr.1.1 hr.1.2]
      exact ⟨z, hz, rfl⟩
    · right
      exact hGV _ (le_of_not_ge hle) hr.2.1.2.1 hr.2.1.2.2
  · rintro _ ⟨z, hz, rfl⟩
    have hzA : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
    have hr := hAnn_rev z hzA
    by_cases hle : ‖(euc4ToEuc2Prod (sub24_08A_revRad4D z)).1‖ ≤ 1 - δ_g
    · left; change G (sub24_08A_revRad4D z) ∈ A.F '' cdx25B_openAnnulus
      rw [hEqIn _ (hKW_sub (Or.inl hr.2.1)) hle]
      change A.F (sub24_08A_revRad4D (sub24_08A_revRad4D z)) ∈ _
      rw [sub24_08A_revRad4D_invol hr.1.1 hr.1.2]
      exact ⟨z, hz, rfl⟩
    · right
      exact hGV _ (le_of_not_ge hle) hr.2.1.2.1 hr.2.1.2.2

end SmoothBasePunctureSeam

#print axioms sub24_08A_absorb_annulus_into_puncturedTorus
#print axioms sub24_08A_smooth_base_puncture_seam

end Poincare4DModern.Core
