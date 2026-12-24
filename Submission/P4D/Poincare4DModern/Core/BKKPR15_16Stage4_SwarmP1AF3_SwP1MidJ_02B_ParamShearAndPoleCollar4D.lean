/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02A_UniformRadialCollarMatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — Module `SwP1MidJ_02B`: Parametric Pure-Shear Straightening & Uniform Pole Collar
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02B_ParamShearAndPoleCollar4D`)

Upgrades `Sub24Prot_04B0.sub24Prot_04B0_transverse_pole_collar_euc` to a **1-parameter smooth family**
`H_loc : ℝ → Euc4 → Euc4` near `α = 0`, using compiled `SwP1MidJ_02A`:
1. **`swP1MidJ_param_vertical_straighten_germ`**:
   Parametric IFT on `ℝ × Euc 2` producing a jointly `C^∞` cut-off shear map `φ_cut : ℝ → Euc 2 → Euc 2`
   (`φ_cut α 0 = 0`) and global pure-shear diffeos `S α (y, w) = (y, w - φ_cut α y)` straightening
   `H_sw α (u, 0)` onto `{w = 0}` uniformly on `ball 0 α_1 ×ˢ ball 0 r_1`!
2. **`swP1MidJ_unsheared_to_sheared_meridian_annulus`**:
   Global pure-shear ramp diffeomorphism `T_ramp(u', v) = (u' + σ(‖v‖²) • φ v, v)` connecting an
   **unsheared** arriving meridian rim `(ρ_w • refl_u ξ, R_lo • refl_v θ)` smoothly onto the
   **sheared** collar rim `(ρ_w • refl_u ξ + φ (R_hi • refl_v θ), R_hi • refl_v θ)` while preserving
   `‖v‖ ∈ [R_lo, R_hi]` identically!
3. **`swP1MidJ_param_transverse_pole_collar_euc`**:
   Produces **SINGLE `α`-independent `(α_cut, M, C_bd, r_max, b_q, b_w)`** and smooth pure-shear
   family `S_u : ℝ → SmoothEucDiffeo 4` such that for EVERY `α ∈ ball 0 α_cut`, EVERY `r ∈ (0, r_max]`,
   and EVERY `ρ_w ∈ (0, ρ_max(α, r)]`, builds BOTH:
   - the transverse pole collar `A_col : Cdx25B2RegularAnnulus Euc4` matching
     `(S_u α)⁻¹ (ρ_w • ξ, ((59/64) * r * exp(-M)) • θ)` → `H_loc α (((63/64) * r) • refl_q θ, ρ_w • refl_w ξ)`
     with `(58/64) * r * exp(-M) < ‖v_raw‖` everywhere, AND
   - the unsheared-to-sheared meridian ramp `A_ramp` from ANY `0 < R_in < (59/64) * r * exp(-M)` up to
     `(S_u α)⁻¹ (ρ_w • ξ, ((59/64) * r * exp(-M)) • θ)` with `R_in ≤ ‖v_raw‖ ≤ (59/64) * r * exp(-M)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section ParamShearAndCollar

private lemma swP1MidJ_ball_prod_mem_nhds {X : Type*} [SeminormedAddCommGroup X]
    {a b : ℝ} {α : ℝ} {x : X} (hα : α ∈ Metric.ball (0 : ℝ) a) (hx : x ∈ Metric.ball (0 : X) b) :
    Metric.ball (0 : ℝ) a ×ˢ Metric.ball (0 : X) b ∈ 𝓝 (α, x) := by
  have hα' : dist α 0 < a := mem_ball.mp hα
  have hx' : dist x 0 < b := mem_ball.mp hx
  let δ : ℝ := min (a - dist α 0) (b - dist x 0)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hα') (sub_pos.mpr hx')
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (α, x) hδ) fun q hq => ?_
  have hq1 : dist q.1 α < δ := (le_max_left _ _).trans_lt (mem_ball.mp hq)
  have hq2 : dist q.2 x < δ := (le_max_right _ _).trans_lt (mem_ball.mp hq)
  exact ⟨mem_ball.mpr ((dist_triangle q.1 α 0).trans_lt (by linarith [min_le_left (a - dist α 0) (b - dist x 0)])),
    mem_ball.mpr ((dist_triangle q.2 x 0).trans_lt (by linarith [min_le_right (a - dist α 0) (b - dist x 0)]))⟩

private lemma swP1MidJ_isOpen_ball_prod {X : Type*} [SeminormedAddCommGroup X] (a b : ℝ) :
    IsOpen (Metric.ball (0 : ℝ) a ×ˢ Metric.ball (0 : X) b) :=
  isOpen_iff_mem_nhds.mpr fun _ hp => swP1MidJ_ball_prod_mem_nhds hp.1 hp.2

private lemma swP1MidJ_exists_refl_det2D_pos {T : Euc 2 →L[ℝ] Euc 2} (hbij : Function.Bijective T) :
    ∃ b : Bool, 0 < det2D (T.comp (tgReflX2D b)) := by
  have hne := det2D_ne_zero_of_bijective hbij
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨false, ?_⟩
    have hdet : det2D (T.comp (tgReflX2D false)) = -det2D T := by
      have he0 : tgReflX2D false euc2E0 = -euc2E0 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E0]
      have he1 : tgReflX2D false euc2E1 = euc2E1 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E1]
      unfold det2D; simp only [ContinuousLinearMap.comp_apply, he0, he1, map_neg, PiLp.neg_apply]; ring
    linarith
  · refine ⟨true, ?_⟩
    have hdet : det2D (T.comp (tgReflX2D true)) = det2D T := by
      have he0 : tgReflX2D true euc2E0 = euc2E0 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E0]
      have he1 : tgReflX2D true euc2E1 = euc2E1 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E1]
      unfold det2D; simp only [ContinuousLinearMap.comp_apply, he0, he1]
    linarith

private lemma swP1MidJ_bij_of_det2D_ne_zero {T : Euc 2 →L[ℝ] Euc 2} (hdet : det2D T ≠ 0) :
    Function.Bijective T := by
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hv' := euc2_decomp v
    have hlin : v 0 • T euc2E0 + v 1 • T euc2E1 = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, ← hv']; exact hv
    have h0 : v 0 * T euc2E0 0 + v 1 * T euc2E1 0 = 0 := by simpa using congrArg (fun w : Euc 2 => w 0) hlin
    have h1 : v 0 * T euc2E0 1 + v 1 * T euc2E1 1 = 0 := by simpa using congrArg (fun w : Euc 2 => w 1) hlin
    have hv0 : v 0 = 0 := by
      have hm : v 0 * det2D T = 0 := by unfold det2D; linear_combination T euc2E1 1 * h0 - T euc2E1 0 * h1
      exact (mul_eq_zero.mp hm).resolve_right hdet
    have hv1 : v 1 = 0 := by
      have hm : v 1 * det2D T = 0 := by unfold det2D; linear_combination T euc2E0 0 * h1 - T euc2E0 1 * h0
      exact (mul_eq_zero.mp hm).resolve_right hdet
    ext i; fin_cases i <;> simp [hv0, hv1]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma swP1MidJ_contDiff_norm_sq_euc2 : ContDiff ℝ ∞ (fun y : Euc 2 => ‖y‖ ^ 2) := by
  have heq : (fun y : Euc 2 => ‖y‖ ^ 2) = fun y : Euc 2 => (y 0) ^ 2 + (y 1) ^ 2 := by
    funext y; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

private def swP1MidJ_mkPureShear (g : Euc 2 → Euc 2) (hg : ContDiff ℝ ∞ g) : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z - g (euc4FstCLM z))
    invFun := fun z => euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z + g (euc4FstCLM z))
    left_inv := fun z => by
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 + g (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = z
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sub_add_cancel]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    right_inv := fun z => by
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 - g (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = z
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_right]; exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
    (euc4SndCLM.contDiff.sub (hg.comp euc4FstCLM.contDiff)))
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
    (euc4SndCLM.contDiff.add (hg.comp euc4FstCLM.contDiff)))

/-- **Parametric Pure-Shear Straightening Germ (`swP1MidJ_param_vertical_straighten_germ`)**. -/
theorem swP1MidJ_param_vertical_straighten_germ
    {H_sw : ℝ → Euc4 → Euc4} {α_H r_H : ℝ} (hαH : 0 < α_H) (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_sw p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H))
    (hH0 : ∀ α ∈ Metric.ball (0 : ℝ) α_H, H_sw α 0 = 0)
    (hH_bij : Function.Bijective (fderiv ℝ (H_sw 0) 0))
    (hA_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ (H_sw 0) 0).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    ∃ (φ_cut : ℝ → Euc 2 → Euc 2) (S : ℝ → SmoothEucDiffeo 4) (α_1 r_1 : ℝ),
      0 < α_1 ∧ α_1 ≤ α_H ∧ 0 < r_1 ∧ r_1 ≤ r_H ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => φ_cut p.1 p.2) (Metric.ball (0 : ℝ) α_1 ×ˢ univ) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_1, φ_cut α 0 = 0) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ z : Euc4, (S α).toEquiv z =
        euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z - φ_cut α (euc4FstCLM z))) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ z : Euc4, (S α).toEquiv.symm z =
        euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z + φ_cut α (euc4FstCLM z))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => (S p.1).toEquiv (H_sw p.1 p.2))
        (Metric.ball (0 : ℝ) α_1 ×ˢ Metric.ball (0 : Euc4) r_1) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_1, (S α).toEquiv (H_sw α 0) = 0) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ u : Euc 2, ‖u‖ < r_1 →
        (euc4ToEuc2Prod ((S α).toEquiv (H_sw α (euc2ProdToEuc4 (u, 0))))).2 = 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      Function.Bijective (euc4SndCLM.comp ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0).comp
        (euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))) := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  have hι₁_apply (u : Euc 2) : ι₁ u = euc2ProdToEuc4 (u, 0) := rfl
  have hι₁_norm (u : Euc 2) : ‖ι₁ u‖ = ‖u‖ := by
    rw [hι₁_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  let U2 : Set (ℝ × Euc 2) := Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc 2) r_H
  have hU2_open : IsOpen U2 := swP1MidJ_isOpen_ball_prod α_H r_H
  let Ψ : ℝ × Euc 2 → ℝ × Euc 2 := fun p => (p.1, euc4FstCLM (H_sw p.1 (ι₁ p.2)))
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ U2 :=
    contDiffOn_fst.prodMk (euc4FstCLM.contDiff.comp_contDiffOn
      (hH_cd.comp (contDiffOn_fst.prodMk (ι₁.contDiff.comp_contDiffOn contDiffOn_snd))
        fun p hp => ⟨hp.1, by
          change ι₁ p.2 ∈ Metric.ball (0 : Euc4) r_H
          rw [mem_ball_zero_iff, hι₁_norm]; exact mem_ball_zero_iff.mp hp.2⟩))
  have hΨ_0 : ∀ α ∈ Metric.ball (0 : ℝ) α_H, Ψ (α, 0) = (α, 0) := fun α hα => by
    dsimp only [Ψ]; rw [map_zero, hH0 α hα, map_zero]
  let fst3 : ℝ × Euc 2 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Euc 2)
  let snd3 : ℝ × Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.snd ℝ ℝ (Euc 2)
  let inr3 : Euc 2 →L[ℝ] ℝ × Euc 2 := ContinuousLinearMap.inr ℝ ℝ (Euc 2)
  let Au : ℝ × Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun p => snd3.comp ((fderiv ℝ Ψ p).comp inr3)
  have hfst_dΨ : ∀ p ∈ U2, fst3.comp (fderiv ℝ Ψ p) = fst3 := fun p hp => by
    have hd : DifferentiableAt ℝ Ψ p := (hΨ_cd.contDiffAt (swP1MidJ_ball_prod_mem_nhds hp.1 hp.2)).differentiableAt (by simp)
    have h1 := fst3.hasFDerivAt.comp p hd.hasFDerivAt
    have heq : (fst3 ∘ Ψ) = fst3 := funext fun _ => rfl
    rw [heq] at h1; exact h1.unique fst3.hasFDerivAt
  have hΨ_bij_of_det : ∀ p ∈ U2, det2D (Au p) ≠ 0 → Function.Bijective (fderiv ℝ Ψ p) := fun p hp hdet => by
    have hinj : Function.Injective (fderiv ℝ Ψ p) := by
      rw [injective_iff_map_eq_zero]; rintro ⟨t, v⟩ htv
      have ht : t = 0 := by
        have h1 := congrArg (fun L : ℝ × Euc 2 →L[ℝ] ℝ => L (t, v)) (hfst_dΨ p hp)
        simpa [fst3, htv] using h1.symm
      subst ht
      have hv : Au p v = 0 := by
        dsimp only [Au]; change snd3 (fderiv ℝ Ψ p (0, v)) = 0; rw [htv, map_zero]
      have hv0 : v = 0 := (swP1MidJ_bij_of_det2D_ne_zero hdet).1 (hv.trans (map_zero _).symm)
      exact Prod.ext rfl hv0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hH0_cd : ContDiffOn ℝ ∞ (H_sw 0) (Metric.ball (0 : Euc4) r_H) :=
    hH_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨mem_ball_self hαH, hx⟩
  have hdH0 : DifferentiableAt ℝ (H_sw 0) 0 :=
    (hH0_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)
  have hAu0 : Au (0, 0) = euc4FstCLM.comp ((fderiv ℝ (H_sw 0) 0).comp ι₁) := by
    have hdΨ0 : DifferentiableAt ℝ Ψ (0, 0) :=
      (hΨ_cd.contDiffAt (swP1MidJ_ball_prod_mem_nhds (mem_ball_self hαH) (mem_ball_self hrH))).differentiableAt (by simp)
    have hdΨ0' : HasFDerivAt Ψ (fderiv ℝ Ψ (0, 0)) (inr3 0) := by
      rw [map_zero]; exact hdΨ0.hasFDerivAt
    have hdH0' : HasFDerivAt (H_sw 0) (fderiv ℝ (H_sw 0) 0) (ι₁ 0) := by
      rw [map_zero]; exact hdH0.hasFDerivAt
    have h1 : HasFDerivAt (snd3 ∘ Ψ ∘ inr3) (Au (0, 0)) 0 :=
      snd3.hasFDerivAt.comp 0 (hdΨ0'.comp 0 inr3.hasFDerivAt)
    have h2 : HasFDerivAt (euc4FstCLM ∘ H_sw 0 ∘ ι₁) (euc4FstCLM.comp ((fderiv ℝ (H_sw 0) 0).comp ι₁)) 0 :=
      euc4FstCLM.hasFDerivAt.comp 0 (hdH0'.comp 0 ι₁.hasFDerivAt)
    have heq : (snd3 ∘ Ψ ∘ inr3) = (euc4FstCLM ∘ H_sw 0 ∘ ι₁) := funext fun _ => rfl
    rw [heq] at h1; exact h1.unique h2
  have hdet0 : det2D (Au (0, 0)) ≠ 0 := by rw [hAu0]; exact det2D_ne_zero_of_bijective hA_bij
  have hΨ_bij0 : Function.Bijective (fderiv ℝ Ψ (0, 0)) :=
    hΨ_bij_of_det (0, 0) ⟨mem_ball_self hαH, mem_ball_self hrH⟩ hdet0
  let eΨ0 : (ℝ × Euc 2) ≃L[ℝ] (ℝ × Euc 2) := ContinuousLinearEquiv.ofBijective (fderiv ℝ Ψ (0, 0))
    (LinearMap.ker_eq_bot.mpr hΨ_bij0.1) (LinearMap.range_eq_top.mpr hΨ_bij0.2)
  have hsf0 : HasStrictFDerivAt Ψ (eΨ0 : (ℝ × Euc 2) →L[ℝ] (ℝ × Euc 2)) (0, 0) :=
    (hΨ_cd.contDiffAt (swP1MidJ_ball_prod_mem_nhds (mem_ball_self hαH) (mem_ball_self hrH))).hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf0.toOpenPartialHomeomorph Ψ
  have h0_src : ((0 : ℝ), (0 : Euc 2)) ∈ loc.source := hsf0.mem_toOpenPartialHomeomorph_source
  have h0_tgt : ((0 : ℝ), (0 : Euc 2)) ∈ loc.target := by
    have h := loc.map_source h0_src; change Ψ (0, 0) ∈ loc.target at h; rwa [hΨ_0 0 (mem_ball_self hαH)] at h
  have hloc_symm0 : loc.symm (0, 0) = (0, 0) := by
    have h := loc.left_inv h0_src; change loc.symm (Ψ (0, 0)) = (0, 0) at h; rwa [hΨ_0 0 (mem_ball_self hαH)] at h
  have hdet_cont : ContinuousOn (fun p => det2D (Au p)) U2 := by
    have hAu_cont : ContinuousOn Au U2 :=
      continuousOn_const.clm_comp ((hΨ_cd.continuousOn_fderiv_of_isOpen hU2_open (by simp)).clm_comp continuousOn_const)
    have hdet_c : Continuous (fun T : Euc 2 →L[ℝ] Euc 2 => det2D T) := by
      unfold det2D
      have hc : ∀ (v : Euc 2) (i : Fin 2), Continuous (fun T : Euc 2 →L[ℝ] Euc 2 => T v i) := fun v i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ (Euc 2) v).continuous
      exact ((hc euc2E0 0).mul (hc euc2E1 1)).sub ((hc euc2E0 1).mul (hc euc2E1 0))
    exact hdet_c.comp_continuousOn hAu_cont
  let U_reg : Set (ℝ × Euc 2) := U2 ∩ {p | det2D (Au p) ≠ 0}
  have hUreg_open : IsOpen U_reg := hdet_cont.isOpen_inter_preimage hU2_open isOpen_ne
  let V_tgt : Set (ℝ × Euc 2) := loc.target ∩ loc.symm ⁻¹' (loc.source ∩ U_reg)
  have hVtgt_open : IsOpen V_tgt :=
    loc.continuousOn_invFun.isOpen_inter_preimage loc.open_target (loc.open_source.inter hUreg_open)
  have h0_Vtgt : ((0 : ℝ), (0 : Euc 2)) ∈ V_tgt :=
    ⟨h0_tgt, by simp [hloc_symm0, h0_src, U_reg, U2, hαH, hrH, hdet0]⟩
  obtain ⟨δ_φ, hδφ0, hball_Vtgt⟩ := Metric.isOpen_iff.mp hVtgt_open (0, 0) h0_Vtgt
  have hprod_Vtgt : Metric.ball (0 : ℝ) δ_φ ×ˢ Metric.ball (0 : Euc 2) δ_φ ⊆ V_tgt := fun p hp =>
    hball_Vtgt (by rw [mem_ball, Prod.dist_eq]; exact max_lt (mem_ball.mp hp.1) (mem_ball.mp hp.2))
  have hloc_symm_cd : ContDiffOn ℝ ∞ loc.symm (Metric.ball (0 : ℝ) δ_φ ×ˢ Metric.ball (0 : Euc 2) δ_φ) := fun y hy => by
    have hyV : y ∈ V_tgt := hprod_Vtgt hy
    set p := loc.symm y
    have hp_bij := hΨ_bij_of_det p hyV.2.2.1 hyV.2.2.2
    let eP : (ℝ × Euc 2) ≃L[ℝ] (ℝ × Euc 2) := ContinuousLinearEquiv.ofBijective (fderiv ℝ Ψ p)
      (LinearMap.ker_eq_bot.mpr hp_bij.1) (LinearMap.range_eq_top.mpr hp_bij.2)
    have hsfP : HasStrictFDerivAt Ψ (eP : (ℝ × Euc 2) →L[ℝ] (ℝ × Euc 2)) p :=
      (hΨ_cd.contDiffAt (swP1MidJ_ball_prod_mem_nhds hyV.2.2.1.1 hyV.2.2.1.2)).hasStrictFDerivAt_fderiv (by simp)
    let locP := hsfP.toOpenPartialHomeomorph Ψ
    have hcdP : ContDiffAt ℝ ∞ locP.symm (Ψ p) :=
      (hΨ_cd.contDiffAt (swP1MidJ_ball_prod_mem_nhds hyV.2.2.1.1 hyV.2.2.1.2)).to_localInverse hsfP.hasFDerivAt (by simp)
    have hfp : Ψ p = y := loc.right_inv hyV.1
    rw [hfp] at hcdP
    have hev : loc.symm =ᶠ[𝓝 y] locP.symm := by
      have hopen : IsOpen (loc.target ∩ locP.target ∩ loc.symm ⁻¹' locP.source) :=
        (loc.continuousOn_invFun.mono inter_subset_left).isOpen_inter_preimage
          (loc.open_target.inter locP.open_target) locP.open_source
      have hym : y ∈ loc.target ∩ locP.target ∩ loc.symm ⁻¹' locP.source :=
        ⟨⟨hyV.1, hfp ▸ locP.map_source hsfP.mem_toOpenPartialHomeomorph_source⟩, hsfP.mem_toOpenPartialHomeomorph_source⟩
      filter_upwards [hopen.mem_nhds hym] with w hw
      have h1 : Ψ (loc.symm w) = w := loc.right_inv hw.1.1
      have h2 := congrArg locP.symm h1
      change locP.symm (locP (loc.symm w)) = locP.symm w at h2
      rwa [locP.left_inv hw.2] at h2
    exact (hcdP.congr_of_eventuallyEq hev).contDiffWithinAt
  have hloc_symm_fst : ∀ p ∈ Metric.ball (0 : ℝ) δ_φ ×ˢ Metric.ball (0 : Euc 2) δ_φ, (loc.symm p).1 = p.1 := fun p hp => by
    have h : Ψ (loc.symm p) = p := loc.right_inv (hprod_Vtgt hp).1
    have h1 := congrArg Prod.fst h
    exact h1
  let φ : ℝ × Euc 2 → Euc 2 := fun p => euc4SndCLM (H_sw p.1 (ι₁ (loc.symm p).2))
  have hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball (0 : ℝ) δ_φ ×ˢ Metric.ball (0 : Euc 2) δ_φ) :=
    euc4SndCLM.contDiff.comp_contDiffOn (hH_cd.comp
      (contDiffOn_fst.prodMk (ι₁.contDiff.comp_contDiffOn (contDiff_snd.comp_contDiffOn hloc_symm_cd)))
      fun p hp => by
        have hmem := (hprod_Vtgt hp).2.2.1
        refine ⟨by rw [← hloc_symm_fst p hp]; exact hmem.1, ?_⟩
        change ι₁ (loc.symm p).2 ∈ Metric.ball (0 : Euc4) r_H
        rw [mem_ball_zero_iff, hι₁_norm]; exact mem_ball_zero_iff.mp hmem.2)
  let r_c : ℝ := δ_φ / 2
  have hrc0 : 0 < r_c := half_pos hδφ0
  let χ_y : Euc 2 → ℝ := fun y => Real.smoothTransition (2 - 2 * ‖y‖ ^ 2 / r_c ^ 2)
  have hχy_cd : ContDiff ℝ ∞ χ_y :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul swP1MidJ_contDiff_norm_sq_euc2).div_const _))
  have hχy_one : ∀ y : Euc 2, ‖y‖ ≤ r_c / 2 → χ_y y = 1 := fun y hy => by
    apply Real.smoothTransition.one_of_one_le
    have hsq : ‖y‖ ^ 2 ≤ (r_c / 2) ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy
    have hdiv : 2 * ‖y‖ ^ 2 / r_c ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hrc0)]; nlinarith only [hsq, hrc0]
    linarith
  have hχy_zero : ∀ y : Euc 2, r_c ≤ ‖y‖ → χ_y y = 0 := fun y hy => by
    apply Real.smoothTransition.zero_of_nonpos
    have hsq : r_c ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy
    have hdiv : 2 ≤ 2 * ‖y‖ ^ 2 / r_c ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hrc0)]; nlinarith only [hsq, hrc0]
    linarith
  let U_str : Set (ℝ × Euc 2) := (U2 ∩ loc.source) ∩ Ψ ⁻¹' (Metric.ball (0 : ℝ) δ_φ ×ˢ Metric.ball (0 : Euc 2) (r_c / 2))
  have hUstr_open : IsOpen U_str :=
    (hΨ_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hU2_open.inter loc.open_source)
      (swP1MidJ_isOpen_ball_prod δ_φ (r_c / 2))
  have h0_Ustr : ((0 : ℝ), (0 : Euc 2)) ∈ U_str := by
    refine ⟨⟨⟨mem_ball_self hαH, mem_ball_self hrH⟩, h0_src⟩, ?_⟩
    rw [mem_preimage, hΨ_0 0 (mem_ball_self hαH)]
    exact ⟨mem_ball_self hδφ0, mem_ball_self (half_pos hrc0)⟩
  obtain ⟨δ_s, hδs0, hball_Ustr⟩ := Metric.isOpen_iff.mp hUstr_open (0, 0) h0_Ustr
  let α_1 : ℝ := min (min δ_s δ_φ) α_H
  let r_1 : ℝ := min δ_s r_H
  have hα1_pos : 0 < α_1 := lt_min (lt_min hδs0 hδφ0) hαH
  have hr1_pos : 0 < r_1 := lt_min hδs0 hrH
  have hprod_Ustr : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ u ∈ Metric.ball (0 : Euc 2) r_1, (α, u) ∈ U_str := fun α hα u hu =>
    hball_Ustr (by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt ((mem_ball_zero_iff.mp hα).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        ((mem_ball_zero_iff.mp hu).trans_le (min_le_left _ _)))
  let φ_cut : ℝ → Euc 2 → Euc 2 := fun α y => if ‖y‖ < δ_φ then χ_y y • φ (α, y) else 0
  have hφcut_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => φ_cut p.1 p.2) (Metric.ball (0 : ℝ) α_1 ×ˢ univ) := fun p hp => by
    by_cases hy : ‖p.2‖ < δ_φ
    · have hmem : Metric.ball (0 : ℝ) δ_φ ×ˢ Metric.ball (0 : Euc 2) δ_φ ∈ 𝓝 p :=
        swP1MidJ_ball_prod_mem_nhds
          (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp.1) (mem_ball_zero_iff.mpr hy)
      have hcd_loc : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 2 => χ_y q.2 • φ q) p :=
        (hχy_cd.contDiffAt.comp p contDiffAt_snd).smul (hφ_cd.contDiffAt hmem)
      exact (hcd_loc.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun q hq => by
        dsimp only [φ_cut]; exact ite_eq_left (mem_ball_zero_iff.mp hq.2))).contDiffWithinAt
    · push Not at hy
      have hy_gt : r_c < ‖p.2‖ := by dsimp only [r_c]; linarith
      have hopen : IsOpen {q : ℝ × Euc 2 | r_c < ‖q.2‖} := isOpen_lt continuous_const continuous_snd.norm
      have hev : (fun q : ℝ × Euc 2 => φ_cut q.1 q.2) =ᶠ[𝓝 p] fun _ => (0 : Euc 2) :=
        Filter.eventually_of_mem (hopen.mem_nhds hy_gt) fun q hq => by
          dsimp only [φ_cut]; split_ifs with hlt
          · rw [hχy_zero q.2 (le_of_lt hq), zero_smul]
          · rfl
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hφcut0 : ∀ α ∈ Metric.ball (0 : ℝ) α_1, φ_cut α 0 = 0 := fun α hα => by
    dsimp only [φ_cut]; rw [norm_zero, ite_eq_left hδφ0]
    have hmem := hprod_Ustr α hα 0 (mem_ball_self hr1_pos)
    have hls : loc.symm (α, 0) = (α, 0) := by
      have h := loc.left_inv hmem.1.2
      change loc.symm (Ψ (α, 0)) = (α, 0) at h
      rwa [hΨ_0 α (Metric.ball_subset_ball (min_le_right _ _) hα)] at h
    dsimp only [φ]; rw [hls, map_zero, hH0 α (Metric.ball_subset_ball (min_le_right _ _) hα), map_zero, smul_zero]
  have hφcut_α : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ContDiff ℝ ∞ (φ_cut α) := fun α hα =>
    contDiff_iff_contDiffAt.mpr fun y => by
      have hnh : Metric.ball (0 : ℝ) α_1 ×ˢ (univ : Set (Euc 2)) ∈ 𝓝 (α, y) :=
        Filter.mem_of_superset
          (swP1MidJ_ball_prod_mem_nhds hα (mem_ball_zero_iff.mpr (lt_add_one ‖y‖)))
          fun q hq => ⟨hq.1, trivial⟩
      exact (hφcut_cd.contDiffAt hnh).comp y (contDiffAt_const.prodMk contDiffAt_id)
  let S : ℝ → SmoothEucDiffeo 4 := fun α =>
    if hα : α ∈ Metric.ball (0 : ℝ) α_1 then swP1MidJ_mkPureShear (φ_cut α) (hφcut_α α hα)
    else { toEquiv := Equiv.refl Euc4, contDiff_toFun := contDiff_id, contDiff_invFun := contDiff_id }
  have hS_to : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ z : Euc4, (S α).toEquiv z =
      euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z - φ_cut α (euc4FstCLM z)) := fun α hα z => by
    dsimp only [S]; rw [dite_eq_left hα]; rfl
  have hS_inv : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ z : Euc4, (S α).toEquiv.symm z =
      euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z + φ_cut α (euc4FstCLM z)) := fun α hα z => by
    dsimp only [S]; rw [dite_eq_left hα]; rfl
  have hSH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => (S p.1).toEquiv (H_sw p.1 p.2))
      (Metric.ball (0 : ℝ) α_1 ×ˢ Metric.ball (0 : Euc4) r_1) := by
    have hH_sub : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_sw p.1 p.2)
        (Metric.ball (0 : ℝ) α_1 ×ˢ Metric.ball (0 : Euc4) r_1) :=
      hH_cd.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) (Metric.ball_subset_ball (min_le_right _ _)))
    have hcomp_φ : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => φ_cut p.1 (euc4FstCLM (H_sw p.1 p.2)))
        (Metric.ball (0 : ℝ) α_1 ×ˢ Metric.ball (0 : Euc4) r_1) := fun p hp => by
      have hnh_φ : Metric.ball (0 : ℝ) α_1 ×ˢ (univ : Set (Euc 2)) ∈ 𝓝 (p.1, euc4FstCLM (H_sw p.1 p.2)) :=
        Filter.mem_of_superset
          (swP1MidJ_ball_prod_mem_nhds hp.1 (mem_ball_zero_iff.mpr (lt_add_one ‖euc4FstCLM (H_sw p.1 p.2)‖)))
          fun q hq => ⟨hq.1, trivial⟩
      have harg : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => (q.1, euc4FstCLM (H_sw q.1 q.2))) p :=
        contDiffAt_fst.prodMk (euc4FstCLM.contDiff.contDiffAt.comp p (hH_sub.contDiffAt (swP1MidJ_ball_prod_mem_nhds hp.1 hp.2)))
      exact ((hφcut_cd.contDiffAt hnh_φ).comp p harg).contDiffWithinAt
    have hbase : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 =>
        euc2ProdToEuc4 (euc4FstCLM (H_sw p.1 p.2), euc4SndCLM (H_sw p.1 p.2) - φ_cut p.1 (euc4FstCLM (H_sw p.1 p.2))))
        (Metric.ball (0 : ℝ) α_1 ×ˢ Metric.ball (0 : Euc4) r_1) :=
      euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((euc4FstCLM.contDiff.comp_contDiffOn hH_sub).prodMk
        ((euc4SndCLM.contDiff.comp_contDiffOn hH_sub).sub hcomp_φ))
    exact hbase.congr fun p hp => hS_to p.1 hp.1 (H_sw p.1 p.2)
  have hSH0 : ∀ α ∈ Metric.ball (0 : ℝ) α_1, (S α).toEquiv (H_sw α 0) = 0 := fun α hα => by
    rw [hH0 α (Metric.ball_subset_ball (min_le_right _ _) hα), hS_to α hα 0, map_zero, map_zero, hφcut0 α hα, sub_self]
    exact euc2ProdToEuc4CLM.map_zero
  have hSH_flat : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ u : Euc 2, ‖u‖ < r_1 →
      (euc4ToEuc2Prod ((S α).toEquiv (H_sw α (euc2ProdToEuc4 (u, 0))))).2 = 0 := fun α hα u hu => by
    have hmem := hprod_Ustr α hα u (mem_ball_zero_iff.mpr hu)
    have hls : loc.symm (Ψ (α, u)) = (α, u) := loc.left_inv hmem.1.2
    have hlt_rc : ‖euc4FstCLM (H_sw α (ι₁ u))‖ < r_c / 2 := mem_ball_zero_iff.mp hmem.2.2
    have hlt_δφ : ‖euc4FstCLM (H_sw α (ι₁ u))‖ < δ_φ := hlt_rc.trans (by dsimp only [r_c]; linarith)
    rw [← hι₁_apply, hS_to α hα, euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [φ_cut]; rw [ite_eq_left hlt_δφ, hχy_one _ hlt_rc.le, one_smul]
    dsimp only [φ]
    have heq_p : (α, euc4FstCLM (H_sw α (ι₁ u))) = Ψ (α, u) := rfl
    rw [heq_p, hls, sub_self]
  -- Bijectivity of diagonal blocks `A'` and `C'` at `α = 0`:
  have hS0_fst : ∀ z : Euc4, euc4FstCLM ((S 0).toEquiv z) = euc4FstCLM z := fun z => by
    rw [hS_to 0 (mem_ball_self hα1_pos)]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM z, _))).1 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hS0_bij0 : Function.Bijective (fderiv ℝ (S 0).toEquiv 0) := (S 0).bijective_fderiv 0
  have hSH_fd0 : fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0 = (fderiv ℝ (S 0).toEquiv 0).comp (fderiv ℝ (H_sw 0) 0) := by
    have h := ((S 0).contDiff_toFun.differentiable (by simp) (H_sw 0 0)).hasFDerivAt.comp (0 : Euc4) hdH0.hasFDerivAt
    rw [hH0 0 (mem_ball_self hαH)] at h; exact h.fderiv
  have hSH_bij0 : Function.Bijective (fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0) := by
    rw [hSH_fd0]; exact hS0_bij0.comp hH_bij
  have hA'_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0).comp ι₁)) := by
    have h1 : euc4FstCLM.comp (fderiv ℝ (S 0).toEquiv 0) = euc4FstCLM := by
      have hc := euc4FstCLM.hasFDerivAt.comp (0 : Euc4) ((S 0).contDiff_toFun.differentiable (by simp) 0).hasFDerivAt
      have heq : euc4FstCLM ∘ (S 0).toEquiv = euc4FstCLM := funext hS0_fst
      rw [heq] at hc; exact hc.unique euc4FstCLM.hasFDerivAt
    have h2 : euc4FstCLM.comp ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0).comp ι₁) =
        euc4FstCLM.comp ((fderiv ℝ (H_sw 0) 0).comp ι₁) := by
      ext v i; simp [hSH_fd0, ← ContinuousLinearMap.comp_assoc, h1]
    rw [h2]; exact hA_bij
  have hC'_bij : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0).comp ι₂)) := by
    have h21 : euc4SndCLM.comp ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0).comp ι₁) = 0 := by
      have hdSH0 : DifferentiableAt ℝ ((S 0).toEquiv ∘ H_sw 0) 0 :=
        ((S 0).contDiff_toFun.differentiable (by simp) _).comp 0 hdH0
      have hdSH0' : HasFDerivAt ((S 0).toEquiv ∘ H_sw 0) (fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0) (ι₁ 0) := by
        rw [map_zero]; exact hdSH0.hasFDerivAt
      have hc : HasFDerivAt (euc4SndCLM ∘ ((S 0).toEquiv ∘ H_sw 0) ∘ ι₁)
          (euc4SndCLM.comp ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0).comp ι₁)) 0 :=
        euc4SndCLM.hasFDerivAt.comp 0 (hdSH0'.comp 0 ι₁.hasFDerivAt)
      have hev : (euc4SndCLM ∘ ((S 0).toEquiv ∘ H_sw 0) ∘ ι₁) =ᶠ[𝓝 (0 : Euc 2)] fun _ => (0 : Euc 2) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr1_pos) fun u hu =>
          hSH_flat 0 (mem_ball_self hα1_pos) u (mem_ball_zero_iff.mp hu)
      exact hc.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : Euc 2) 0).congr_of_eventuallyEq hev)
    have hinj : Function.Injective (euc4SndCLM.comp ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0).comp ι₂)) := by
      rw [injective_iff_map_eq_zero]; intro w hw
      obtain ⟨u, hu⟩ := hA'_bij.2 (euc4FstCLM ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0) (ι₂ w)))
      have hL0 : fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0 (ι₂ w - ι₁ u) = 0 := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0 (ι₂ w - ι₁ u))]
        have hf : (euc4ToEuc2Prod (fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0 (ι₂ w - ι₁ u))).1 = 0 := by
          change euc4FstCLM _ = 0; rw [map_sub, map_sub]; exact sub_eq_zero.mpr hu.symm
        have hs : (euc4ToEuc2Prod (fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0 (ι₂ w - ι₁ u))).2 = 0 := by
          change euc4SndCLM _ = 0; rw [map_sub, map_sub]
          have h0u : euc4SndCLM (fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0 (ι₁ u)) = 0 :=
            congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T u) h21
          rw [h0u, sub_zero]; exact hw
        have hpr : euc4ToEuc2Prod (fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0 (ι₂ w - ι₁ u)) = (0, 0) := Prod.ext hf hs
        rw [hpr]; exact euc2ProdToEuc4CLM.map_zero
      have hdiff0 : ι₂ w - ι₁ u = 0 := hSH_bij0.1 (hL0.trans (map_zero _).symm)
      have := congrArg euc4SndCLM hdiff0
      rw [map_sub, map_zero] at this
      have h1 : euc4SndCLM (ι₂ w) = w := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, w))).2 = w; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (ι₁ u) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, sub_zero] at this; exact this
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact ⟨φ_cut, S, α_1, r_1, hα1_pos, min_le_right _ _, hr1_pos, min_le_right _ _,
    hφcut_cd, hφcut0, hS_to, hS_inv, hSH_cd, hSH0, hSH_flat, hA'_bij, hC'_bij⟩

/-- **Unsheared-to-Sheared Vertical Meridian Ramp (`swP1MidJ_unsheared_to_sheared_meridian_annulus`)**:
Connects an **unsheared** arriving meridian rim `(ρ_w • refl_u ξ, R_lo • refl_v θ)` (`s = 1`)
smoothly onto the **sheared** rim `(ρ_w • refl_u ξ + φ (R_hi • refl_v θ), R_hi • refl_v θ)`
(`s = 3/2`) via a global pure-shear ramp `T_ramp(u', v) = (u' + σ(‖v‖²) • φ v, v)` preserving
`‖v‖ ∈ [R_lo, R_hi]` identically! -/
theorem swP1MidJ_unsheared_to_sheared_meridian_annulus
    {φ : Euc 2 → Euc 2} (hφ_cd : ContDiff ℝ ∞ φ)
    {R_lo R_hi ρ_w : ℝ} (hRlo : 0 < R_lo) (hRlt : R_lo < R_hi) (hρ0 : 0 < ρ_w)
    (b_v b_u : Bool) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          euc2ProdToEuc4 (ρ_w • tgReflX2D b_u q.1.2.1, R_lo • tgReflX2D b_v q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (ρ_w • tgReflX2D b_u q.1.2.1 + φ (R_hi • tgReflX2D b_v q.1.1.1),
            R_hi • tgReflX2D b_v q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        R_lo ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R_hi ∧
        ‖(euc4ToEuc2Prod (A.F z)).1‖ ≤ ρ_w + ‖φ (euc4SndCLM (A.F z))‖) := by
  let R_0 : ℝ := R_lo + (R_hi - R_lo) / 4
  let R_1 : ℝ := R_lo + 3 * (R_hi - R_lo) / 4
  have hR01 : R_0 ^ 2 < R_1 ^ 2 := by dsimp only [R_0, R_1]; nlinarith only [hRlo, hRlt]
  let σ : Euc 2 → ℝ := fun v => Real.smoothTransition ((‖v‖ ^ 2 - R_0 ^ 2) / (R_1 ^ 2 - R_0 ^ 2))
  have hσ_cd : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((swP1MidJ_contDiff_norm_sq_euc2.sub contDiff_const).div_const _)
  have hσ_zero : ∀ v : Euc 2, ‖v‖ ≤ R_0 → σ v = 0 := fun v hv =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by have := sq_le_sq' (by dsimp only [R_0]; linarith [hRlo, hRlt, norm_nonneg v]) hv; linarith) (by linarith))
  have hσ_one : ∀ v : Euc 2, R_1 ≤ ‖v‖ → σ v = 1 := fun v hv =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr
      (by have := sq_le_sq' (by dsimp only [R_1]; linarith [hRlo, hRlt, norm_nonneg v]) hv; linarith))
  let T_ramp : SmoothEucDiffeo 4 := {
    toEquiv := {
      toFun := fun z => euc2ProdToEuc4 (euc4FstCLM z + σ (euc4SndCLM z) • φ (euc4SndCLM z), euc4SndCLM z)
      invFun := fun z => euc2ProdToEuc4 (euc4FstCLM z - σ (euc4SndCLM z) • φ (euc4SndCLM z), euc4SndCLM z)
      left_inv := fun z => by
        change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 -
          σ (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 • φ (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2,
          (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_right]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
      right_inv := fun z => by
        change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 +
          σ (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 • φ (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2,
          (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, sub_add_cancel]; exact euc2ProdToEuc4_euc4ToEuc2Prod z }
    contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.add
      ((hσ_cd.comp euc4SndCLM.contDiff).smul (hφ_cd.comp euc4SndCLM.contDiff))).prodMk euc4SndCLM.contDiff)
    contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.sub
      ((hσ_cd.comp euc4SndCLM.contDiff).smul (hφ_cd.comp euc4SndCLM.contDiff))).prodMk euc4SndCLM.contDiff) }
  obtain ⟨A_lin, hLin_in, hLin_out, hLin_bd⟩ :=
    sub24Prot_04B0_normal_scale_annulus_euc hRlo hRlt hρ0 hρ0 b_v b_u
  let Post : SmoothEucDiffeo 4 := tgSwap4D.trans T_ramp
  let A : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_lin isOpen_univ Post.contDiff_toFun.contMDiff.contMDiffOn
      (fun z _ => by simpa [chartAt, Function.comp_def] using Post.bijective_fderiv z)
      Post.toEquiv.injective.injOn (subset_univ _)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro q
    change T_ramp.toEquiv (tgSwap4D.toEquiv (A_lin.F (handleToEuc4 q.1))) = _
    rw [hLin_in q, tgSwap4D_apply]
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 + σ (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 •
      φ (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnorm : ‖R_lo • tgReflX2D b_v q.1.1.1‖ = R_lo := by
      rw [norm_smul, Real.norm_of_nonneg hRlo.le, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    rw [hσ_zero _ (by rw [hnorm]; dsimp only [R_0]; linarith), zero_smul, add_zero]
  · intro q
    change T_ramp.toEquiv (tgSwap4D.toEquiv (A_lin.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hLin_out q, tgSwap4D_apply]
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 + σ (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 •
      φ (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnorm : ‖R_hi • tgReflX2D b_v q.1.1.1‖ = R_hi := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    rw [hσ_one _ (by rw [hnorm]; dsimp only [R_1]; linarith), one_smul]
  · intro z hz
    obtain ⟨h1, h2, _, h3⟩ := hLin_bd z hz; rw [max_self] at h3
    have hfst : (euc4ToEuc2Prod (A.F z)).1 = (euc4ToEuc2Prod (A_lin.F z)).2 +
        σ (euc4ToEuc2Prod (A_lin.F z)).1 • φ (euc4ToEuc2Prod (A_lin.F z)).1 := by
      change (euc4ToEuc2Prod (T_ramp.toEquiv (tgSwap4D.toEquiv (A_lin.F z)))).1 = _
      simp only [T_ramp, Equiv.coe_fn_mk, euc4ToEuc2Prod_euc2ProdToEuc4, tgSwap4D_fst, tgSwap4D_snd]; rfl
    have hsnd : (euc4ToEuc2Prod (A.F z)).2 = (euc4ToEuc2Prod (A_lin.F z)).1 := by
      change (euc4ToEuc2Prod (T_ramp.toEquiv (tgSwap4D.toEquiv (A_lin.F z)))).2 = _
      simp only [T_ramp, Equiv.coe_fn_mk, euc4ToEuc2Prod_euc2ProdToEuc4, tgSwap4D_snd]; rfl
    refine ⟨hsnd ▸ h1, hsnd ▸ h2, ?_⟩
    rw [hfst, show euc4SndCLM (A.F z) = (euc4ToEuc2Prod (A_lin.F z)).1 from hsnd]
    have htri := norm_add_le (euc4ToEuc2Prod (A_lin.F z)).2
      (σ (euc4ToEuc2Prod (A_lin.F z)).1 • φ (euc4ToEuc2Prod (A_lin.F z)).1)
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)] at htri
    have hσle : σ (euc4ToEuc2Prod (A_lin.F z)).1 ≤ 1 := Real.smoothTransition.le_one _
    nlinarith only [htri, h3, hσle, norm_nonneg (φ (euc4ToEuc2Prod (A_lin.F z)).1)]

/-- **Parametric Uniform-in-`α` Transverse Pole Collar + Unsheared Meridian Ramp
(`swP1MidJ_param_transverse_pole_collar_euc`)**:
Produces **SINGLE `α`-independent `(α_cut, M, C_bd, r_max, b_q, b_w)`** and smooth pure-shear
family `S_u : ℝ → SmoothEucDiffeo 4` working uniformly for ALL `α ∈ ball 0 α_cut`, `r ∈ (0, r_max]`,
and `ρ_w ∈ (0, ρ_max(α, r)]`! -/
theorem swP1MidJ_param_transverse_pole_collar_euc
    {H_loc : ℝ → Euc4 → Euc4} {α_H r_H : ℝ} (hαH : 0 < α_H) (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H))
    (hH0 : ∀ α ∈ Metric.ball (0 : ℝ) α_H, H_loc α 0 = 0)
    (hH_bij : Function.Bijective (fderiv ℝ (H_loc 0) 0))
    (hTrans : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    ∃ (φ_cut : ℝ → Euc 2 → Euc 2) (S_u : ℝ → SmoothEucDiffeo 4) (b_q b_w : Bool)
      (α_cut M C_bd r_max : ℝ),
      0 < α_cut ∧ α_cut ≤ α_H ∧ 0 < M ∧ 0 < C_bd ∧ 0 < r_max ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => φ_cut p.1 p.2) (Metric.ball (0 : ℝ) α_cut ×ˢ univ) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_cut, φ_cut α 0 = 0) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_cut, ∀ z : Euc4, euc4SndCLM ((S_u α).toEquiv z) = euc4SndCLM z) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_cut, ∀ z : Euc4, (S_u α).toEquiv.symm z =
        euc2ProdToEuc4 (euc4FstCLM z + φ_cut α (euc4SndCLM z), euc4SndCLM z)) ∧
      ∀ α ∈ Metric.ball (0 : ℝ) α_cut, ∀ r : ℝ, 0 < r → r ≤ r_max →
        ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ r ∧
          ∀ ρ_w : ℝ, 0 < ρ_w → ρ_w ≤ ρ_max →
            ∃ A_col : Cdx25B2RegularAnnulus Euc4,
              (∀ q : attachingRegion,
                A_col.F (handleToEuc4 q.1) =
                  (S_u α).toEquiv.symm (euc2ProdToEuc4 (ρ_w • q.1.2.1,
                    ((59 / 64 : ℝ) * (r * Real.exp (-M))) • q.1.1.1))) ∧
              (∀ q : attachingRegion,
                A_col.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  H_loc α (euc2ProdToEuc4 (((63 / 64 : ℝ) * r) • tgReflX2D b_q q.1.1.1,
                    ρ_w • tgReflX2D b_w q.1.2.1))) ∧
              (∀ z ∈ cdx25B_annulus,
                (58 / 64 : ℝ) * (r * Real.exp (-M)) < ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ∧
                ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ≤ C_bd * r ∧
                ‖(euc4ToEuc2Prod ((S_u α).toEquiv (A_col.F z))).1‖ ≤ C_bd * ρ_w) := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  let H_sw : ℝ → Euc4 → Euc4 := fun α z => tgSwap4D.toEquiv (H_loc α z)
  have hHsw_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_sw p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) :=
    tgSwap4D.contDiff_toFun.comp_contDiffOn hH_cd
  have hHsw0 : ∀ α ∈ Metric.ball (0 : ℝ) α_H, H_sw α 0 = 0 := fun α hα => by
    dsimp only [H_sw]; rw [hH0 α hα]
    rw [show (0 : Euc4) = euc2ProdToEuc4 (0, 0) from euc2ProdToEuc4CLM.map_zero.symm, tgSwap4D_apply]
  have hHloc0_cd : ContDiffOn ℝ ∞ (H_loc 0) (Metric.ball (0 : Euc4) r_H) :=
    hH_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨mem_ball_self hαH, hx⟩
  have hdHloc0 : DifferentiableAt ℝ (H_loc 0) 0 :=
    (hHloc0_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)
  have hHsw_bij : Function.Bijective (fderiv ℝ (H_sw 0) 0) := by
    change Function.Bijective (fderiv ℝ (tgSwap4D.toEquiv ∘ H_loc 0) 0)
    rw [fderiv_comp 0 (tgSwap4D.contDiff_toFun.differentiable (by simp) _) hdHloc0]
    exact (tgSwap4D.bijective_fderiv _).comp hH_bij
  have hAsw_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ (H_sw 0) 0).comp ι₁)) := by
    have hEq : euc4FstCLM.comp ((fderiv ℝ (H_sw 0) 0).comp ι₁) = euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp ι₁) := by
      have hdHsw0 : DifferentiableAt ℝ (H_sw 0) 0 :=
        (tgSwap4D.contDiff_toFun.differentiable (by simp) _).comp 0 hdHloc0
      have hdHsw0' : HasFDerivAt (H_sw 0) (fderiv ℝ (H_sw 0) 0) (ι₁ 0) := by
        rw [map_zero]; exact hdHsw0.hasFDerivAt
      have hdHloc0' : HasFDerivAt (H_loc 0) (fderiv ℝ (H_loc 0) 0) (ι₁ 0) := by
        rw [map_zero]; exact hdHloc0.hasFDerivAt
      have hfd1 : HasFDerivAt (euc4FstCLM ∘ H_sw 0 ∘ ι₁) (euc4FstCLM.comp ((fderiv ℝ (H_sw 0) 0).comp ι₁)) 0 :=
        euc4FstCLM.hasFDerivAt.comp 0 (hdHsw0'.comp 0 ι₁.hasFDerivAt)
      have hfd2 : HasFDerivAt (euc4SndCLM ∘ H_loc 0 ∘ ι₁) (euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp ι₁)) 0 :=
        euc4SndCLM.hasFDerivAt.comp 0 (hdHloc0'.comp 0 ι₁.hasFDerivAt)
      have hfun : (euc4FstCLM ∘ H_sw 0 ∘ ι₁) = (euc4SndCLM ∘ H_loc 0 ∘ ι₁) := funext fun u => tgSwap4D_fst _
      rw [hfun] at hfd1; exact hfd1.unique hfd2
    rw [hEq]; exact hTrans
  obtain ⟨φ_cut, S, α_1, r_1, hα10, hα1le, hr10, _, hφcut_cd, hφcut0, hS_to, hS_inv,
    hSH_cd, hSH0, hSH_flat, hA'_bij, hC'_bij⟩ :=
    swP1MidJ_param_vertical_straighten_germ hαH hrH hHsw_cd hHsw0 hHsw_bij hAsw_bij
  obtain ⟨b_q, hdetA⟩ := swP1MidJ_exists_refl_det2D_pos hA'_bij
  obtain ⟨b_w, hdetC⟩ := swP1MidJ_exists_refl_det2D_pos hC'_bij
  let Refl : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((tgReflX2D b_q).comp euc4FstCLM).prod ((tgReflX2D b_w).comp euc4SndCLM))
  have hRefl_norm (z : Euc4) : ‖Refl z‖ = ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_four]
    cases b_q <;> cases b_w <;>
      simp [Refl, tgReflX2D, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod,
        Real.norm_eq_abs, sq_abs]
  let H_ref : ℝ → Euc4 → Euc4 := fun α z => (S α).toEquiv (H_sw α (Refl z))
  have hHref_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_ref p.1 p.2)
      (Metric.ball (0 : ℝ) α_1 ×ˢ Metric.ball (0 : Euc4) r_1) :=
    hSH_cd.comp (contDiffOn_fst.prodMk (Refl.contDiff.comp_contDiffOn contDiffOn_snd))
      fun p hp => ⟨hp.1, by
        change Refl p.2 ∈ Metric.ball (0 : Euc4) r_1
        rw [mem_ball_zero_iff, hRefl_norm]; exact mem_ball_zero_iff.mp hp.2⟩
  have hHref0 : ∀ α ∈ Metric.ball (0 : ℝ) α_1, H_ref α 0 = 0 := fun α hα => by
    dsimp only [H_ref]; rw [map_zero]; exact hSH0 α hα
  have hHref2 : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ u : Euc 2, ‖u‖ < r_1 →
      (euc4ToEuc2Prod (H_ref α (euc2ProdToEuc4 (u, 0)))).2 = 0 := fun α hα u hu => by
    have hr : Refl (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (tgReflX2D b_q u, 0) := by
      simp [Refl, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [H_ref]; rw [hr]; exact hSH_flat α hα (tgReflX2D b_q u) (by rwa [tgReflX2D_norm])
  have hSH0_diff : DifferentiableAt ℝ ((S 0).toEquiv ∘ H_sw 0) 0 :=
    ((S 0).contDiff_toFun.differentiable (by simp) _).comp 0
      ((tgSwap4D.contDiff_toFun.differentiable (by simp) _).comp 0 hdHloc0)
  have hHref_detA : 0 < det2D (euc4FstCLM.comp ((fderiv ℝ (H_ref 0) 0).comp ι₁)) := by
    have hEq : euc4FstCLM.comp ((fderiv ℝ (H_ref 0) 0).comp ι₁) =
        (euc4FstCLM.comp ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0).comp ι₁)).comp (tgReflX2D b_q) := by
      rw [show H_ref 0 = ((S 0).toEquiv ∘ H_sw 0) ∘ Refl from rfl,
        fderiv_comp 0 (by simpa only [map_zero] using hSH0_diff) Refl.differentiableAt, map_zero, Refl.fderiv]
      ext v i; simp [ι₁, Refl, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq]; exact hdetA
  have hHref_detC : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ (H_ref 0) 0).comp ι₂)) := by
    have hEq : euc4SndCLM.comp ((fderiv ℝ (H_ref 0) 0).comp ι₂) =
        (euc4SndCLM.comp ((fderiv ℝ ((S 0).toEquiv ∘ H_sw 0) 0).comp ι₂)).comp (tgReflX2D b_w) := by
      rw [show H_ref 0 = ((S 0).toEquiv ∘ H_sw 0) ∘ Refl from rfl,
        fderiv_comp 0 (by simpa only [map_zero] using hSH0_diff) Refl.differentiableAt, map_zero, Refl.fderiv]
      ext v i; simp [ι₂, Refl, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq]; exact hdetC
  obtain ⟨α_cut, M, C_bd, r_max, hαcut0, hαcut_le, hM0, hC0, hrmax0, hMatch⟩ :=
    swP1MidJ_uniform_radial_collar_match_4d hα10 hr10 hHref_cd hHref0 hHref2 hHref_detA hHref_detC
  let S_u : ℝ → SmoothEucDiffeo 4 := fun α => tgSwap4D.trans ((S α).trans tgSwap4D)
  have hSu_snd : ∀ α ∈ Metric.ball (0 : ℝ) α_cut, ∀ z : Euc4, euc4SndCLM ((S_u α).toEquiv z) = euc4SndCLM z :=
    fun α hα z => by
      change euc4SndCLM (tgSwap4D.toEquiv ((S α).toEquiv (tgSwap4D.toEquiv z))) = _
      rw [tgSwap4D_snd, hS_to α (Metric.ball_subset_ball hαcut_le hα)]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM (tgSwap4D.toEquiv z), _))).1 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, tgSwap4D_fst]
  have hSu_inv : ∀ α ∈ Metric.ball (0 : ℝ) α_cut, ∀ z : Euc4, (S_u α).toEquiv.symm z =
      euc2ProdToEuc4 (euc4FstCLM z + φ_cut α (euc4SndCLM z), euc4SndCLM z) := fun α hα z => by
    change tgSwap4D.toEquiv ((S α).toEquiv.symm (tgSwap4D.toEquiv z)) = _
    rw [hS_inv α (Metric.ball_subset_ball hαcut_le hα), tgSwap4D_apply, tgSwap4D_fst, tgSwap4D_snd]
  refine ⟨φ_cut, S_u, b_q, b_w, α_cut, M, C_bd, r_max, hαcut0, hαcut_le.trans hα1le, hM0, hC0, hrmax0,
    hφcut_cd.mono (Set.prod_mono (Metric.ball_subset_ball hαcut_le) subset_rfl),
    fun α hα => hφcut0 α (Metric.ball_subset_ball hαcut_le hα), hSu_snd, hSu_inv, ?_⟩
  intro α hα r hr0 hrle
  obtain ⟨ρ_max, hρmax0, hρmax_le, hBuild⟩ := hMatch α hα r hr0 hrle
  refine ⟨ρ_max, hρmax0, hρmax_le, fun ρ_w hρ0 hρle => ?_⟩
  obtain ⟨Θ, hΘ_cd, hΘ_lo, hΘ_hi, hΘ_bij, hΘ_inj, hΘ_sep, hΘ_bd⟩ := hBuild ρ_w hρ0 hρle
  obtain ⟨A_lin, hLin_in, hLin_out, hLin_range⟩ :=
    sub24Prot_04B0_normal_scale_annulus_euc (r_1 := 59 / 64) (r_2 := 63 / 64) (d_1 := 1) (d_2 := 1)
      (by norm_num) (by norm_num) zero_lt_one zero_lt_one true true
  let K_col : Set Euc4 := {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4}
  let U_col_int : Set Euc4 := {z : Euc4 | 57 / 64 < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hUci_open : IsOpen U_col_int :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hUci_sub : U_col_int ⊆ K_col := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hKcol_sub_U : K_col ⊆ {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
    fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hLin_sub : A_lin.F '' cdx25B_annulus ⊆ U_col_int := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, _, h3⟩ := hLin_range z hz; rw [max_self] at h3
    exact ⟨by linarith, by linarith, by linarith⟩
  let Post : Euc4 → Euc4 := (S_u α).toEquiv.symm ∘ tgSwap4D.toEquiv ∘ Θ
  have hPost_cd : ContDiffOn ℝ ∞ Post U_col_int :=
    (S_u α).contDiff_invFun.comp_contDiffOn
      (tgSwap4D.contDiff_toFun.comp_contDiffOn (hΘ_cd.mono (hUci_sub.trans hKcol_sub_U)))
  have hPost_bij : ∀ z ∈ U_col_int, Function.Bijective (fderiv ℝ Post z) := fun z hz => by
    have hdΘ := ((hΘ_cd.mono (hUci_sub.trans hKcol_sub_U)).contDiffAt (hUci_open.mem_nhds hz)).differentiableAt (by simp)
    have hdSw := tgSwap4D.contDiff_toFun.differentiable (by simp) (Θ z)
    have hdSu := (S_u α).contDiff_invFun.differentiable (by simp) (tgSwap4D.toEquiv (Θ z))
    change Function.Bijective (fderiv ℝ ((S_u α).toEquiv.symm ∘ (tgSwap4D.toEquiv ∘ Θ)) z)
    rw [fderiv_comp z hdSu (hdSw.comp z hdΘ), fderiv_comp z hdSw hdΘ]
    exact ((S_u α).symm.bijective_fderiv _).comp ((tgSwap4D.bijective_fderiv _).comp (hΘ_bij z (hUci_sub hz)))
  have hPost_inj : Set.InjOn Post U_col_int := fun z₁ hz₁ z₂ hz₂ hEq =>
    hΘ_inj (hUci_sub hz₁) (hUci_sub hz₂) (tgSwap4D.toEquiv.injective ((S_u α).toEquiv.symm.injective hEq))
  let A_col : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_lin hUci_open (contMDiffOn_iff_contDiffOn.mpr hPost_cd)
      (fun z hz => by simpa [chartAt, Function.comp_def] using hPost_bij z hz) hPost_inj hLin_sub
  have hAF : ∀ z, A_col.F z = (S_u α).toEquiv.symm (tgSwap4D.toEquiv (Θ (A_lin.F z))) := fun _ => rfl
  have hRefl_true : ∀ x : Euc 2, tgReflX2D true x = x := fun x => by ext i; fin_cases i <;> simp [tgReflX2D]
  refine ⟨A_col, ?_, ?_, ?_⟩
  · intro q
    rw [hAF, hLin_in q]; simp only [hRefl_true, one_smul]
    have hnorm : ‖(59 / 64 : ℝ) • q.1.1.1‖ = 59 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 59 / 64), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hlo := hΘ_lo ((59 / 64 : ℝ) • q.1.1.1) q.1.2.1 (by rw [hnorm]; norm_num) (by rw [hnorm])
      ((mem_closedBall_zero_iff.mp q.1.2.2).trans_lt (by norm_num))
    rw [hlo, tgSwap4D_apply, smul_smul, mul_comm (r * Real.exp (-M)) (59 / 64)]
  · intro q
    rw [hAF, hLin_out q]; simp only [hRefl_true, one_smul]
    have hnorm : ‖(63 / 64 : ℝ) • q.1.1.1‖ = 63 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 63 / 64), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hhi := hΘ_hi ((63 / 64 : ℝ) • q.1.1.1) q.1.2.1 (by rw [hnorm]) (by rw [hnorm]; norm_num)
      ((mem_closedBall_zero_iff.mp q.1.2.2).trans_lt (by norm_num))
    rw [hhi]
    have hRefl_eq : Refl (euc2ProdToEuc4 (r • ((63 / 64 : ℝ) • q.1.1.1), ρ_w • q.1.2.1)) =
        euc2ProdToEuc4 (((63 / 64 : ℝ) * r) • tgReflX2D b_q q.1.1.1, ρ_w • tgReflX2D b_w q.1.2.1) := by
      simp [Refl, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4,
        map_smul, smul_smul, mul_comm]
    change (S_u α).toEquiv.symm (tgSwap4D.toEquiv ((S α).toEquiv (tgSwap4D.toEquiv
      (H_loc α (Refl (euc2ProdToEuc4 (r • ((63 / 64 : ℝ) • q.1.1.1), ρ_w • q.1.2.1))))))) = _
    have hSu_def : tgSwap4D.toEquiv ((S α).toEquiv (tgSwap4D.toEquiv
        (H_loc α (Refl (euc2ProdToEuc4 (r • ((63 / 64 : ℝ) • q.1.1.1), ρ_w • q.1.2.1)))))) =
        (S_u α).toEquiv (H_loc α (Refl (euc2ProdToEuc4 (r • ((63 / 64 : ℝ) • q.1.1.1), ρ_w • q.1.2.1)))) := rfl
    rw [hSu_def, (S_u α).toEquiv.symm_apply_apply, hRefl_eq]
  · intro z hz
    have hmemU := hLin_sub ⟨z, hz, rfl⟩
    have hmemK := hUci_sub hmemU
    obtain ⟨h1, _, _, _⟩ := hLin_range z hz
    have hsep := hΘ_sep (A_lin.F z) hmemK (by linarith)
    obtain ⟨hbd1, hbd2⟩ := hΘ_bd (A_lin.F z) hmemK
    have hSndEq : (euc4ToEuc2Prod (A_col.F z)).2 = (euc4ToEuc2Prod (Θ (A_lin.F z))).1 := by
      have h1' : euc4SndCLM ((S_u α).toEquiv (A_col.F z)) = euc4SndCLM (A_col.F z) := hSu_snd α hα (A_col.F z)
      rw [hAF, (S_u α).toEquiv.apply_symm_apply, tgSwap4D_snd] at h1'
      exact h1'.symm
    have hFstEq : (euc4ToEuc2Prod ((S_u α).toEquiv (A_col.F z))).1 = (euc4ToEuc2Prod (Θ (A_lin.F z))).2 := by
      rw [hAF, (S_u α).toEquiv.apply_symm_apply]; exact tgSwap4D_fst (Θ (A_lin.F z))
    rw [hSndEq, hFstEq]; exact ⟨by linarith, hbd1, hbd2⟩

end ParamShearAndCollar

#print axioms swP1MidJ_param_vertical_straighten_germ
#print axioms swP1MidJ_unsheared_to_sheared_meridian_annulus
#print axioms swP1MidJ_param_transverse_pole_collar_euc

end Poincare4DModern.Core
