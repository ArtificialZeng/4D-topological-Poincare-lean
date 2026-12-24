/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_04A1_PureShearAndIdCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Positive-Genus Link B Engine (`SwPosGenus_04A2`): Pure-Shear Straightening Germ & Tail Linearization
(`BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_04A2_PureShearGerm4D`)

Compact (`≤22 KB`) Euclidean helper module for `SwPosGenus_04A`:
1. `sw04APureShear` / `sw04APureShearInv` / `sw04A_precomp_reflW`: explicit global `C^∞` pure-shear
   diffeomorphism and normal-reflection annulus precomposition.
2. **`swPosGenus04A_pureShear_straighten_germ`**: extracts `φ_ext : Euc 2 → Euc 2` (`φ_ext 0 = 0`),
   `b_w : Bool`, and identity-`A` germ `H_ref` from any transverse local diffeomorphism `H_loc` via
   `exists_local_vertical_straighten_germ`.
3. **`swPosGenus04A_tail_linearization`**: extracts uniform linearization radius `r_lin`, bijective
   ball `r_fd`, vertical Lipschitz constant `M_v`, and tail error bound
   `‖(H_loc (q, v)).2 - A q‖ ≤ (1/512) * ‖A q‖ + M_v * ‖v‖` on `‖q‖ ≤ r_lin, ‖v‖ ≤ r_lin`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

lemma sw04A_norm_sq (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring

lemma sw04A_norm_split (z : Euc4) :
    ‖(euc4ToEuc2Prod z).1‖ ≤ ‖z‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ‖z‖ := by
  have hsq := sw04A_norm_sq z
  exact ⟨by nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, sq_nonneg ‖(euc4ToEuc2Prod z).2‖],
    by nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).2, sq_nonneg ‖(euc4ToEuc2Prod z).1‖]⟩

lemma sw04A_norm_prod (a b : Euc 2) : ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq := sw04A_norm_sq (euc2ProdToEuc4 (a, b))
  rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hsq
  nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]

lemma sw04A_norm_le_add (z : Euc4) :
    ‖z‖ ≤ ‖(euc4ToEuc2Prod z).1‖ + ‖(euc4ToEuc2Prod z).2‖ := by
  have h := sw04A_norm_prod (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
  rwa [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] at h

lemma sw04A_euc4ToEuc2Prod_zero : euc4ToEuc2Prod 0 = (0, 0) :=
  Prod.ext (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
    (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])

lemma sw04A_euc2ProdToEuc4_zero : euc2ProdToEuc4 (0, 0) = 0 := by
  ext i; fin_cases i <;> simp [euc2ProdToEuc4]

private lemma sw04A_exists_refl_det_pos {L : Euc 2 →L[ℝ] Euc 2} (hbij : Function.Bijective L) :
    ∃ b : Bool, 0 < det2D (L.comp (tgReflX2D b)) := by
  rcases lt_or_gt_of_ne (det2D_ne_zero_of_bijective hbij) with hneg | hpos
  · exact ⟨false, by rw [det2D_comp_tgReflX2D L false]; simp; linarith⟩
  · exact ⟨true, by rw [det2D_comp_tgReflX2D L true]; simp; linarith⟩

def sw04APureShear (φ : Euc 2 → Euc 2) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - φ (euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).2)

def sw04APureShearInv (φ : Euc 2 → Euc 2) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 + φ (euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).2)

lemma sw04APureShear_leftInv (φ : Euc 2 → Euc 2) (z : Euc4) :
    sw04APureShearInv φ (sw04APureShear φ z) = z := by
  dsimp only [sw04APureShearInv, sw04APureShear]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, sub_add_cancel, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma sw04APureShear_rightInv (φ : Euc 2 → Euc 2) (z : Euc4) :
    sw04APureShear φ (sw04APureShearInv φ z) = z := by
  dsimp only [sw04APureShearInv, sw04APureShear]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_right, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma sw04APureShear_contDiff {φ : Euc 2 → Euc 2} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (sw04APureShear φ) :=
  contDiff_euc2ProdToEuc4.comp
    ((euc4FstCLM.contDiff.sub (hφ.comp euc4SndCLM.contDiff)).prodMk euc4SndCLM.contDiff)

lemma sw04APureShearInv_contDiff {φ : Euc 2 → Euc 2} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (sw04APureShearInv φ) :=
  contDiff_euc2ProdToEuc4.comp
    ((euc4FstCLM.contDiff.add (hφ.comp euc4SndCLM.contDiff)).prodMk euc4SndCLM.contDiff)

lemma sw04APureShear_fderiv_bij {φ : Euc 2 → Euc 2} (hφ : ContDiff ℝ ∞ φ) (z : Euc4) :
    Function.Bijective (fderiv ℝ (sw04APureShear φ) z) := by
  have h1 := ((sw04APureShearInv_contDiff hφ).differentiable (by simp) _).hasFDerivAt.comp z
    ((sw04APureShear_contDiff hφ).differentiable (by simp) z).hasFDerivAt
  have hid : sw04APureShearInv φ ∘ sw04APureShear φ = id := funext (sw04APureShear_leftInv φ)
  rw [hid] at h1
  have hcomp := h1.unique (hasFDerivAt_id z)
  have hinj : Function.Injective (fderiv ℝ (sw04APureShear φ) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    calc a = fderiv ℝ (sw04APureShearInv φ) _ (fderiv ℝ (sw04APureShear φ) z a) := by simpa using ha.symm
      _ = fderiv ℝ (sw04APureShearInv φ) _ (fderiv ℝ (sw04APureShear φ) z b) := by rw [hab]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma sw04APureShearInv_fderiv_bij {φ : Euc 2 → Euc 2} (hφ : ContDiff ℝ ∞ φ) (z : Euc4) :
    Function.Bijective (fderiv ℝ (sw04APureShearInv φ) z) := by
  have h1 := ((sw04APureShear_contDiff hφ).differentiable (by simp) _).hasFDerivAt.comp z
    ((sw04APureShearInv_contDiff hφ).differentiable (by simp) z).hasFDerivAt
  have hid : sw04APureShear φ ∘ sw04APureShearInv φ = id := funext (sw04APureShear_rightInv φ)
  rw [hid] at h1
  have hcomp := h1.unique (hasFDerivAt_id z)
  have hinj : Function.Injective (fderiv ℝ (sw04APureShearInv φ) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    calc a = fderiv ℝ (sw04APureShear φ) _ (fderiv ℝ (sw04APureShearInv φ) z a) := by simpa using ha.symm
      _ = fderiv ℝ (sw04APureShear φ) _ (fderiv ℝ (sw04APureShearInv φ) z b) := by rw [hab]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

def sw04A_precomp_reflW (A : Cdx25B2RegularAnnulus Euc4) (b_w : Bool) :
    Cdx25B2RegularAnnulus Euc4 :=
  let RW : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((tgReflX2D b_w).comp euc4SndCLM))
  have hRW_invol : ∀ z, RW (RW z) = z := fun z => by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    simp [RW, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_invol]
  have hRW_bij : Function.Bijective RW :=
    ⟨Function.LeftInverse.injective hRW_invol, Function.RightInverse.surjective hRW_invol⟩
  have hRW_ann : ∀ z ∈ cdx25B_annulus, RW z ∈ cdx25B_annulus := fun z hz => by
    have h1 : (euc4ToEuc2Prod (RW z)).1 = (euc4ToEuc2Prod z).1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have h2 : (euc4ToEuc2Prod (RW z)).2 = tgReflX2D b_w (euc4ToEuc2Prod z).2 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    exact ⟨by rw [h1]; exact hz.1, by rw [h1]; exact hz.2.1, by rw [h2, tgReflX2D_norm]; exact hz.2.2⟩
  { U := RW ⁻¹' A.U
    F := A.F ∘ RW
    hU := A.hU.preimage RW.continuous
    hSub := fun z hz => A.hSub (hRW_ann z hz)
    hcd := A.hcd.comp RW.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
    hbij := fun z hz => by
      rw [chartAt_self_eq]
      have hdA := ((contMDiffOn_iff_contDiffOn.mp A.hcd).contDiffAt (A.hU.mem_nhds hz)).differentiableAt (by simp)
      change Function.Bijective (fderiv ℝ (A.F ∘ RW) z)
      rw [fderiv_comp z hdA RW.differentiableAt, RW.fderiv]
      have hAb := A.hbij (RW z) hz; rw [chartAt_self_eq] at hAb
      exact hAb.comp hRW_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      hRW_bij.1 (A.hinj (hRW_ann z₁ hz₁) (hRW_ann z₂ hz₂) hEq) }

/-- **Pure-Shear Identity-`A` Straightening (`swPosGenus04A_pureShear_straighten_germ`)**. -/
theorem swPosGenus04A_pureShear_straighten_germ
    {H_loc : Euc4 → Euc4} {r_H : ℝ} (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ H_loc (Metric.ball (0 : Euc4) r_H))
    (hH0 : H_loc 0 = 0)
    (hH_bij : Function.Bijective (fderiv ℝ H_loc 0))
    (hTrans : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ H_loc 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    let ι₁ : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    let ι₂ : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
    let A : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ H_loc 0).comp ι₁)
    let eA : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hTrans.1) (LinearMap.range_eq_top.mpr hTrans.2)
    ∃ (φ_ext : Euc 2 → Euc 2) (b_w : Bool) (r_H'' : ℝ),
      ContDiff ℝ ∞ φ_ext ∧ φ_ext 0 = 0 ∧ 0 < r_H'' ∧
      (∀ z ∈ Metric.ball (0 : Euc4) r_H'',
        euc2ProdToEuc4 (eA.symm (euc4FstCLM z), tgReflX2D b_w (euc4SndCLM z)) ∈ Metric.ball (0 : Euc4) r_H) ∧
      (let H_ref : Euc4 → Euc4 := fun z =>
          tgSwap4D.toEquiv (sw04APureShear φ_ext
            (H_loc (euc2ProdToEuc4 (eA.symm (euc4FstCLM z), tgReflX2D b_w (euc4SndCLM z)))))
       ContDiffOn ℝ ∞ H_ref (Metric.ball (0 : Euc4) r_H'') ∧
       H_ref 0 = 0 ∧
       (∀ y : Euc 2, ‖y‖ < r_H'' → (euc4ToEuc2Prod (H_ref (euc2ProdToEuc4 (y, 0)))).2 = 0) ∧
       euc4FstCLM.comp ((fderiv ℝ H_ref 0).comp ι₁) = ContinuousLinearMap.id ℝ (Euc 2) ∧
       0 < det2D (euc4SndCLM.comp ((fderiv ℝ H_ref 0).comp ι₂))) := by
  intro ι₁ ι₂ A eA
  let H_sw : Euc4 → Euc4 := tgSwap4D.toEquiv ∘ H_loc
  have hHsw_cd : ContDiffOn ℝ ∞ H_sw (Metric.ball (0 : Euc4) r_H) :=
    tgSwap4D.contDiff_toFun.comp_contDiffOn hH_cd
  have hHsw0 : H_sw 0 = 0 := by
    dsimp only [H_sw]; rw [Function.comp_apply, hH0, ← sw04A_euc2ProdToEuc4_zero, tgSwap4D_apply]
  have hdH0 : DifferentiableAt ℝ H_loc 0 :=
    (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)
  have hHsw_bij : Function.Bijective (fderiv ℝ H_sw 0) := by
    rw [show H_sw = tgSwap4D.toEquiv ∘ H_loc from rfl,
      fderiv_comp 0 (tgSwap4D.contDiff_toFun.differentiable (by simp) _) hdH0]
    exact (tgSwap4D.bijective_fderiv _).comp hH_bij
  have hAsw_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_sw 0).comp ι₁)) := by
    have hEq : euc4FstCLM.comp ((fderiv ℝ H_sw 0).comp ι₁) = A := by
      have hsw0 : HasFDerivAt H_sw (fderiv ℝ H_sw 0) (ι₁ 0) := by
        rw [map_zero]
        exact ((hHsw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt
          (by simp)).hasFDerivAt
      have hh0 : HasFDerivAt H_loc (fderiv ℝ H_loc 0) (ι₁ 0) := by rw [map_zero]; exact hdH0.hasFDerivAt
      have hd1 : HasFDerivAt (euc4FstCLM ∘ H_sw ∘ ι₁) (euc4FstCLM.comp ((fderiv ℝ H_sw 0).comp ι₁)) 0 :=
        euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (hsw0.comp 0 ι₁.hasFDerivAt)
      have hd2 : HasFDerivAt (euc4SndCLM ∘ H_loc ∘ ι₁) A 0 :=
        euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hh0.comp 0 ι₁.hasFDerivAt)
      have hfun : (euc4FstCLM ∘ H_sw ∘ ι₁) = (euc4SndCLM ∘ H_loc ∘ ι₁) :=
        funext fun u => tgSwap4D_fst (H_loc (ι₁ u))
      rw [hfun] at hd1; exact hd1.unique hd2
    rw [hEq]; exact hTrans
  obtain ⟨S, r_H', hrH'0, hrH'_le, hS_fst, _, _, hSH0, hSH2_zero, _, _⟩ :=
    exists_local_vertical_straighten_germ hrH zero_lt_one hHsw_cd hHsw0 hHsw_bij hAsw_bij
  let φ_ext : Euc 2 → Euc 2 := fun w => euc4SndCLM (S.toEquiv.symm (euc2ProdToEuc4 (w, 0)))
  have hφ_cd : ContDiff ℝ ∞ φ_ext :=
    euc4SndCLM.contDiff.comp (S.contDiff_invFun.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)))
  have hφ0 : φ_ext 0 = 0 := by
    have hS0 : S.toEquiv 0 = 0 := by simpa only [Function.comp_apply, hHsw0] using hSH0
    have hsym0 : S.toEquiv.symm 0 = 0 :=
      (congrArg S.toEquiv.symm hS0.symm).trans (S.toEquiv.symm_apply_apply 0)
    dsimp only [φ_ext]; rw [sw04A_euc2ProdToEuc4_zero, hsym0, map_zero]
  have hφ_eq : ∀ q : Euc 2, ‖q‖ < r_H' →
      φ_ext (euc4SndCLM (H_loc (euc2ProdToEuc4 (q, 0)))) =
        (euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, 0)))).1 := fun q hq => by
    have h1 : (euc4ToEuc2Prod (S.toEquiv (H_sw (euc2ProdToEuc4 (q, 0))))).1 =
        euc4SndCLM (H_loc (euc2ProdToEuc4 (q, 0))) := by
      change euc4FstCLM (S.toEquiv (H_sw (euc2ProdToEuc4 (q, 0)))) = _
      rw [hS_fst]; exact tgSwap4D_fst _
    have h2 : (euc4ToEuc2Prod (S.toEquiv (H_sw (euc2ProdToEuc4 (q, 0))))).2 = 0 := hSH2_zero q hq
    have hSeq : S.toEquiv (H_sw (euc2ProdToEuc4 (q, 0))) =
        euc2ProdToEuc4 (euc4SndCLM (H_loc (euc2ProdToEuc4 (q, 0))), 0) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (S.toEquiv (H_sw (euc2ProdToEuc4 (q, 0))))]
      exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2)
    have hinv := congrArg S.toEquiv.symm hSeq
    rw [S.toEquiv.symm_apply_apply] at hinv
    dsimp only [φ_ext]; rw [← hinv]; exact tgSwap4D_snd _
  let r_H'' : ℝ := min r_H' (r_H' / (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1))
  have hrH''0 : 0 < r_H'' := lt_min hrH'0 (div_pos hrH'0 (by positivity))
  have hball_map : ∀ (b : Bool) (z : Euc4), z ∈ Metric.ball (0 : Euc4) r_H'' →
      euc2ProdToEuc4 (eA.symm (euc4FstCLM z), tgReflX2D b (euc4SndCLM z)) ∈ Metric.ball (0 : Euc4) r_H' :=
    fun b z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      have hsp := sw04A_norm_split z
      have hle1 : ‖eA.symm (euc4FstCLM z)‖ ≤ ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖z‖ :=
        (eA.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hsp.1 (norm_nonneg _))
      have hle2 : ‖tgReflX2D b (euc4SndCLM z)‖ ≤ ‖z‖ := by rw [tgReflX2D_norm]; exact hsp.2
      have hmul : r_H'' * (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) ≤ r_H' :=
        (le_div_iff₀ (by positivity : 0 < ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)).mp (min_le_right _ _)
      have hbound := sw04A_norm_prod (eA.symm (euc4FstCLM z)) (tgReflX2D b (euc4SndCLM z))
      nlinarith [norm_nonneg (eA.symm : Euc 2 →L[ℝ] Euc 2)]
  let Pre0 : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((eA.symm.toContinuousLinearMap.comp euc4FstCLM).prod euc4SndCLM)
  let Pre0Inv : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((A.comp euc4FstCLM).prod euc4SndCLM)
  have hPre0_bij : Function.Bijective Pre0 :=
    ⟨Function.LeftInverse.injective (g := Pre0Inv) fun z => by
      have h1 : Pre0Inv (Pre0 z) = euc2ProdToEuc4 (A (eA.symm (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2) := by
        change euc2ProdToEuc4 (A (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [h1, show A (eA.symm (euc4ToEuc2Prod z).1) = (euc4ToEuc2Prod z).1 from eA.apply_symm_apply _,
        Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod],
     Function.RightInverse.surjective (g := Pre0Inv) fun z => by
      have h1 : Pre0 (Pre0Inv z) = euc2ProdToEuc4 (eA.symm (A (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2) := by
        change euc2ProdToEuc4 (eA.symm (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [h1, show eA.symm (A (euc4ToEuc2Prod z).1) = (euc4ToEuc2Prod z).1 from eA.symm_apply_apply _,
        Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
  let H_flat : Euc4 → Euc4 := fun z => tgSwap4D.toEquiv (sw04APureShear φ_ext (H_loc (Pre0 z)))
  have hHflat_cd : ContDiffOn ℝ ∞ H_flat (Metric.ball (0 : Euc4) r_H'') :=
    tgSwap4D.contDiff_toFun.comp_contDiffOn
      ((sw04APureShear_contDiff hφ_cd).comp_contDiffOn
        (hH_cd.comp Pre0.contDiff.contDiffOn fun z hz =>
          Metric.ball_subset_ball hrH'_le (by
            have hm := hball_map true z hz
            have htr : tgReflX2D true (euc4SndCLM z) = euc4SndCLM z := by ext i; fin_cases i <;> simp [tgReflX2D]
            rwa [htr] at hm)))
  have hHflat_bij0 : Function.Bijective (fderiv ℝ H_flat 0) := by
    have hd1 : DifferentiableAt ℝ (sw04APureShear φ_ext) (H_loc (Pre0 0)) :=
      (sw04APureShear_contDiff hφ_cd).differentiable (by simp) _
    have hd2 : DifferentiableAt ℝ H_loc (Pre0 0) := by rw [map_zero]; exact hdH0
    have hd3 : DifferentiableAt ℝ tgSwap4D.toEquiv (sw04APureShear φ_ext (H_loc (Pre0 0))) :=
      tgSwap4D.contDiff_toFun.differentiable (by simp) _
    have h2 : DifferentiableAt ℝ (H_loc ∘ Pre0) 0 := hd2.comp 0 Pre0.differentiableAt
    have h12 : DifferentiableAt ℝ (sw04APureShear φ_ext ∘ (H_loc ∘ Pre0)) 0 := hd1.comp 0 h2
    have h123 : fderiv ℝ (tgSwap4D.toEquiv ∘ (sw04APureShear φ_ext ∘ (H_loc ∘ Pre0))) 0 =
        (fderiv ℝ tgSwap4D.toEquiv (sw04APureShear φ_ext (H_loc (Pre0 0)))).comp
          ((fderiv ℝ (sw04APureShear φ_ext) (H_loc (Pre0 0))).comp
            ((fderiv ℝ H_loc (Pre0 0)).comp Pre0)) := by
      rw [fderiv_comp (0 : Euc4) hd3 h12, fderiv_comp (0 : Euc4) hd1 h2,
        fderiv_comp (0 : Euc4) hd2 Pre0.differentiableAt, Pre0.fderiv]; rfl
    rw [show H_flat = tgSwap4D.toEquiv ∘ (sw04APureShear φ_ext ∘ (H_loc ∘ Pre0)) from rfl,
      h123, map_zero]
    exact (tgSwap4D.bijective_fderiv _).comp
      ((sw04APureShear_fderiv_bij hφ_cd _).comp (hH_bij.comp hPre0_bij))
  have hHflat_flat : ∀ y : Euc 2, ‖y‖ < r_H'' →
      (euc4ToEuc2Prod (H_flat (euc2ProdToEuc4 (y, 0)))).2 = 0 := fun y hy => by
    have hy' : ‖eA.symm y‖ < r_H' := by
      have hm := hball_map true (euc2ProdToEuc4 (y, 0)) (by
        rw [mem_ball_zero_iff]; exact (sw04A_norm_prod y 0).trans_lt (by simpa using hy))
      have h1 := (sw04A_norm_split (euc2ProdToEuc4 (eA.symm (euc4FstCLM (euc2ProdToEuc4 (y, 0))),
        tgReflX2D true (euc4SndCLM (euc2ProdToEuc4 (y, 0)))))).1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hfst : euc4FstCLM (euc2ProdToEuc4 (y, 0)) = y := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, 0))).1 = y; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hfst] at h1 hm; exact h1.trans_lt (mem_ball_zero_iff.mp hm)
    have hPrey : Pre0 (euc2ProdToEuc4 (y, 0)) = euc2ProdToEuc4 (eA.symm y, 0) := by
      simp [Pre0, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    change euc4SndCLM (tgSwap4D.toEquiv (sw04APureShear φ_ext (H_loc (Pre0 (euc2ProdToEuc4 (y, 0)))))) = 0
    rw [hPrey, tgSwap4D_snd]
    change (euc4ToEuc2Prod (sw04APureShear φ_ext (H_loc (euc2ProdToEuc4 (eA.symm y, 0))))).1 = 0
    dsimp only [sw04APureShear]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact sub_eq_zero.mpr (hφ_eq (eA.symm y) hy').symm
  have hdF0 : DifferentiableAt ℝ H_flat 0 :=
    (hHflat_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH''0))).differentiableAt (by simp)
  have hHflat_fst0 : euc4FstCLM.comp ((fderiv ℝ H_flat 0).comp ι₁) = ContinuousLinearMap.id ℝ (Euc 2) := by
    have hF0 : HasFDerivAt H_flat (fderiv ℝ H_flat 0) (ι₁ 0) := by rw [map_zero]; exact hdF0.hasFDerivAt
    have h1 : HasFDerivAt (euc4FstCLM ∘ H_flat ∘ ι₁)
        (euc4FstCLM.comp ((fderiv ℝ H_flat 0).comp ι₁)) 0 :=
      euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (hF0.comp 0 ι₁.hasFDerivAt)
    have h2 : HasFDerivAt (fun y : Euc 2 => euc4SndCLM (H_loc (euc2ProdToEuc4 (eA.symm y, 0))))
        (ContinuousLinearMap.id ℝ (Euc 2)) 0 := by
      have hH0' : HasFDerivAt H_loc (fderiv ℝ H_loc 0) (ι₁ (eA.symm 0)) := by
        rw [map_zero, map_zero]; exact hdH0.hasFDerivAt
      have hcomp := euc4SndCLM.hasFDerivAt.comp (0 : Euc 2)
        (hH0'.comp 0 (ι₁.hasFDerivAt.comp 0 eA.symm.toContinuousLinearMap.hasFDerivAt))
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
      exact eA.apply_symm_apply y
    have hfun : (euc4FstCLM ∘ H_flat ∘ ι₁) = fun y : Euc 2 => euc4SndCLM (H_loc (euc2ProdToEuc4 (eA.symm y, 0))) := by
      funext y; change euc4FstCLM (tgSwap4D.toEquiv (sw04APureShear φ_ext (H_loc (Pre0 (ι₁ y))))) = _
      rw [tgSwap4D_fst]
      have hPrey : Pre0 (ι₁ y) = euc2ProdToEuc4 (eA.symm y, 0) := by
        simp [Pre0, ι₁, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hPrey]; change (euc4ToEuc2Prod (sw04APureShear φ_ext (H_loc (euc2ProdToEuc4 (eA.symm y, 0))))).2 = _
      dsimp only [sw04APureShear]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [hfun] at h1; exact h1.unique h2
  have hHflat_du0 : euc4SndCLM.comp ((fderiv ℝ H_flat 0).comp ι₁) = 0 := by
    have hF0 : HasFDerivAt H_flat (fderiv ℝ H_flat 0) (ι₁ 0) := by rw [map_zero]; exact hdF0.hasFDerivAt
    have h1 : HasFDerivAt (fun y : Euc 2 => euc4SndCLM (H_flat (ι₁ y)))
        (euc4SndCLM.comp ((fderiv ℝ H_flat 0).comp ι₁)) 0 :=
      euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hF0.comp 0 ι₁.hasFDerivAt)
    have hev : (fun y : Euc 2 => euc4SndCLM (H_flat (ι₁ y))) =ᶠ[𝓝 (0 : Euc 2)] fun _ => (0 : Euc 2) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH''0)) fun y hy =>
        hHflat_flat y (mem_ball_zero_iff.mp hy)
    exact h1.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : Euc 2) (0 : Euc 2)).congr_of_eventuallyEq hev)
  have hCflat_bij : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ H_flat 0).comp ι₂)) := by
    have hinj : Function.Injective (euc4SndCLM.comp ((fderiv ℝ H_flat 0).comp ι₂)) := by
      rw [injective_iff_map_eq_zero]; intro w hw
      let u := -(euc4FstCLM (fderiv ℝ H_flat 0 (ι₂ w)))
      have hz0 : fderiv ℝ H_flat 0 (ι₁ u + ι₂ w) = 0 := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ H_flat 0 (ι₁ u + ι₂ w))]
        have hf : (euc4ToEuc2Prod (fderiv ℝ H_flat 0 (ι₁ u + ι₂ w))).1 = 0 := by
          change euc4FstCLM (fderiv ℝ H_flat 0 (ι₁ u + ι₂ w)) = 0
          rw [map_add, map_add]
          have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L u) hHflat_fst0
          change euc4FstCLM (fderiv ℝ H_flat 0 (ι₁ u)) = u at h1
          rw [h1]; dsimp only [u]; exact neg_add_cancel _
        have hs : (euc4ToEuc2Prod (fderiv ℝ H_flat 0 (ι₁ u + ι₂ w))).2 = 0 := by
          change euc4SndCLM (fderiv ℝ H_flat 0 (ι₁ u + ι₂ w)) = 0
          rw [map_add, map_add]
          have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L u) hHflat_du0
          change euc4SndCLM (fderiv ℝ H_flat 0 (ι₁ u)) = 0 at h1
          rw [h1, zero_add]; exact hw
        have hp : euc4ToEuc2Prod (fderiv ℝ H_flat 0 (ι₁ u + ι₂ w)) = (0, 0) := Prod.ext hf hs
        rw [hp]; exact sw04A_euc2ProdToEuc4_zero
      have harg0 := congrArg euc4SndCLM (hHflat_bij0.1 (hz0.trans (map_zero _).symm))
      rw [map_add, map_zero] at harg0
      have h1 : euc4SndCLM (ι₁ u) = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (ι₂ w) = w := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, w))).2 = w; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rwa [h1, h2, zero_add] at harg0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨b_w, hdetC⟩ := sw04A_exists_refl_det_pos hCflat_bij
  let RW : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((tgReflX2D b_w).comp euc4SndCLM))
  have hRW_norm (z : Euc4) : ‖RW z‖ = ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sw04A_norm_sq (RW z), sw04A_norm_sq z]
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D b_w (euc4ToEuc2Prod z).2))).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D b_w (euc4ToEuc2Prod z).2))).2‖ ^ 2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]
  refine ⟨φ_ext, b_w, r_H'', hφ_cd, hφ0, hrH''0,
    fun z hz => Metric.ball_subset_ball hrH'_le (hball_map b_w z hz), ?_⟩
  dsimp only
  have hHref_eq : (fun z : Euc4 => tgSwap4D.toEquiv (sw04APureShear φ_ext
      (H_loc (euc2ProdToEuc4 (eA.symm (euc4FstCLM z), tgReflX2D b_w (euc4SndCLM z)))))) = H_flat ∘ RW := by
    funext z; dsimp only [Function.comp_apply, H_flat]
    have hPR : Pre0 (RW z) = euc2ProdToEuc4 (eA.symm (euc4FstCLM z), tgReflX2D b_w (euc4SndCLM z)) := by
      simp [Pre0, RW, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hPR]
  rw [hHref_eq]
  have hfd_comp : fderiv ℝ (H_flat ∘ RW) 0 = (fderiv ℝ H_flat 0).comp RW := by
    rw [fderiv_comp 0 (by rw [map_zero]; exact hdF0) RW.differentiableAt, map_zero, RW.fderiv]
  refine ⟨hHflat_cd.comp RW.contDiff.contDiffOn fun z hz => by
      rw [mem_ball_zero_iff, hRW_norm]; exact mem_ball_zero_iff.mp hz,
    ?_, ?_, ?_, ?_⟩
  · change tgSwap4D.toEquiv (sw04APureShear φ_ext (H_loc (Pre0 (RW 0)))) = 0
    rw [map_zero, map_zero, hH0]
    dsimp only [sw04APureShear]; rw [sw04A_euc4ToEuc2Prod_zero, hφ0, sub_zero,
      tgSwap4D_apply, sw04A_euc2ProdToEuc4_zero]
  · intro y hy
    have hRW0 : RW (euc2ProdToEuc4 (y, 0)) = euc2ProdToEuc4 (y, 0) := by
      simp [RW, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    change (euc4ToEuc2Prod (H_flat (RW (euc2ProdToEuc4 (y, 0))))).2 = 0
    rw [hRW0]; exact hHflat_flat y hy
  · rw [hfd_comp]
    have hRW1 : RW.comp ι₁ = ι₁ := ContinuousLinearMap.ext fun y => by
      simp [RW, ι₁, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [ContinuousLinearMap.comp_assoc, hRW1]; exact hHflat_fst0
  · rw [hfd_comp]
    have hRW2 : RW.comp ι₂ = ι₂.comp (tgReflX2D b_w) := ContinuousLinearMap.ext fun w => by
      simp [RW, ι₂, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [ContinuousLinearMap.comp_assoc, hRW2, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc]
    exact hdetC

/-- **Tail Linearization & Derivative Bijectivity Ball (`swPosGenus04A_tail_linearization`)**. -/
theorem swPosGenus04A_tail_linearization
    {H_loc : Euc4 → Euc4} {r_H c_max : ℝ} (hrH : 0 < r_H) (hcmax : 0 < c_max)
    (hH_cd : ContDiffOn ℝ ∞ H_loc (Metric.ball (0 : Euc4) r_H))
    (hH0 : H_loc 0 = 0)
    (hH_bij : Function.Bijective (fderiv ℝ H_loc 0))
    (hTrans : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ H_loc 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    let ι₁ : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    let A : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ H_loc 0).comp ι₁)
    ∃ (r_fd r_lin M_v : ℝ),
      0 < r_fd ∧ 0 < r_lin ∧ r_lin ≤ r_fd / 4 ∧ r_lin ≤ r_H / 4 ∧ r_lin ≤ c_max ∧ 0 < M_v ∧
      (∀ x ∈ Metric.ball (0 : Euc4) r_fd, Function.Bijective (fderiv ℝ H_loc x)) ∧
      (∀ q v : Euc 2, ‖q‖ ≤ r_lin → ‖v‖ ≤ r_lin →
        ‖(euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, v)))).2 - A q‖ ≤ (1 / 512 : ℝ) * ‖A q‖ + M_v * ‖v‖) := by
  intro ι₁ A
  let eA : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hTrans.1) (LinearMap.range_eq_top.mpr hTrans.2)
  let eH : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ H_loc 0)
    (LinearMap.ker_eq_bot.mpr hH_bij.1) (LinearMap.range_eq_top.mpr hH_bij.2)
  have hfd_cont : ContinuousAt (fderiv ℝ H_loc) 0 :=
    (hH_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).continuousAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))
  let ε_lin : ℝ := min (1 / (2 * (‖(eH.symm : Euc4 →L[ℝ] Euc4)‖ + 1)))
    (1 / (512 * (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)))
  have hεlin0 : 0 < ε_lin := lt_min (by positivity) (by positivity)
  have hεlin1 : ε_lin ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]; linarith [norm_nonneg (eH.symm : Euc4 →L[ℝ] Euc4)])
  obtain ⟨r_fd, hrfd0, hrfd⟩ := Metric.continuousAt_iff.mp hfd_cont ε_lin hεlin0
  have hH_bij_fd : ∀ x ∈ Metric.ball (0 : Euc4) r_fd, Function.Bijective (fderiv ℝ H_loc x) := fun x hx => by
    have hd : ‖fderiv ℝ H_loc x - fderiv ℝ H_loc 0‖ < ε_lin := by simpa [dist_eq_norm] using hrfd hx
    have hεH : ε_lin * (‖(eH.symm : Euc4 →L[ℝ] Euc4)‖ + 1) ≤ 1 / 2 := by
      have h1 : ε_lin ≤ 1 / (2 * (‖(eH.symm : Euc4 →L[ℝ] Euc4)‖ + 1)) := min_le_left _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (‖(eH.symm : Euc4 →L[ℝ] Euc4)‖ + 1))).mp h1
      linarith
    have hinj : Function.Injective (fderiv ℝ H_loc x) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hv0 : ‖v‖ ≤ ‖(eH.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ H_loc 0 v‖ := by
        have h1 := eH.symm.toContinuousLinearMap.le_opNorm (fderiv ℝ H_loc 0 v)
        change ‖eH.symm (fderiv ℝ H_loc 0 v)‖ ≤ _ at h1
        rwa [show eH.symm (fderiv ℝ H_loc 0 v) = v from eH.symm_apply_apply v] at h1
      have hsub : ‖fderiv ℝ H_loc 0 v‖ ≤ ε_lin * ‖v‖ := by
        have h1 : fderiv ℝ H_loc 0 v = -(fderiv ℝ H_loc x - fderiv ℝ H_loc 0) v := by simp [hv]
        rw [h1, norm_neg]
        exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hd.le (norm_nonneg v))
      have hle : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        calc ‖v‖ ≤ ‖(eH.symm : Euc4 →L[ℝ] Euc4)‖ * (ε_lin * ‖v‖) :=
              hv0.trans (mul_le_mul_of_nonneg_left hsub (norm_nonneg _))
          _ ≤ ((‖(eH.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ε_lin) * ‖v‖ := by
              nlinarith [norm_nonneg (eH.symm : Euc4 →L[ℝ] Euc4), hεlin0, norm_nonneg v]
          _ ≤ (1 / 2 : ℝ) * ‖v‖ := by nlinarith [norm_nonneg v]
      exact norm_eq_zero.mp (by linarith [norm_nonneg v])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let r_lin : ℝ := min (r_fd / 4) (min (r_H / 4) c_max)
  have hrlin0 : 0 < r_lin := lt_min (by positivity) (lt_min (by positivity) hcmax)
  have hrlin_fd : r_lin ≤ r_fd / 4 := min_le_left _ _
  have hrlin_H4 : r_lin ≤ r_H / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hrlin_c : r_lin ≤ c_max := (min_le_right _ _).trans (min_le_right _ _)
  let M_v : ℝ := ‖fderiv ℝ H_loc 0‖ + 1
  have hMv0 : 0 < M_v := by dsimp only [M_v]; positivity
  have hfd_bd : ∀ x : Euc4, ‖x‖ ≤ 2 * r_lin →
      ‖fderiv ℝ H_loc x - fderiv ℝ H_loc 0‖ ≤ ε_lin ∧ ‖fderiv ℝ H_loc x‖ ≤ M_v := fun x hx => by
    have hlt : dist x 0 < r_fd := by rw [dist_zero_right]; linarith
    have hd : ‖fderiv ℝ H_loc x - fderiv ℝ H_loc 0‖ < ε_lin := by simpa [dist_eq_norm] using hrfd hlt
    refine ⟨hd.le, ?_⟩
    have h1 := norm_sub_norm_le (fderiv ℝ H_loc x) (fderiv ℝ H_loc 0)
    dsimp only [M_v]; linarith [hεlin1]
  refine ⟨r_fd, r_lin, M_v, hrfd0, hrlin0, hrlin_fd, hrlin_H4, hrlin_c, hMv0, hH_bij_fd, ?_⟩
  intro q v hq hv
  have hstep1 : ‖(euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, 0)))).2 - A q‖ ≤ (1 / 512 : ℝ) * ‖A q‖ := by
    let g : Euc 2 → Euc 2 := fun u => euc4SndCLM (H_loc (ι₁ u)) - A u
    have hfg : ∀ u ∈ segment ℝ (0 : Euc 2) q,
        HasFDerivAt g (euc4SndCLM.comp (((fderiv ℝ H_loc (ι₁ u)) - fderiv ℝ H_loc 0).comp ι₁)) u ∧
        ‖ι₁ u‖ ≤ r_lin := fun u hu => by
      obtain ⟨t, s, ht, hs, hts, rfl⟩ := hu
      rw [smul_zero, zero_add]
      have hun : ‖s • q‖ ≤ r_lin := by rw [norm_smul, Real.norm_of_nonneg hs]; nlinarith [norm_nonneg q]
      have hιn : ‖ι₁ (s • q)‖ ≤ r_lin := (sw04A_norm_prod _ 0).trans (by simpa using hun)
      have hιB : ι₁ (s • q) ∈ Metric.ball (0 : Euc4) r_H := mem_ball_zero_iff.mpr (by linarith)
      have hdH := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hιB)).differentiableAt (by simp)
      refine ⟨?_, hιn⟩
      have h1 := (euc4SndCLM.hasFDerivAt.comp (s • q) (hdH.hasFDerivAt.comp (s • q) ι₁.hasFDerivAt)).sub A.hasFDerivAt
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_); simp [A]
    have hconv := (convex_segment (0 : Euc 2) q).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := ε_lin)
      (fun u hu => (hfg u hu).1.differentiableAt)
      (fun u hu => by
        rw [(hfg u hu).1.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ hεlin0.le fun w => ?_
        have h1 := (sw04A_norm_split ((fderiv ℝ H_loc (ι₁ u) - fderiv ℝ H_loc 0) (ι₁ w))).2
        have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ H_loc (ι₁ u) - fderiv ℝ H_loc 0) (ι₁ w)
        have h3 : ‖ι₁ w‖ ≤ ‖w‖ := (sw04A_norm_prod w 0).trans (by simp)
        have h4 := (hfd_bd (ι₁ u) (by linarith [(hfg u hu).2])).1
        calc ‖euc4SndCLM ((fderiv ℝ H_loc (ι₁ u) - fderiv ℝ H_loc 0) (ι₁ w))‖
            ≤ ‖(fderiv ℝ H_loc (ι₁ u) - fderiv ℝ H_loc 0) (ι₁ w)‖ := h1
          _ ≤ ‖fderiv ℝ H_loc (ι₁ u) - fderiv ℝ H_loc 0‖ * ‖ι₁ w‖ := h2
          _ ≤ ε_lin * ‖w‖ := mul_le_mul h4 h3 (norm_nonneg _) hεlin0.le)
      (left_mem_segment ℝ 0 q) (right_mem_segment ℝ 0 q)
    have hg0 : g 0 = 0 := by simp [g, hH0]
    rw [hg0, sub_zero, sub_zero] at hconv
    have hq_bd : ‖q‖ ≤ ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖A q‖ := by
      have h1 := eA.symm.toContinuousLinearMap.le_opNorm (A q)
      change ‖eA.symm (A q)‖ ≤ _ at h1
      rwa [show eA.symm (A q) = q from eA.symm_apply_apply q] at h1
    have hε_mul : ε_lin * (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) ≤ 1 / 512 := by
      have h1 : ε_lin ≤ 1 / (512 * (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 512 * (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1))).mp h1
      linarith
    calc ‖(euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, 0)))).2 - A q‖
        ≤ ε_lin * ‖q‖ := hconv
      _ ≤ ε_lin * ((‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) * ‖A q‖) :=
          mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (A q)]) hεlin0.le
      _ = (ε_lin * (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) * ‖A q‖ := by ring
      _ ≤ (1 / 512 : ℝ) * ‖A q‖ := mul_le_mul_of_nonneg_right hε_mul (norm_nonneg _)
  have hstep2 : ‖(euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, v)))).2 -
      (euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, 0)))).2‖ ≤ M_v * ‖v‖ := by
    let h : Euc 2 → Euc 2 := fun w => euc4SndCLM (H_loc (euc2ProdToEuc4 (q, w)))
    let j : Euc 2 → Euc4 := fun w => euc2ProdToEuc4 (q, w)
    have hj_fd : ∀ w, HasFDerivAt j (euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))) w :=
      fun w => euc2ProdToEuc4CLM.hasFDerivAt.comp w ((hasFDerivAt_const q w).prodMk (hasFDerivAt_id w))
    have hfh : ∀ w ∈ segment ℝ (0 : Euc 2) v,
        HasFDerivAt h (euc4SndCLM.comp ((fderiv ℝ H_loc (j w)).comp
          (euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))) w ∧
        ‖j w‖ ≤ 2 * r_lin := fun w hw => by
      obtain ⟨t, s, ht, hs, hts, rfl⟩ := hw
      rw [smul_zero, zero_add]
      have hwn : ‖s • v‖ ≤ r_lin := by rw [norm_smul, Real.norm_of_nonneg hs]; nlinarith [norm_nonneg v]
      have hjn : ‖j (s • v)‖ ≤ 2 * r_lin := (sw04A_norm_prod q _).trans (by linarith)
      have hdH := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).differentiableAt (by simp)
      exact ⟨euc4SndCLM.hasFDerivAt.comp (s • v) (hdH.hasFDerivAt.comp (s • v) (hj_fd (s • v))), hjn⟩
    have hconv := (convex_segment (0 : Euc 2) v).norm_image_sub_le_of_norm_fderiv_le (f := h) (C := M_v)
      (fun w hw => (hfh w hw).1.differentiableAt)
      (fun w hw => by
        rw [(hfh w hw).1.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ hMv0.le fun dw => ?_
        have h1 := (sw04A_norm_split (fderiv ℝ H_loc (j w) (euc2ProdToEuc4 (0, dw)))).2
        have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ H_loc (j w)) (euc2ProdToEuc4 (0, dw))
        have h3 : ‖euc2ProdToEuc4 (0, dw)‖ ≤ ‖dw‖ := (sw04A_norm_prod 0 dw).trans (by simp)
        calc ‖euc4SndCLM (fderiv ℝ H_loc (j w) (euc2ProdToEuc4 (0, dw)))‖
            ≤ ‖fderiv ℝ H_loc (j w) (euc2ProdToEuc4 (0, dw))‖ := h1
          _ ≤ ‖fderiv ℝ H_loc (j w)‖ * ‖euc2ProdToEuc4 (0, dw)‖ := h2
          _ ≤ M_v * ‖dw‖ := mul_le_mul (hfd_bd _ (hfh w hw).2).2 h3 (norm_nonneg _) hMv0.le)
      (left_mem_segment ℝ 0 v) (right_mem_segment ℝ 0 v)
    change ‖h v - h 0‖ ≤ M_v * ‖v‖
    simpa only [sub_zero] using hconv
  calc ‖(euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, v)))).2 - A q‖
      = ‖((euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, v)))).2 - (euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, 0)))).2) +
          ((euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, 0)))).2 - A q)‖ := by congr 1; abel
    _ ≤ ‖(euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, v)))).2 - (euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, 0)))).2‖ +
        ‖(euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (q, 0)))).2 - A q‖ := norm_add_le _ _
    _ ≤ (1 / 512 : ℝ) * ‖A q‖ + M_v * ‖v‖ := by linarith

#print axioms swPosGenus04A_pureShear_straighten_germ
#print axioms swPosGenus04A_tail_linearization

end Poincare4DModern.Core
