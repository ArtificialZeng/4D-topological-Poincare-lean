/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA6_SimultaneousABBaseRooms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_SeamAB_ExactBaseToInSeamAndOwnBaseClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice A1: Lifted `#235` Quarter-Bends with Strict Open-Annulus Sign
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Bends4D`)

Compact (`≤ 18 KB`) Step 1 quarter-bend builder delivering:
1. `swFinal99B_step1_lifted_quarterBends_with_openSign`: single-crossing `(A_plus, A_minus)` with
   exact `s = 1` inner rims, verbatim `SwFinal_99B.hBend_outerRim` at `s = 3/2`, flank-strip
   bounds, `1 < ‖fst z‖ → ‖snd w‖ < 17/16`, and strict `cdx25B_openAnnulus` sign
   `(if isPos then 1 else -1) * (w 1 - swFinalSeamAB_s2Bend isPos) < 0`.
2. `swFinal99B_step1_allSlots_bends_of_flankDocks`: all-slots `A_bend : Bool × S2BPuncIdx Sel → RegA M`
   discharging verbatim `SwFinal_99B.hBend_outerRim` and all 5 conjuncts of `SwFinal_99B.hBend_geom`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section LiftedBendsOpenSign

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Single-crossing lifted quarter-bends `(A_plus, A_minus)` with exact `s = 1` / `s = 3/2` rims
and strict `cdx25B_openAnnulus` sign `(if isPos then 1 else -1) * (w 1 - swFinalSeamAB_s2Bend isPos) < 0`. -/
theorem swFinal99B_step1_lifted_quarterBends_with_openSign
    (Φ_sub : Euc4 → M)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub swFinalGroupA4Usub)
    (hΦ_bij : ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_inj : Set.InjOn Φ_sub swFinalGroupA4Usub)
    (σ_n : Bool) {scale dv_fac : ℝ} (hscale0 : 0 < scale) (hscale_le : scale ≤ 1 / 8192)
    (hdvf0 : 0 < dv_fac) (hdvf_le : dv_fac ≤ 1) :
    let s_sig : ℝ := if σ_n then 1 else -1
    let δ_r : ℝ := dv_fac * (scale / 9)
    ∃ A_plus A_minus : Cdx25B2RegularAnnulus M,
      Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) ∧
      (∀ q : attachingRegion,
        A_plus.F (handleToEuc4 q.1) = Φ_sub (WithLp.toLp 2 ![scale * q.1.2.1 0,
          1 / 2 + s_sig * δ_r * q.1.2.1 1, (17 / 16) * q.1.1.1 0, (17 / 16) * q.1.1.1 1])) ∧
      (∀ q : attachingRegion,
        A_minus.F (handleToEuc4 q.1) = Φ_sub (WithLp.toLp 2 ![scale * q.1.2.1 0,
          -(1 / 2) - s_sig * δ_r * q.1.2.1 1, -((17 / 16) * q.1.1.1 0), (17 / 16) * q.1.1.1 1])) ∧
      (∀ q : attachingRegion,
        A_plus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale * q.1.2.1 0, swFinalSeamAB_s2Bend true],
           (67 / 64 + s_sig * δ_r * q.1.2.1 1) • tgReflX2D true q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_minus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale * q.1.2.1 0, swFinalSeamAB_s2Bend false],
           (67 / 64 + s_sig * δ_r * q.1.2.1 1) • tgReflX2D false q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, A_plus.F z = Φ_sub w ∧
        3 / 8 < w 1 ∧ w 1 < 5 / 8 ∧ 1 < ‖euc4SndCLM w‖ ∧
        (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16) ∧
        (z ∈ cdx25B_openAnnulus → (1 : ℝ) * (w 1 - swFinalSeamAB_s2Bend true) < 0)) ∧
      (∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, A_minus.F z = Φ_sub w ∧
        -(5 / 8) < w 1 ∧ w 1 < -(3 / 8) ∧ 1 < ‖euc4SndCLM w‖ ∧
        (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16) ∧
        (z ∈ cdx25B_openAnnulus → (-1 : ℝ) * (w 1 - swFinalSeamAB_s2Bend false) < 0)) := by
  intro s_sig δ_r
  have hδr0 : 0 < δ_r := mul_pos hdvf0 (by positivity)
  have hδr_le : δ_r ≤ (1 / 64 : ℝ) / 4 := by dsimp only [δ_r]; nlinarith
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hs_sq : s_sig ^ 2 = 1 := by cases σ_n <;> norm_num [s_sig]
  obtain ⟨Ap_e, hAp_eq, hAp_in, hAp_out, hAp_bds⟩ := swBBPush_quarterBend_regularAnnulus
    (R_v := 67 / 64) (a := 1 / 64) (q₁ := scale) (δ_r := δ_r) (1 / 2) true
    (by norm_num) (by norm_num) (by norm_num) hscale0 hδr0 hδr_le
  obtain ⟨Am_e, hAm_eq, hAm_in, hAm_out, hAm_bds⟩ := swBBPush_quarterBend_regularAnnulus
    (R_v := 67 / 64) (a := 1 / 64) (q₁ := scale) (δ_r := δ_r) (-(1 / 2)) false
    (by norm_num) (by norm_num) (by norm_num) hscale0 hδr0 hδr_le
  let mkR (bU : Bool) : Euc4 ≃L[ℝ] Euc4 :=
    let su : ℝ := if bU then 1 else -1
    have hsu_sq : su ^ 2 = 1 := by cases bU <;> norm_num [su]
    { toFun := fun z => WithLp.toLp 2 ![su * z 0, z 1, z 2, s_sig * z 3]
      invFun := fun z => WithLp.toLp 2 ![su * z 0, z 1, z 2, s_sig * z 3]
      map_add' := fun x y => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun r x => by ext k; fin_cases k <;> simp <;> ring
      left_inv := fun z => by
        ext k; fin_cases k
        · change su * (su * z 0) = z 0; linear_combination z 0 * hsu_sq
        · rfl
        · rfl
        · change s_sig * (s_sig * z 3) = z 3; linear_combination z 3 * hs_sq
      right_inv := fun z => by
        ext k; fin_cases k
        · change su * (su * z 0) = z 0; linear_combination z 0 * hsu_sq
        · rfl
        · rfl
        · change s_sig * (s_sig * z 3) = z 3; linear_combination z 3 * hs_sq }
  have hmkR_norms (bU : Bool) (z : Euc4) :
      ‖euc4FstCLM (mkR bU z)‖ = ‖euc4FstCLM z‖ ∧ ‖euc4SndCLM (mkR bU z)‖ = ‖euc4SndCLM z‖ := by
    let su : ℝ := if bU then 1 else -1
    have hsu_sq : su ^ 2 = 1 := by cases bU <;> norm_num [su]
    constructor
    · have hsq : ‖euc4FstCLM (mkR bU z)‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
        rw [swMultiGlue05_fst_norm_sq, swMultiGlue05_fst_norm_sq]
        change (su * z 0) ^ 2 + (z 1) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2; linear_combination (z 0) ^ 2 * hsu_sq
      nlinarith [norm_nonneg (euc4FstCLM (mkR bU z)), norm_nonneg (euc4FstCLM z)]
    · have hsq : ‖euc4SndCLM (mkR bU z)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
        rw [swMultiGlue05_snd_norm_sq, swMultiGlue05_snd_norm_sq]
        change (z 2) ^ 2 + (s_sig * z 3) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2; linear_combination (z 3) ^ 2 * hs_sq
      nlinarith [norm_nonneg (euc4SndCLM (mkR bU z)), norm_nonneg (euc4SndCLM z)]
  have hmkR_ann (bU : Bool) : MapsTo (mkR bU) cdx25B_annulus cdx25B_annulus := fun z hz =>
    ⟨by change 1 ≤ ‖euc4FstCLM (mkR bU z)‖; rw [(hmkR_norms bU z).1]; exact hz.1,
     by change ‖euc4FstCLM (mkR bU z)‖ ≤ 3 / 2; rw [(hmkR_norms bU z).1]; exact hz.2.1,
     by change ‖euc4SndCLM (mkR bU z)‖ ≤ 1; rw [(hmkR_norms bU z).2]; exact hz.2.2⟩
  have hLift : ∀ (A_e : Cdx25B2RegularAnnulus Euc4) (s₂₀ : ℝ) (sgn_qb bU : Bool),
      A_e.F = swBBPushQuarterBendMap (67 / 64) (1 / 64) scale δ_r s₂₀ sgn_qb →
      |s₂₀| = 1 / 2 →
      s₂₀ + (if sgn_qb then (1 : ℝ) else -1) * (1 / 64) = swFinalSeamAB_s2Bend sgn_qb →
      (∀ z ∈ cdx25B_annulus, |A_e.F z 0| ≤ scale ∧ |A_e.F z 1 - s₂₀| ≤ (5 / 4 : ℝ) * (1 / 64) ∧
        67 / 64 - (1 / 64) / 4 ≤ ‖euc4SndCLM (A_e.F z)‖ ∧ ‖euc4SndCLM (A_e.F z)‖ ≤ 67 / 64 + 1 / 64) →
      ∃ A_M : Cdx25B2RegularAnnulus M,
        (∀ z : Euc4, A_M.F z = Φ_sub (A_e.F (mkR bU z))) ∧
        (∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, A_M.F z = Φ_sub w ∧
          |w 1 - s₂₀| ≤ 5 / 256 ∧ 1 < ‖euc4SndCLM w‖ ∧
          (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16) ∧
          (z ∈ cdx25B_openAnnulus → (if sgn_qb then (1 : ℝ) else -1) * (w 1 - swFinalSeamAB_s2Bend sgn_qb) < 0)) := by
    intro A_e s₂₀ sgn_qb bU hEqF hs₂₀ hs2B hBds
    have hInU (z : Euc4) (hz : z ∈ cdx25B_annulus) : A_e.F (mkR bU z) ∈ swFinalGroupA4Usub := by
      obtain ⟨h0, h1, _, hhi⟩ := hBds (mkR bU z) (hmkR_ann bU hz)
      have hs1 : |A_e.F (mkR bU z) 1| < 11 / 16 := by
        have htri := abs_add_le (A_e.F (mkR bU z) 1 - s₂₀) s₂₀
        rw [sub_add_cancel, hs₂₀] at htri; linarith
      exact ⟨by linarith, hs1, by linarith⟩
    let g_b : Euc4 → Euc4 := A_e.F ∘ mkR bU
    let U_g : Set Euc4 := (mkR bU) ⁻¹' A_e.U
    have hUg_open : IsOpen U_g := A_e.hU.preimage (mkR bU).continuous
    have hg_cd : ContDiffOn ℝ ∞ g_b U_g :=
      (contMDiffOn_iff_contDiffOn.mp A_e.hcd).comp (mkR bU).contDiff.contDiffOn (fun _ hz => hz)
    have hg_bij (z : Euc4) (hz : z ∈ U_g) : Function.Bijective (fderiv ℝ g_b z) := by
      have hAd : DifferentiableAt ℝ A_e.F (mkR bU z) :=
        ((contMDiffOn_iff_contDiffOn.mp A_e.hcd).differentiableOn (by simp)).differentiableAt (A_e.hU.mem_nhds hz)
      change Function.Bijective (fderiv ℝ (A_e.F ∘ mkR bU) z)
      rw [fderiv_comp z hAd (mkR bU).differentiableAt]
      have h1 : Function.Bijective (fderiv ℝ A_e.F (mkR bU z)) := by
        simpa [chartAt_self_eq] using A_e.hbij (mkR bU z) hz
      have h2 : Function.Bijective (fderiv ℝ (mkR bU) z) := by
        rw [(mkR bU).hasFDerivAt.fderiv]; exact (mkR bU).bijective
      exact h1.comp h2
    obtain ⟨hW_open, hComp_cd, hComp_bij⟩ := cdx25B2_precomp_regular hUg_open hU_open hΦ_cd hΦ_bij hg_cd hg_bij
    refine ⟨⟨U_g ∩ g_b ⁻¹' swFinalGroupA4Usub, Φ_sub ∘ g_b, hW_open,
      fun z hz => ⟨A_e.hSub (hmkR_ann bU hz), hInU z hz⟩, hComp_cd, hComp_bij,
      fun z₁ hz₁ z₂ hz₂ hEq => (mkR bU).injective
        (A_e.hinj (hmkR_ann bU hz₁) (hmkR_ann bU hz₂) (hΦ_inj (hInU z₁ hz₁) (hInU z₂ hz₂) hEq))⟩,
      fun _ => rfl, fun z hz => ?_⟩
    obtain ⟨_, h1, hlo, _⟩ := hBds (mkR bU z) (hmkR_ann bU hz)
    have hn1 : |(euc4SndCLM (mkR bU z)) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM (mkR bU z)) 1).trans
        (by rw [(hmkR_norms bU z).2]; exact hz.2.2)
    have hrb_pos : 0 < (1 / 64 : ℝ) - δ_r * (euc4SndCLM (mkR bU z)) 1 := by
      nlinarith [(abs_le.mp hn1).1, (abs_le.mp hn1).2]
    refine ⟨A_e.F (mkR bU z), hInU z hz, rfl, by linarith, by linarith, fun hgt => ?_, fun hopen => ?_⟩
    · rw [hEqF]; unfold swBBPushQuarterBendMap
      have hρ_gt : 1 < ‖euc4FstCLM (mkR bU z)‖ := by rw [(hmkR_norms bU z).1]; exact hgt
      have hρ_le : ‖euc4FstCLM (mkR bU z)‖ ≤ 3 / 2 := by rw [(hmkR_norms bU z).1]; exact hz.2.1
      have hsin_pos : 0 < Real.sin (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
      have hrad_nn : 0 ≤ (67 / 64 + 1 / 64 : ℝ) -
          ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) * Real.sin (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1)) := by
        nlinarith [Real.sin_le_one (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1)), (abs_le.mp hn1).1, (abs_le.mp hn1).2]
      have hunit : ‖‖euc4FstCLM (mkR bU z)‖⁻¹ • euc4FstCLM (mkR bU z)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
      have hsnd_eq : euc4SndCLM (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale * (euc4SndCLM (mkR bU z)) 0,
            s₂₀ + (if sgn_qb then (1 : ℝ) else -1) * ((1 / 64) - ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
              Real.cos (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1)))],
           ((67 / 64 + 1 / 64) - ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
             Real.sin (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1))) •
             (‖euc4FstCLM (mkR bU z)‖⁻¹ • euc4FstCLM (mkR bU z)))) =
          ((67 / 64 + 1 / 64) - ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
             Real.sin (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1))) •
             (‖euc4FstCLM (mkR bU z)‖⁻¹ • euc4FstCLM (mkR bU z)) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hsnd_eq, norm_smul, Real.norm_of_nonneg hrad_nn, hunit, mul_one]; nlinarith
    · rw [hEqF, ← hs2B]; unfold swBBPushQuarterBendMap
      have hρ_ge : 1 ≤ ‖euc4FstCLM (mkR bU z)‖ := by rw [(hmkR_norms bU z).1]; exact hopen.1
      have hρ_lt : ‖euc4FstCLM (mkR bU z)‖ < 3 / 2 := by rw [(hmkR_norms bU z).1]; exact hopen.2.1
      have hcos_pos : 0 < Real.cos (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1)) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have hsdir_sq : (if sgn_qb then (1 : ℝ) else -1) ^ 2 = 1 := by cases sgn_qb <;> norm_num
      have h1eq : (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale * (euc4SndCLM (mkR bU z)) 0,
            s₂₀ + (if sgn_qb then (1 : ℝ) else -1) * ((1 / 64) - ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
              Real.cos (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1)))],
           ((67 / 64 + 1 / 64) - ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
             Real.sin (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1))) •
             (‖euc4FstCLM (mkR bU z)‖⁻¹ • euc4FstCLM (mkR bU z)))) 1 =
          s₂₀ + (if sgn_qb then (1 : ℝ) else -1) * ((1 / 64) - ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
            Real.cos (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1))) := rfl
      rw [h1eq]
      have hprod : (if sgn_qb then (1 : ℝ) else -1) *
          (s₂₀ + (if sgn_qb then (1 : ℝ) else -1) * ((1 / 64) - ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
            Real.cos (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1))) -
            (s₂₀ + (if sgn_qb then (1 : ℝ) else -1) * (1 / 64))) =
          -(((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
            Real.cos (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1))) := by
        linear_combination -(((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
          Real.cos (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1))) * hsdir_sq
      rw [hprod]; nlinarith
  obtain ⟨A_plus, hAp_F, hAp_props⟩ :=
    hLift Ap_e (1 / 2) true true hAp_eq (by norm_num) (by norm_num [swFinalSeamAB_s2Bend]) hAp_bds
  obtain ⟨A_minus, hAm_F, hAm_props⟩ :=
    hLift Am_e (-(1 / 2)) false false hAm_eq (by norm_num) (by norm_num [swFinalSeamAB_s2Bend]) hAm_bds
  have hqR (bU : Bool) (q : attachingRegion) :
      let su : ℝ := if bU then 1 else -1
      have hsu_sq : su ^ 2 = 1 := by cases bU <;> norm_num [su]
      ∃ q' : attachingRegion,
        q'.1.1.1 = WithLp.toLp 2 ![su * q.1.1.1 0, q.1.1.1 1] ∧
        q'.1.2.1 = WithLp.toLp 2 ![q.1.2.1 0, s_sig * q.1.2.1 1] ∧
        mkR bU (handleToEuc4 q.1) = handleToEuc4 q'.1 ∧
        mkR bU (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 ((3 / 2 : ℝ) • q'.1.1.1, q'.1.2.1) := by
    intro su hsu_sq
    have hu_n : ‖(WithLp.toLp 2 ![su * q.1.1.1 0, q.1.1.1 1] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![su * q.1.1.1 0, q.1.1.1 1] : Euc 2)‖ ^ 2 = ‖q.1.1.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        linear_combination (q.1.1.1 0) ^ 2 * hsu_sq
      rw [mem_sphere_zero_iff_norm.mp q.2] at hsq
      nlinarith [norm_nonneg (WithLp.toLp 2 ![su * q.1.1.1 0, q.1.1.1 1] : Euc 2)]
    have hv_le : ‖(WithLp.toLp 2 ![q.1.2.1 0, s_sig * q.1.2.1 1] : Euc 2)‖ ≤ 1 := by
      have hsq : ‖(WithLp.toLp 2 ![q.1.2.1 0, s_sig * q.1.2.1 1] : Euc 2)‖ ^ 2 = ‖q.1.2.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        linear_combination (q.1.2.1 1) ^ 2 * hs_sq
      have hv1 : ‖q.1.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2.2
      nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1.2.1 0, s_sig * q.1.2.1 1] : Euc 2), norm_nonneg q.1.2.1]
    refine ⟨⟨(⟨_, mem_closedBall_zero_iff.mpr hu_n.le⟩, ⟨_, mem_closedBall_zero_iff.mpr hv_le⟩),
      mem_sphere_zero_iff_norm.mpr hu_n⟩, rfl, rfl, by ext k; fin_cases k <;> rfl, by
      ext k; fin_cases k
      · change su * ((3 / 2) * q.1.1.1 0) = (3 / 2) * (su * q.1.1.1 0); ring
      · rfl
      · rfl
      · rfl⟩
  refine ⟨A_plus, A_minus, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨w₁, hw₁U, hw₁E, hw₁1, _, _, _⟩ := hAp_props z₁ hz₁
    obtain ⟨w₂, hw₂U, hw₂E, hw₂1, _, _, _⟩ := hAm_props z₂ hz₂
    have h1 := congrArg (fun x : Euc4 => x 1) (hΦ_inj hw₁U hw₂U (hw₁E.symm.trans (hEq.symm.trans hw₂E)))
    linarith [(abs_le.mp hw₁1).1, (abs_le.mp hw₂1).2]
  · intro q; obtain ⟨q', hq'u, hq'v, hRq, _⟩ := hqR true q
    rw [hAp_F, hRq, hAp_in q']; congr 1; ext k; fin_cases k
    · change scale * q'.1.2.1 0 = scale * q.1.2.1 0; rw [hq'v]; rfl
    · change 1 / 2 + (1 : ℝ) * δ_r * q'.1.2.1 1 = 1 / 2 + s_sig * δ_r * q.1.2.1 1
      rw [hq'v]; change 1 / 2 + (1 : ℝ) * δ_r * (s_sig * q.1.2.1 1) = _; ring
    · change (67 / 64 + 1 / 64 : ℝ) * q'.1.1.1 0 = (17 / 16 : ℝ) * q.1.1.1 0
      rw [hq'u]; change (67 / 64 + 1 / 64 : ℝ) * ((1 : ℝ) * q.1.1.1 0) = _; ring
    · change (67 / 64 + 1 / 64 : ℝ) * q'.1.1.1 1 = (17 / 16 : ℝ) * q.1.1.1 1
      rw [hq'u]; change (67 / 64 + 1 / 64 : ℝ) * q.1.1.1 1 = _; ring
  · intro q; obtain ⟨q', hq'u, hq'v, hRq, _⟩ := hqR false q
    rw [hAm_F, hRq, hAm_in q']; congr 1; ext k; fin_cases k
    · change scale * q'.1.2.1 0 = scale * q.1.2.1 0; rw [hq'v]; rfl
    · change -(1 / 2) + (-1 : ℝ) * δ_r * q'.1.2.1 1 = -(1 / 2) - s_sig * δ_r * q.1.2.1 1
      rw [hq'v]; change -(1 / 2) + (-1 : ℝ) * δ_r * (s_sig * q.1.2.1 1) = _; ring
    · change (67 / 64 + 1 / 64 : ℝ) * q'.1.1.1 0 = -((17 / 16 : ℝ) * q.1.1.1 0)
      rw [hq'u]; change (67 / 64 + 1 / 64 : ℝ) * ((-1 : ℝ) * q.1.1.1 0) = _; ring
    · change (67 / 64 + 1 / 64 : ℝ) * q'.1.1.1 1 = (17 / 16 : ℝ) * q.1.1.1 1
      rw [hq'u]; change (67 / 64 + 1 / 64 : ℝ) * q.1.1.1 1 = _; ring
  · intro q; obtain ⟨q', hq'u, hq'v, _, hRq⟩ := hqR true q
    rw [hAp_F, hRq, hAp_out q']; congr 1; ext k; fin_cases k
    · change scale * q'.1.2.1 0 = scale * q.1.2.1 0; rw [hq'v]; rfl
    · change 1 / 2 + (1 : ℝ) * (1 / 64) = swFinalSeamAB_s2Bend true; norm_num [swFinalSeamAB_s2Bend]
    · change (67 / 64 + δ_r * q'.1.2.1 1) * q'.1.1.1 0 =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * (tgReflX2D true q.1.1.1) 0
      rw [hq'u, hq'v]; change (67 / 64 + δ_r * (s_sig * q.1.2.1 1)) * ((1 : ℝ) * q.1.1.1 0) =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * q.1.1.1 0; ring
    · change (67 / 64 + δ_r * q'.1.2.1 1) * q'.1.1.1 1 =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * (tgReflX2D true q.1.1.1) 1
      rw [hq'u, hq'v]; change (67 / 64 + δ_r * (s_sig * q.1.2.1 1)) * q.1.1.1 1 =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * q.1.1.1 1; ring
  · intro q; obtain ⟨q', hq'u, hq'v, _, hRq⟩ := hqR false q
    rw [hAm_F, hRq, hAm_out q']; congr 1; ext k; fin_cases k
    · change scale * q'.1.2.1 0 = scale * q.1.2.1 0; rw [hq'v]; rfl
    · change -(1 / 2) + (-1 : ℝ) * (1 / 64) = swFinalSeamAB_s2Bend false; norm_num [swFinalSeamAB_s2Bend]
    · change (67 / 64 + δ_r * q'.1.2.1 1) * q'.1.1.1 0 =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * (tgReflX2D false q.1.1.1) 0
      rw [hq'u, hq'v]
      change (67 / 64 + δ_r * (s_sig * q.1.2.1 1)) * ((-1 : ℝ) * q.1.1.1 0) =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * (-(q.1.1.1 0)); ring
    · change (67 / 64 + δ_r * q'.1.2.1 1) * q'.1.1.1 1 =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * (tgReflX2D false q.1.1.1) 1
      rw [hq'u, hq'v]
      change (67 / 64 + δ_r * (s_sig * q.1.2.1 1)) * q.1.1.1 1 =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * q.1.1.1 1; ring
  · intro z hz
    obtain ⟨w, hwU, hwE, hw1, hlo, hhi, hop⟩ := hAp_props z hz
    exact ⟨w, hwU, hwE, by linarith [(abs_le.mp hw1).1], by linarith [(abs_le.mp hw1).2], hlo, hhi, hop⟩
  · intro z hz
    obtain ⟨w, hwU, hwE, hw1, hlo, hhi, hop⟩ := hAm_props z hz
    exact ⟨w, hwU, hwE, by linarith [(abs_le.mp hw1).1], by linarith [(abs_le.mp hw1).2], hlo, hhi, hop⟩

end LiftedBendsOpenSign

section AllSlotsBends

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- **All-Slots `#235` Quarter-Bends (`swFinal99B_step1_allSlots_bends_of_flankDocks`)**:
Builds `A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M` from any flank-clear dock family
`Φ_sub`, discharging exact `s = 1` inner rims, verbatim `SwFinal_99B.hBend_outerRim`, and all 5
conjuncts of verbatim `SwFinal_99B.hBend_geom`! -/
theorem swFinal99B_step1_allSlots_bends_of_flankDocks
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {Z_extra : Set M} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (hΦ_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub)
    (hΦ_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z))
    (hΦ_inj : ∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub)
    (hΦ_pw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub))
    (hΦ_lf : LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub))
    (hFlankSlot : ∀ (i : Bool × S2BPuncIdx Sel), ∀ z ∈ swFinalGroupA4Usub,
      3 / 8 ≤ |z 1| → |z 1| ≤ 5 / 8 → 1 < ‖euc4SndCLM z‖ →
      Φ_sub i.2 z ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧
      Φ_sub i.2 z ∉ swFinalE1ThinDonorUnion R ∪ Z_extra)
    (σ_n : S2BPuncIdx Sel → Bool) (scale dv_fac : S2BPuncIdx Sel → ℝ)
    (hscale0 : ∀ p, 0 < scale p) (hscale_le : ∀ p, scale p ≤ 1 / 8192)
    (hdvf0 : ∀ p, 0 < dv_fac p) (hdvf_le : ∀ p, dv_fac p ≤ 1) :
    ∃ A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      (∀ (p : S2BPuncIdx Sel) (q : attachingRegion),
        let s_sig : ℝ := if σ_n p then 1 else -1
        let δ_r : ℝ := dv_fac p * (scale p / 9)
        (A_bend (true, p)).F (handleToEuc4 q.1) = Φ_sub p (WithLp.toLp 2 ![scale p * q.1.2.1 0,
          1 / 2 + s_sig * δ_r * q.1.2.1 1, (17 / 16) * q.1.1.1 0, (17 / 16) * q.1.1.1 1]) ∧
        (A_bend (false, p)).F (handleToEuc4 q.1) = Φ_sub p (WithLp.toLp 2 ![scale p * q.1.2.1 0,
          -(1 / 2) - s_sig * δ_r * q.1.2.1 1, -((17 / 16) * q.1.1.1 0), (17 / 16) * q.1.1.1 1])) ∧
      (∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
        (A_bend i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub i.2 (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale i.2 * q.1.2.1 0, swFinalSeamAB_s2Bend i.1],
           (67 / 64 + (if σ_n i.2 then (1 : ℝ) else -1) * (dv_fac i.2 * (scale i.2 / 9)) * q.1.2.1 1) •
             tgReflX2D i.1 q.1.1.1))) ∧
      Pairwise (Disjoint on fun i => (A_bend i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A_bend i).F '' cdx25B_annulus) ∧
      (∀ i, (A_bend i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) ∧
      (∀ i, Disjoint ((A_bend i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R ∪ Z_extra)) ∧
      (∀ i, ∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, (A_bend i).F z = Φ_sub i.2 w ∧
        (if i.1 then 3 / 8 < w 1 ∧ w 1 < 5 / 8 else -(5 / 8) < w 1 ∧ w 1 < -(3 / 8)) ∧
        1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16) ∧
        (z ∈ cdx25B_openAnnulus → (if i.1 then (1 : ℝ) else -1) * (w 1 - swFinalSeamAB_s2Bend i.1) < 0)) := by
  classical
  have hEx (p : S2BPuncIdx Sel) := swFinal99B_step1_lifted_quarterBends_with_openSign
    (Φ_sub p) (hΦ_cd p) (hΦ_bij p) (hΦ_inj p) (σ_n p) (hscale0 p) (hscale_le p) (hdvf0 p) (hdvf_le p)
  choose A_plus A_minus hdisj hinP hinM houtP houtM hP hM using hEx
  let A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M := fun i => if i.1 then A_plus i.2 else A_minus i.2
  have hPt (i : Bool × S2BPuncIdx Sel) (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      ∃ w ∈ swFinalGroupA4Usub, (A_bend i).F z = Φ_sub i.2 w ∧
        (if i.1 then 3 / 8 < w 1 ∧ w 1 < 5 / 8 else -(5 / 8) < w 1 ∧ w 1 < -(3 / 8)) ∧
        1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16) ∧
        (z ∈ cdx25B_openAnnulus → (if i.1 then (1 : ℝ) else -1) * (w 1 - swFinalSeamAB_s2Bend i.1) < 0) := by
    rcases i with ⟨b, p⟩; cases b
    · obtain ⟨w, hwU, hE, h1, h2, hs, hlt, hop⟩ := hM p z hz
      exact ⟨w, hwU, hE, ⟨h1, h2⟩, hs, hlt, hop⟩
    · obtain ⟨w, hwU, hE, h1, h2, hs, hlt, hop⟩ := hP p z hz
      exact ⟨w, hwU, hE, ⟨h1, h2⟩, hs, hlt, hop⟩
  have hSub (i : Bool × S2BPuncIdx Sel) : (A_bend i).F '' cdx25B_annulus ⊆ Φ_sub i.2 '' swFinalGroupA4Usub := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hwU, hE, _⟩ := hPt i z hz; exact ⟨w, hwU, hE.symm⟩
  refine ⟨A_bend, fun p q => ⟨hinP p q, hinM p q⟩, fun i q => by rcases i with ⟨b, p⟩; cases b; exact houtM p q; exact houtP p q,
    ?_, ?_, ?_, ?_, hPt⟩
  · rintro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ hne
    by_cases hp : p₁ = p₂
    · subst hp; cases b₁ <;> cases b₂
      · exact (hne rfl).elim
      · exact (hdisj p₁).symm
      · exact hdisj p₁
      · exact (hne rfl).elim
    · exact (hΦ_pw hp).mono (hSub (b₁, p₁)) (hSub (b₂, p₂))
  · intro m; obtain ⟨V, hV, hF⟩ := hΦ_lf m
    exact ⟨V, hV, ((Set.finite_univ (α := Bool)).prod hF).subset fun i ⟨z, hzB, hzV⟩ =>
      ⟨Set.mem_univ _, ⟨z, hSub i hzB, hzV⟩⟩⟩
  · rintro i _ ⟨z, hz, rfl⟩
    obtain ⟨w, hwU, hE, hw1, hgt1, _, _⟩ := hPt i z hz
    have habs : 3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8 := by
      cases hb : i.1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hw1
      · rw [abs_of_neg (by linarith [hw1.2])]; exact ⟨by linarith [hw1.2], by linarith [hw1.1]⟩
      · rw [abs_of_pos (by linarith [hw1.1])]; exact ⟨hw1.1.le, hw1.2.le⟩
    rw [hE]; exact (hFlankSlot i w hwU habs.1 habs.2 hgt1).1
  · intro i; rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hDZ
    obtain ⟨w, hwU, hE, hw1, hgt1, _, _⟩ := hPt i z hz
    have habs : 3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8 := by
      cases hb : i.1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hw1
      · rw [abs_of_neg (by linarith [hw1.2])]; exact ⟨by linarith [hw1.2], by linarith [hw1.1]⟩
      · rw [abs_of_pos (by linarith [hw1.1])]; exact ⟨hw1.1.le, hw1.2.le⟩
    rw [hE] at hDZ; exact (hFlankSlot i w hwU habs.1 habs.2 hgt1).2 hDZ

end AllSlotsBends

#print axioms Poincare4DModern.Core.swFinal99B_step1_lifted_quarterBends_with_openSign
#print axioms Poincare4DModern.Core.swFinal99B_step1_allSlots_bends_of_flankDocks

end Poincare4DModern.Core
