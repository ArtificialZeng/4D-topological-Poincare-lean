/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_SeamAB_ExactBaseToInSeamAndOwnBaseClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 Exit Angles & General-`dv_fac` Adapter Lift (`SwFinal_InstB_03A1`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A1_ExitAnglesAndAdapter4D`)

Compact (`≤ 16 KB`), `SwFinal_99B`-independent slice 1 of Step-2 adapter/splice assembly:
1. `swFinalInstB03A_rotAngle_eq_of_abs_lt_pi` & `swFinalInstB03A_dist_sq_rot_e0`: exact `(-π, π)` angle helpers.
2. `swFinalInstB03A_exitAngles_and_noBack`: derives all `SwP1Wire_03C3` exit-angle & `hNoBack` bounds
   from Step-1 `(t_p, lam)` across all 4 cases (`A±, B±`).
3. `swFinalInstB03A_lift_adapter_generalDv`: lifts `swFinalSeamAB_euc4_bendToWire_adapter` for
   arbitrary `dv_fac ∈ (0, 1]` matching `SwFinal_99B.SwFinal99BStep1InstAPack.hBend_outerRim` at `s = 1`
   and `swFinalSeamAB_precomp_wire_scaleAndFlank` at `s = 3/2`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ExitAnglesAndAdapter

lemma swFinalInstB03A_rotAnti_sub (α : ℝ) :
    rotAngle2D α torusAntiE0 = rotAngle2D (α - Real.pi) torusBaseE0 := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_sub, Real.sin_sub]

lemma swFinalInstB03A_rotAnti_add (α : ℝ) :
    rotAngle2D α torusAntiE0 = rotAngle2D (α + Real.pi) torusBaseE0 := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add, Real.sin_add]

lemma swFinalInstB03A_rotAngle_eq_of_abs_lt_pi {a b : ℝ} (ha : |a| < Real.pi) (hb : |b| < Real.pi)
    (hEq : rotAngle2D a torusBaseE0 = rotAngle2D b torusBaseE0) : a = b := by
  have hcos : Real.cos a = Real.cos b := by
    have h0 := congrArg (fun v : Euc 2 => v 0) hEq
    simpa [sub24Prot_rotAngle2D_e0_eq] using h0
  have hsin : Real.sin a = Real.sin b := by
    have h1 := congrArg (fun v : Euc 2 => v 1) hEq
    simpa [sub24Prot_rotAngle2D_e0_eq] using h1
  have hc1 : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq b
  by_contra hne
  have hd0 : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hd2 : |a - b| < 2 * Real.pi := by
    rcases abs_lt.mp ha with ⟨ha1, ha2⟩; rcases abs_lt.mp hb with ⟨hb1, hb2⟩
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcos_abs : Real.cos |a - b| = 1 := by
    rcases le_or_gt 0 (a - b) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cos_neg]; exact hc1
  by_cases hle : |a - b| ≤ Real.pi
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hd0.le, hle⟩ hd0
    rw [Real.cos_zero, hcos_abs] at hlt; linarith
  · push Not at hle
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩
      (by linarith : (0 : ℝ) < 2 * Real.pi - |a - b|)
    have hce : Real.cos (2 * Real.pi - |a - b|) = Real.cos |a - b| := by
      rw [← Real.cos_neg, neg_sub, Real.cos_sub_two_pi]
    rw [Real.cos_zero, hce, hcos_abs] at hlt; linarith

lemma swFinalInstB03A_dist_sq_rot_e0 (α : ℝ) :
    ‖rotAngle2D α torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos α := by
  rw [sub24Prot_rotAngle2D_e0_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, sub_zero]
  have hcs := Real.cos_sq_add_sin_sq α
  nlinarith

/-- All `SwP1Wire_03C3` exit-angle bounds (`hθ_lo`, `hθ_hi`, `hφ_lt`, `hNoBack`) from Step-1 `(t_p, lam)`. -/
theorem swFinalInstB03A_exitAngles_and_noBack
    (isB isPos : Bool) {t_p lam : ℝ} (hlam0 : 0 < lam)
    (ht : if isB then -(5 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(1 / 4)) :
    let θ_exit := swFinalSeamAB_thetaExit isB isPos t_p;
    let φ_exit := swFinalSeamAB_phiExit isB isPos t_p;
    -Real.pi + 3 / 8 ≤ θ_exit ∧ θ_exit ≤ 7 / 16 ∧
    |φ_exit| < Real.pi - 1 / 4 ∧
    (isB = false → (isPos = true → φ_exit ≤ -(3 / 4)) ∧ (isPos = false → (3 / 4) ≤ φ_exit)) ∧
    (isB = true → (isPos = true → θ_exit ≤ -(3 / 4)) ∧
      (isPos = false → -(1 / 2) ≤ θ_exit ∧ (3 / 4) ≤ |φ_exit|)) := by
  have ht_lo : if isB then -(5 / 4 : ℝ) ≤ t_p else -(3 / 4 : ℝ) ≤ t_p := by
    cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> linarith
  have ht_hi : if isB then t_p ≤ -(3 / 4 : ℝ) else t_p ≤ -(1 / 4 : ℝ) := by
    cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> linarith
  obtain ⟨h1, h2, h3, _⟩ := swFinalSeamAB_exitAngles_W2_and_antiEq isB isPos ht_lo ht_hi
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro hB; subst hB; refine ⟨fun hP => ?_, fun hP => ?_⟩
    · subst hP; dsimp only [swFinalSeamAB_phiExit]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · subst hP; dsimp only [swFinalSeamAB_phiExit]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · intro hB; subst hB
    simp only [↓reduceIte] at ht_hi
    refine ⟨fun hP => ?_, fun hP => ?_⟩
    · subst hP; dsimp only [swFinalSeamAB_thetaExit, swV3BGlue06ThetaAng]; simp only [↓reduceIte]; linarith
    · subst hP; dsimp only [swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit, swV3BGlue06ThetaAng]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, by rw [abs_of_neg (by linarith)]; linarith⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- General-`dv_fac` (`0 < dv_fac ≤ 1`) adapter lift matching `SwFinal_99B`'s `hBend_outerRim` at `s = 1`
and `swFinalSeamAB_precomp_wire_scaleAndFlank`'s `A_ext` at `s = 3/2`. -/
theorem swFinalInstB03A_lift_adapter_generalDv
    (Φ_sub T_map : Euc4 → M) (isB isPos σ_out : Bool)
    {t_p lam c_tot scale_out dv_fac R_v δ_wire q_wire : ℝ}
    (hlam0 : 0 < lam) (hctot0 : 0 < c_tot)
    (hscale0 : 0 < scale_out) (hscale_hi : scale_out ≤ 1 / 8192)
    (hdvf0 : 0 < dv_fac) (hdvf1 : dv_fac ≤ 1)
    (hqw0 : 0 < q_wire) (hqw_hi : q_wire / lam < 1 / 8)
    (hδw0 : 0 < δ_wire)
    (hRv_lo : 1 < R_v - δ_wire) (hRv_hi : R_v + δ_wire < 1 + c_tot * (1 / 16))
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub swFinalGroupA4Usub)
    (hΦ_bij : ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_inj : Set.InjOn Φ_sub swFinalGroupA4Usub)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        T_map (if isB then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
            ((1 + c_tot * (r_v - 1)) • tgReflX2D false u)
        else
          torusThickMap (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
            (rotAngle2D s₂ torusAntiE0)
            ((1 + c_tot * (r_v - 1)) • u))) :
    let s_sig : ℝ := if σ_out then 1 else -1
    let s_dir : ℝ := if isPos then 1 else -1
    let b_u := swFinalSeamAB_flankRefl isB isPos
    let θ_exit := swFinalSeamAB_thetaExit isB isPos t_p;
    let φ_exit := swFinalSeamAB_phiExit isB isPos t_p;
    ∃ A_adapt : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion,
        A_adapt.F (handleToEuc4 q.1) = Φ_sub (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale_out * q.1.2.1 0, swFinalSeamAB_s2Bend isPos],
           (67 / 64 + s_sig * (dv_fac * (scale_out / 9)) * q.1.2.1 1) •
             tgReflX2D isPos q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_adapt.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          T_map (if isB then
            torusThickMap (rotAngle2D θ_exit torusBaseE0)
              (rotAngle2D (q_wire * q.1.2.1 0) (rotAngle2D φ_exit torusBaseE0))
              ((R_v + s_sig * δ_wire * q.1.2.1 1) • tgReflX2D b_u q.1.1.1)
          else
            torusThickMap (rotAngle2D (q_wire * q.1.2.1 0) (rotAngle2D θ_exit torusBaseE0))
              (rotAngle2D φ_exit torusBaseE0)
              ((R_v + s_sig * δ_wire * q.1.2.1 1) • tgReflX2D b_u q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, A_adapt.F z = Φ_sub w ∧
        |w 0| ≤ 1 / 8 ∧
        (if isPos then 33 / 64 ≤ w 1 ∧ w 1 ≤ 133 / 256 else -(133 / 256) ≤ w 1 ∧ w 1 ≤ -(33 / 64)) ∧
        1 < ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ < 17 / 16 ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → 0 < s_dir * (w 1 - swFinalSeamAB_s2Bend isPos)) ∧
        (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → s_dir * (w 1 - swFinalSeamAB_s2Wire isPos) < 0)) := by
  intro s_sig s_dir b_u θ_exit φ_exit
  let δ₀ : ℝ := dv_fac * (scale_out / 9)
  let r₁ : ℝ := 1 + (R_v - 1) / c_tot
  let d₁ : ℝ := δ_wire / c_tot
  let q₁ : ℝ := q_wire / lam
  have hδ₀0 : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 / (8192 * 9) := by dsimp only [δ₀]; nlinarith
  have hd₁0 : 0 < d₁ := div_pos hδw0 hctot0
  have hq₁0 : 0 < q₁ := div_pos hqw0 hlam0
  have hr₀_gt1 : 1 < (67 / 64 : ℝ) - δ₀ := by linarith
  have hr₀_lt : (67 / 64 : ℝ) + δ₀ < 17 / 16 := by linarith
  have hr₁_gt1 : 1 < r₁ - d₁ := by
    dsimp only [r₁, d₁]
    rw [show 1 + (R_v - 1) / c_tot - δ_wire / c_tot = 1 + (R_v - δ_wire - 1) / c_tot by ring]
    linarith [div_pos (sub_pos.mpr hRv_lo) hctot0]
  have hr₁_lt : r₁ + d₁ < 17 / 16 := by
    dsimp only [r₁, d₁]
    rw [show 1 + (R_v - 1) / c_tot + δ_wire / c_tot = 1 + (R_v + δ_wire - 1) / c_tot by ring]
    have hlt : (R_v + δ_wire - 1) / c_tot < 1 / 16 := (div_lt_iff₀ hctot0).mpr (by linarith)
    linarith
  have hy_ne : swFinalSeamAB_s2Bend isPos ≠ swFinalSeamAB_s2Wire isPos := by
    cases isPos <;> norm_num [swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire]
  obtain ⟨A_euc, hE_in, hE_out, hE_bd⟩ := swFinalSeamAB_euc4_bendToWire_adapter isPos σ_out
    (q₀ := scale_out) (q₁ := q₁) (y₀ := swFinalSeamAB_s2Bend isPos) (y₁ := swFinalSeamAB_s2Wire isPos)
    (r₀ := (67 / 64 : ℝ)) (r₁ := r₁) (d₀ := δ₀) (d₁ := d₁)
    hscale0 hq₁0 hy_ne hδ₀0 hd₁0 (by linarith) (by linarith)
  have hUsub_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hAnn_in_Usub : ∀ z ∈ cdx25B_annulus, A_euc.F z ∈ swFinalGroupA4Usub := fun z hz => by
    obtain ⟨hw0, _, hylo, hyhi, hrlo, hrhi, _, _⟩ := hE_bd z hz
    have hq_lt : max scale_out q₁ < 3 / 16 := max_lt (by linarith) (by linarith)
    have hw1_lt : |A_euc.F z 1| < 11 / 16 := by
      cases isPos <;> simp only [swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hylo hyhi
      · rw [abs_lt]; constructor <;> linarith [min_eq_right (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64)),
          max_eq_left (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64))]
      · rw [abs_lt]; constructor <;> linarith [min_eq_left (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256),
          max_eq_right (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256)]
    exact ⟨hw0.trans_lt hq_lt, hw1_lt, hrhi.trans_lt ((max_lt hr₀_lt hr₁_lt).trans (by norm_num))⟩
  obtain ⟨hU_lift, hcd_lift, hbij_lift⟩ :=
    cdx25B2_precomp_regular A_euc.hU hUsub_open hΦ_cd hΦ_bij
      (contMDiffOn_iff_contDiffOn.mp A_euc.hcd) (fun z hz => by simpa using A_euc.hbij z hz)
  let A_adapt : Cdx25B2RegularAnnulus M :=
    { U := A_euc.U ∩ A_euc.F ⁻¹' swFinalGroupA4Usub
      F := Φ_sub ∘ A_euc.F
      hU := hU_lift
      hSub := fun z hz => ⟨A_euc.hSub hz, hAnn_in_Usub z hz⟩
      hcd := hcd_lift
      hbij := hbij_lift
      hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
        A_euc.hinj hz₁ hz₂ (hΦ_inj (hAnn_in_Usub z₁ hz₁) (hAnn_in_Usub z₂ hz₂) hEq) }
  refine ⟨A_adapt, fun q => by change Φ_sub (A_euc.F (handleToEuc4 q.1)) = _; rw [hE_in q],
    fun q => ?_, fun z hz => ?_⟩
  · change Φ_sub (A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hE_out q]
    have hξ1 : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hr_ge : 3 / 4 ≤ r₁ + s_sig * d₁ * q.1.2.1 1 := by
      have hd1_le : |s_sig * d₁ * q.1.2.1 1| ≤ d₁ := by
        rw [abs_mul, abs_mul, show |s_sig| = 1 by cases σ_out <;> simp [s_sig], one_mul, abs_of_pos hd₁0]
        nlinarith [hξ1]
      linarith [(abs_le.mp hd1_le).1, hr₁_gt1]
    have hu_n : ‖tgReflX2D isPos q.1.1.1‖ = 1 := by
      rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2]
    rw [hΦ_eval (q₁ * q.1.2.1 0) (swFinalSeamAB_s2Wire isPos) (r₁ + s_sig * d₁ * q.1.2.1 1)
        (tgReflX2D isPos q.1.1.1) hr_ge hu_n]
    have hlam_q : lam * (q₁ * q.1.2.1 0) = q_wire * q.1.2.1 0 := by
      dsimp only [q₁]; rw [← mul_assoc, mul_div_cancel₀ _ hlam0.ne']
    have hrad_c : 1 + c_tot * (r₁ + s_sig * d₁ * q.1.2.1 1 - 1) = R_v + s_sig * δ_wire * q.1.2.1 1 := by
      dsimp only [r₁, d₁]
      have h1 : c_tot * ((R_v - 1) / c_tot) = R_v - 1 := mul_div_cancel₀ _ hctot0.ne'
      have h2 : c_tot * (δ_wire / c_tot) = δ_wire := mul_div_cancel₀ _ hctot0.ne'
      calc 1 + c_tot * (1 + (R_v - 1) / c_tot + s_sig * (δ_wire / c_tot) * q.1.2.1 1 - 1)
          = 1 + c_tot * ((R_v - 1) / c_tot) + s_sig * (c_tot * (δ_wire / c_tot)) * q.1.2.1 1 := by ring
        _ = R_v + s_sig * δ_wire * q.1.2.1 1 := by rw [h1, h2]; ring
    have hreflB : tgReflX2D false (tgReflX2D isPos q.1.1.1) = tgReflX2D (swFinalSeamAB_flankRefl true isPos) q.1.1.1 := by
      cases isPos <;> (ext i; fin_cases i <;> simp [tgReflX2D, swFinalSeamAB_flankRefl])
    have hreflA : tgReflX2D isPos q.1.1.1 = tgReflX2D (swFinalSeamAB_flankRefl false isPos) q.1.1.1 := by
      cases isPos <;> rfl
    cases isB <;> cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte, θ_exit, φ_exit, b_u,
        swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit, swFinalSeamAB_s2Wire]
      rw [hlam_q, hrad_c, hreflA, swFinalInstB03A_rotAnti_add]; congr 2; ring_nf
    · simp only [Bool.false_eq_true, ↓reduceIte, θ_exit, φ_exit, b_u,
        swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit, swFinalSeamAB_s2Wire]
      rw [hlam_q, hrad_c, hreflA, swFinalInstB03A_rotAnti_sub]
    · simp only [Bool.false_eq_true, ↓reduceIte, θ_exit, φ_exit, b_u,
        swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit, swFinalSeamAB_s2Wire]
      rw [hlam_q, hrad_c, hreflB, swFinalInstB03A_rotAnti_add]
    · simp only [↓reduceIte, θ_exit, φ_exit, b_u,
        swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit, swFinalSeamAB_s2Wire]
      rw [hlam_q, hrad_c, hreflB, swFinalInstB03A_rotAnti_sub]
  · obtain ⟨hw0, hw1_eq, hylo, hyhi, hrlo, hrhi, _, _⟩ := hE_bd z hz
    have hgt1 : 1 < min ((67 / 64 : ℝ) - δ₀) (r₁ - d₁) := lt_min hr₀_gt1 hr₁_gt1
    have hlt17 : max ((67 / 64 : ℝ) + δ₀) (r₁ + d₁) < 17 / 16 := max_lt hr₀_lt hr₁_lt
    refine ⟨A_euc.F z, hAnn_in_Usub z hz, rfl, hw0.trans (max_le (by linarith) hqw_hi.le), ?_,
      hgt1.trans_le hrlo, hrhi.trans_lt hlt17, ?_, ?_⟩
    · cases isPos <;> simp only [swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hylo hyhi ⊢
      · exact ⟨by linarith [min_eq_right (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64))],
          by linarith [max_eq_left (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64))]⟩
      · exact ⟨by linarith [min_eq_left (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256)],
          by linarith [max_eq_right (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256)]⟩
    · intro h1
      have ht0 : 0 < 2 * (‖(euc4ToEuc2Prod z).1‖ - 1) := by linarith
      cases isPos <;> simp only [s_dir, swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hw1_eq ⊢ <;>
        nlinarith
    · intro h32
      have ht1 : 2 * (‖(euc4ToEuc2Prod z).1‖ - 1) < 1 := by linarith
      cases isPos <;> simp only [s_dir, swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hw1_eq ⊢ <;>
        nlinarith

end ExitAnglesAndAdapter

#print axioms Poincare4DModern.Core.swFinalInstB03A_exitAngles_and_noBack
#print axioms Poincare4DModern.Core.swFinalInstB03A_lift_adapter_generalDv

end Poincare4DModern.Core
