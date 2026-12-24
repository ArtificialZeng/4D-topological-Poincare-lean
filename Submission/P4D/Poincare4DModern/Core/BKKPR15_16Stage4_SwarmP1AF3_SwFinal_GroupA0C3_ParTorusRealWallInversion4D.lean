/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B2_ParTorusExactWall4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C3A_CosAddSinInv4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C3B_BPartnerThetaLift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C3: Exact Algebraic Inversion `swarmParTorusMap = swCaseAAltRealWallModel`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C3_ParTorusRealWallInversion4D`)

Defines closed-form real-wall coordinates `(swFinalA0C3ParWallRu, swFinalA0C3ParWallWw,
swFinalA0C3ParWallG1)` and proves the exact identity `swarmParTorusMap = swCaseAAltRealWallModel`
with constant `(θ_c, θ₀, 1/4)`, `g₀ = 0`, box bounds, inner normal bound `|g₁| < 1/2`, and
exact wall locus `ru = 1 ↔ v 0 = -(stripDeriv (v 1))⁻¹`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ParTorusToRealWall

/-- Closed-form real-wall coordinate `r_u` for a Stage-1 `.parallelTorus` point. -/
def swFinalA0C3ParWallRu (α ρ : ℝ) (sgn : Bool) (v : Euc 2) : ℝ :=
  let vn := normalStripMap α ρ (swarmParFlipV1 sgn v)
  let tw := swFinalA0C3CosAddSinInv (-(vn 0 + vn 1))
  (1 + (vn 0 - vn 1) / 64) / (1 - (Real.cos tw - Real.sin tw) / 64)

/-- Closed-form real-wall normal offset `g₁` (`e = 1/4`) for a Stage-1 `.parallelTorus` point. -/
def swFinalA0C3ParWallG1 (α ρ : ℝ) (sgn : Bool) (v : Euc 2) : ℝ :=
  let vn := normalStripMap α ρ (swarmParFlipV1 sgn v)
  let tw := swFinalA0C3CosAddSinInv (-(vn 0 + vn 1))
  4 * (Real.arcsin (8 * tw) - Real.arcsin (-(8 * α)))

/-- Closed-form real-wall coordinate `ww` for a Stage-1 `.parallelTorus` point. -/
def swFinalA0C3ParWallWw (α ρ : ℝ) (sgn : Bool) (s_w : ℝ) (v : Euc 2) : ℝ :=
  let vn := normalStripMap α ρ (swarmParFlipV1 sgn v)
  let tw := swFinalA0C3CosAddSinInv (-(vn 0 + vn 1))
  8 * s_w * (Real.cos (Real.arcsin (-(8 * α))) / Real.cos (Real.arcsin (8 * tw)))

/-- Exact algebraic match `swarmParTorusMap = swCaseAAltRealWallModel` with constant `(θ_c, θ₀, 1/4)`,
`g₀ = 0`, box bounds, inner normal bound `|g₁| < 1/2`, and `ru = 1 ↔ v 0 = -(stripDeriv (v 1))⁻¹`. -/
theorem swFinalA0C3_parTorus_eq_realWallModel (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (θ φ₀ : BoundaryS1) {θ₀ s_w : ℝ}
    (hφ₀ : rotAngle2D θ₀ torusBaseE0 = swarmNarrowPinchMap 1 (swarmPuncDiskDiffeo2D.toEquiv φ₀.1))
    (hθ : swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv θ.1) = rotAngle2D s_w torusAntiE0)
    (hsw : |s_w| < 3 / 16) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4)
    (hv0_neg : v 0 ≤ -(1 / 2 : ℝ))
    (hy : -(normalStripMap α ρ (swarmParFlipV1 sgn v) 0 +
        normalStripMap α ρ (swarmParFlipV1 sgn v) 1) ∈ Ioo (63 / 64 : ℝ) (65 / 64)) :
    let θ_c := Real.arcsin (-(8 * α))
    let ru := swFinalA0C3ParWallRu α ρ sgn v
    let ww := swFinalA0C3ParWallWw α ρ sgn s_w v
    let g₁ := swFinalA0C3ParWallG1 α ρ sgn v
    |θ_c| ≤ 3 / 4 ∧
    0 < ru ∧ ru < 3 / 2 ∧ |ww| < 2 ∧ |g₁| < 1 ∧
    (|-(normalStripMap α ρ (swarmParFlipV1 sgn v) 0 +
        normalStripMap α ρ (swarmParFlipV1 sgn v) 1) - (Real.cos α - Real.sin α)| ≤ 1 / 128 → |g₁| < 1 / 2) ∧
    (ru = 1 ↔ v 0 = -(stripDeriv (v 1))⁻¹) ∧
    swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ₀.1 v) =
      swCaseAAltRealWallModel θ_c θ₀ (1 / 4) (WithLp.toLp 2 ![ru, ww, 0, g₁]) := by
  intro θ_c ru ww g₁
  set vf := swarmParFlipV1 sgn v
  set vn := normalStripMap α ρ vf
  set tw := swFinalA0C3CosAddSinInv (-(vn 0 + vn 1))
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hvf0 : vf 0 = v 0 := swarmParFlipV1_apply0 sgn v
  have hvf1_abs : |vf 1| < 5 / 4 := by dsimp [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv1]
  have htw_abs : |tw| < 1 / 48 := swFinalA0C3_cos_add_sin_inv_abs_lt_of_Ioo hy
  have hsq2 := swFinalA0C3_sqrt2_bounds
  have htw_eq : Real.cos tw + Real.sin tw = -(vn 0 + vn 1) :=
    swFinalA0C3_cos_add_sin_inv_eq (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hβ_abs : |α + ρ * stripAngle (vf 1)| < 1 / 4 := normalStripMap_angle_bound hα16 hρ0 hρ32 (by linarith)
  have hvn1_abs : |vn 1| ≤ 1 / 4 := Real.abs_sin_le_abs.trans hβ_abs.le
  have hvn0_bd : -(3 / 2 : ℝ) < vn 0 ∧ vn 0 < -(1 / 2 : ℝ) :=
    ⟨by linarith [hy.2, (abs_le.mp hvn1_abs).2], by linarith [hy.1, (abs_le.mp hvn1_abs).1]⟩
  have hcos_tw : 0 ≤ Real.cos tw ∧ Real.cos tw ≤ 1 :=
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_lt.mp htw_abs).1, Real.pi_gt_three],
      by linarith [(abs_lt.mp htw_abs).2, Real.pi_gt_three]⟩, Real.cos_le_one tw⟩
  have hsin_tw : |Real.sin tw| < 1 / 48 := Real.abs_sin_le_abs.trans_lt htw_abs
  have htw2 : tw ^ 2 ≤ (1 / 48 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [htw_abs, abs_nonneg tw]
  have hden_bd : 62 / 64 < 1 - (Real.cos tw - Real.sin tw) / 64 ∧ 1 - (Real.cos tw - Real.sin tw) / 64 < 1 :=
    ⟨by linarith [hcos_tw.2, (abs_lt.mp hsin_tw).1],
     by linarith [Real.one_sub_sq_div_two_le_cos (x := tw), (abs_lt.mp hsin_tw).2, htw2]⟩
  have hnum_bd : 61 / 64 < 1 + (vn 0 - vn 1) / 64 ∧ 1 + (vn 0 - vn 1) / 64 < 65 / 64 :=
    ⟨by linarith [hvn0_bd.1, (abs_le.mp hvn1_abs).2], by linarith [hvn0_bd.2, (abs_le.mp hvn1_abs).1]⟩
  have hden_pos : 0 < 1 - (Real.cos tw - Real.sin tw) / 64 := by linarith [hden_bd.1]
  have hru_lo : 61 / 64 < ru := by
    dsimp [ru, swFinalA0C3ParWallRu]; rw [lt_div_iff₀ hden_pos]; linarith [hnum_bd.1, hden_bd.2]
  have hru_hi : ru < 3 / 2 := by
    dsimp [ru, swFinalA0C3ParWallRu]; rw [div_lt_iff₀ hden_pos]; linarith [hnum_bd.2, hden_bd.1]
  have harcsin_lip : ∀ a b : ℝ, |a| ≤ 1 / 6 → |b| ≤ 1 / 6 → |Real.arcsin b - Real.arcsin a| ≤ (10 / 9 : ℝ) * |b - a| := by
    have haux : ∀ x y : ℝ, x ∈ Icc (-(1 / 6 : ℝ)) (1 / 6) → y ∈ Icc (-(1 / 6 : ℝ)) (1 / 6) → x ≤ y →
        Real.arcsin y - Real.arcsin x ≤ (10 / 9 : ℝ) * (y - x) := fun x y hx hy hxy =>
      Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x y) Real.continuous_arcsin.continuousOn
        (fun s hs => (Real.hasDerivAt_arcsin (by linarith [hx.1, (interior_subset hs).1])
          (by linarith [hy.2, (interior_subset hs).2])).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Icc (-(1 / 6 : ℝ)) (1 / 6) := ⟨hx.1.trans (interior_subset hs).1, (interior_subset hs).2.trans hy.2⟩
          rw [(Real.hasDerivAt_arcsin (by linarith [hs'.1]) (by linarith [hs'.2])).deriv]
          have hs2 : s ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_le.mpr hs', abs_nonneg s]
          have hnn := Real.sqrt_nonneg (1 - s ^ 2)
          have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
          have hlo : (9 / 10 : ℝ) ≤ Real.sqrt (1 - s ^ 2) := by nlinarith [hsq, hs2, hnn]
          rw [div_le_iff₀ (by linarith)]; linarith)
        x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
    intro a b ha hb
    rcases le_total a b with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.arcsin_le_arcsin hle)), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact haux a b (abs_le.mp ha) (abs_le.mp hb) hle
    · rw [abs_sub_comm, abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr (Real.arcsin_le_arcsin hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact haux b a (abs_le.mp hb) (abs_le.mp ha) hle
  have h8α : |-(8 * α)| ≤ 1 / 6 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num), abs_of_pos hα0]; linarith
  have h8tw : |8 * tw| ≤ 1 / 6 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hθc_bd : |θ_c| ≤ 3 / 4 := by
    have h1 := harcsin_lip 0 (-(8 * α)) (by norm_num) h8α
    rw [Real.arcsin_zero, sub_zero, sub_zero] at h1; linarith
  have hg1_bd : |g₁| < 1 := by
    dsimp [g₁, swFinalA0C3ParWallG1]; rw [abs_mul, abs_of_pos (by norm_num)]
    have h1 := harcsin_lip (-(8 * α)) (8 * tw) h8α h8tw
    have h2 : |8 * tw - -(8 * α)| < 8 * (1 / 48) + 8 * (1 / 200) := by
      have htri := abs_add_le (8 * tw) (8 * α)
      rw [sub_neg_eq_add]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0] at htri; linarith
    linarith
  have hcos_tw8_lo : (9 / 10 : ℝ) ≤ Real.cos (Real.arcsin (8 * tw)) := by
    rw [Real.cos_arcsin]
    have h1 : (8 * tw) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [h8tw, abs_nonneg (8 * tw)]
    have hnn := Real.sqrt_nonneg (1 - (8 * tw) ^ 2)
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 - (8 * tw) ^ 2); nlinarith [hsq, h1, hnn]
  have hww_bd : |ww| < 2 := by
    dsimp [ww, swFinalA0C3ParWallWw]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_div, abs_of_pos (by linarith : 0 < Real.cos (Real.arcsin (8 * tw)))]
    have hdiv : |Real.cos (Real.arcsin (-(8 * α)))| / Real.cos (Real.arcsin (8 * tw)) ≤ 10 / 9 := by
      rw [div_le_iff₀ (by linarith)]; linarith [Real.abs_cos_le_one (Real.arcsin (-(8 * α)))]
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 8 * |s_w|)
    linarith [hmul, hsw]
  refine ⟨hθc_bd, by linarith, hru_hi, hww_bd, hg1_bd, ?_, ?_, ?_⟩
  · intro hclose
    have hcl := (swFinalA0C3_cos_add_sin_inv_close_neg_alpha hα0 hα hclose).2
    dsimp [g₁, swFinalA0C3ParWallG1]; rw [abs_mul, abs_of_pos (by norm_num)]
    have h1 := harcsin_lip (-(8 * α)) (8 * tw) h8α h8tw
    have h2 : |8 * tw - -(8 * α)| ≤ 1 / 12 := by
      rw [sub_neg_eq_add, show 8 * tw + 8 * α = 8 * (tw + α) by ring, abs_mul, abs_of_pos (by norm_num)]; linarith
    linarith
  · have hsd_eq : stripDeriv (vf 1) = stripDeriv (v 1) := by
      dsimp [vf]; rw [swarmParFlipV1_apply1]; split_ifs
      · exact r2b_stripDeriv_neg (v 1)
      · rfl
    have hsd_pos : 0 < stripDeriv (v 1) := lt_of_lt_of_le zero_lt_one (stripDeriv_bounds (v 1)).1
    have hcosβ_pos : 0 < Real.cos (α + ρ * stripAngle (vf 1)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hβ_abs).1, Real.pi_gt_three],
        by linarith [(abs_lt.mp hβ_abs).2, Real.pi_gt_three]⟩
    dsimp [ru, swFinalA0C3ParWallRu]; rw [div_eq_one_iff_eq hden_pos.ne']
    constructor
    · intro hEq
      have hvn0 : vn 0 = -Real.cos tw := by linarith
      have hvn1 : vn 1 = -Real.sin tw := by linarith
      have htw_negβ : tw = -(α + ρ * stripAngle (vf 1)) := by
        have hsin : Real.sin (α + ρ * stripAngle (vf 1)) = Real.sin (-tw) := by rw [Real.sin_neg]; exact hvn1
        have h1 := Real.strictMonoOn_sin.injOn
          ⟨by linarith [(abs_lt.mp hβ_abs).1, Real.pi_gt_three], by linarith [(abs_lt.mp hβ_abs).2, Real.pi_gt_three]⟩
          ⟨by linarith [(abs_lt.mp htw_abs).2, Real.pi_gt_three], by linarith [(abs_lt.mp htw_abs).1, Real.pi_gt_three]⟩ hsin
        linarith
      change vf 0 * Real.cos (α + ρ * stripAngle (vf 1)) * stripDeriv (vf 1) = -Real.cos tw at hvn0
      rw [hvf0, hsd_eq, htw_negβ, Real.cos_neg] at hvn0
      have hmul : v 0 * stripDeriv (v 1) = -1 := by
        apply mul_right_cancel₀ hcosβ_pos.ne'; linarith
      rw [eq_neg_iff_add_eq_zero]; field_simp [hsd_pos.ne']; linarith
    · intro hv0_eq
      have hvn0 : vn 0 = -Real.cos (α + ρ * stripAngle (vf 1)) := by
        change vf 0 * Real.cos (α + ρ * stripAngle (vf 1)) * stripDeriv (vf 1) = _
        rw [hvf0, hsd_eq, hv0_eq]; field_simp [hsd_pos.ne']
      have hvn1 : vn 1 = Real.sin (α + ρ * stripAngle (vf 1)) := rfl
      have htw_negβ : tw = -(α + ρ * stripAngle (vf 1)) := by
        have h1 : Real.cos tw + Real.sin tw = Real.cos (-(α + ρ * stripAngle (vf 1))) +
            Real.sin (-(α + ρ * stripAngle (vf 1))) := by
          rw [htw_eq, hvn0, hvn1, Real.cos_neg, Real.sin_neg]; ring
        exact swFinalA0C3_cos_add_sin_strictMono.injOn
          ⟨by linarith [(abs_lt.mp htw_abs).1], by linarith [(abs_lt.mp htw_abs).2]⟩
          ⟨by linarith [(abs_lt.mp hβ_abs).2], by linarith [(abs_lt.mp hβ_abs).1]⟩ h1
      rw [htw_negβ, Real.cos_neg, Real.sin_neg, hvn0, hvn1]; ring
  · obtain ⟨happ, _, _, _, _⟩ := r2b_swarmParTorusMap_apply_open sgn hα16 hρ0 hρ32
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ₀.2) hv0 hv1
    rw [happ, phiPinchScale_eq_one (by rw [hvf0]; linarith), thetaPinchScale_eq_rho (by rw [hvf0]; exact hv0_neg),
      hθ, ← hφ₀]
    unfold swCaseAAltRealWallModel swarmMeridianBExt
    have hθg : θ_c + (1 / 4 : ℝ) * g₁ = Real.arcsin (8 * tw) := by dsimp [θ_c, g₁, swFinalA0C3ParWallG1]; ring
    have hsin8 : Real.sin (Real.arcsin (8 * tw)) = 8 * tw :=
      Real.sin_arcsin (by linarith [(abs_le.mp h8tw).1]) (by linarith [(abs_le.mp h8tw).2])
    have hw_vec0 : ww * (Real.cos (θ_c + (1 / 4 : ℝ) * g₁) / Real.cos θ_c) / 8 = s_w := by
      rw [hθg]
      have hc1 : Real.cos θ_c ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hθc_bd).1, Real.pi_gt_three],
          by linarith [(abs_le.mp hθc_bd).2, Real.pi_gt_three]⟩).ne'
      have hc2 : Real.cos (Real.arcsin (8 * tw)) ≠ 0 := by linarith
      change (8 * s_w * (Real.cos θ_c / Real.cos (Real.arcsin (8 * tw)))) *
        (Real.cos (Real.arcsin (8 * tw)) / Real.cos θ_c) / 8 = s_w
      field_simp [hc1, hc2]
    have hw_vec1 : Real.sin (θ_c + (1 / 4 : ℝ) * g₁) / 8 = tw := by rw [hθg, hsin8]; ring
    have hneg_anti : -(rotAngle2D s_w torusAntiE0) = rotAngle2D s_w torusBaseE0 := by
      ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    have hdisk : swarmDiskShift2D (-(ru • rotAngle2D θ₀ torusBaseE0)) =
        ru • swarmAngleShift2D (-rotAngle2D θ₀ torusBaseE0) := by
      rw [← smul_neg]
      have hn : 1 / 2 ≤ ‖ru • (-rotAngle2D θ₀ torusBaseE0)‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_neg, norm_rotAngle2D, norm_torusBaseE0, mul_one]
        nlinarith [hru_lo]
      rw [swarmDiskShift2D_eq_angleShift hn, swarmAngleShift2D_smul_pos (by linarith)]
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
    apply congrArg euc2ProdToEuc4
    rw [Prod.mk.injEq]; constructor
    · rw [hw_vec0, hw_vec1, hneg_anti, swarmAngleShift2D_rotBase, htw_eq]
      congr 1; dsimp only [vn, vf]; ring
    · rw [hw_vec1, hdisk, smul_smul]
      congr 1
      change 1 + (vn.ofLp 0 - vn.ofLp 1) / 64 =
        (1 - (Real.cos tw - Real.sin tw) / 64) *
          ((1 + (vn.ofLp 0 - vn.ofLp 1) / 64) / (1 - (Real.cos tw - Real.sin tw) / 64))
      exact (mul_div_cancel₀ _ hden_pos.ne').symm

end ParTorusToRealWall

#print axioms Poincare4DModern.Core.swFinalA0C3_parTorus_eq_realWallModel

end Poincare4DModern.Core
