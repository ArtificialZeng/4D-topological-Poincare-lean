/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C3A: Closed-Form `C^∞` Inverse of `cos t + sin t` (`SwFinal_GroupA0C3A`)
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
open scoped Manifold ContDiff Classical

section CosAddSinInv

/-- Closed-form `C^∞` inverse of `t ↦ cos t + sin t` on `(-π/4, π/4)`. -/
def swFinalA0C3CosAddSinInv (y : ℝ) : ℝ :=
  Real.arcsin (y / Real.sqrt 2) - Real.pi / 4

lemma swFinalA0C3_sqrt2_bounds : (14 / 10 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 15 / 10 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith [hsq, hnn], by nlinarith [hsq, hnn]⟩

lemma swFinalA0C3_cos_add_sin_inv_eq {y : ℝ} (hy : |y| ≤ Real.sqrt 2) :
    Real.cos (swFinalA0C3CosAddSinInv y) + Real.sin (swFinalA0C3CosAddSinInv y) = y := by
  unfold swFinalA0C3CosAddSinInv
  rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hdiv : |y / Real.sqrt 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact hy
  rw [Real.sin_arcsin (abs_le.mp hdiv).1 (abs_le.mp hdiv).2]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]; ring

lemma swFinalA0C3_div_sqrt2_eq (a : ℝ) : a / Real.sqrt 2 = a * (Real.sqrt 2 / 2) := by
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]; rw [Real.sq_sqrt (by norm_num)]

lemma swFinalA0C3_cos_add_sin_inv_left {t : ℝ} (ht : |t| ≤ 1 / 4) :
    swFinalA0C3CosAddSinInv (Real.cos t + Real.sin t) = t := by
  unfold swFinalA0C3CosAddSinInv
  have hEq : (Real.cos t + Real.sin t) / Real.sqrt 2 = Real.sin (t + Real.pi / 4) := by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four, swFinalA0C3_div_sqrt2_eq]; ring
  have hpi := Real.pi_gt_three; have hpi4 : Real.pi < 4 := Real.pi_lt_four
  rw [hEq, Real.arcsin_sin (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2])]; ring

lemma swFinalA0C3_cos_add_sin_inv_contDiffOn :
    ContDiffOn ℝ ∞ swFinalA0C3CosAddSinInv (Ioo (-(6 / 5 : ℝ)) (6 / 5)) := by
  intro y hy
  have hsq := swFinalA0C3_sqrt2_bounds
  have hdiv_lt : |y / Real.sqrt 2| < 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt 2), div_lt_one (by linarith : 0 < Real.sqrt 2)]
    exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => Real.arcsin (x / Real.sqrt 2)) y :=
    (Real.contDiffAt_arcsin (by linarith [(abs_lt.mp hdiv_lt).1]) (by linarith [(abs_lt.mp hdiv_lt).2])).comp y
      (contDiff_id.div_const (Real.sqrt 2)).contDiffAt
  exact (h1.sub contDiffAt_const).contDiffWithinAt

lemma swFinalA0C3_cos_add_sin_inv_hasDerivAt {y : ℝ} (hy : y ∈ Ioo (-(6 / 5 : ℝ)) (6 / 5)) :
    HasDerivAt swFinalA0C3CosAddSinInv
      ((Real.cos (swFinalA0C3CosAddSinInv y) - Real.sin (swFinalA0C3CosAddSinInv y))⁻¹) y := by
  have hsq := swFinalA0C3_sqrt2_bounds
  have hdiv_lt : |y / Real.sqrt 2| < 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt 2), div_lt_one (by linarith : 0 < Real.sqrt 2)]
    exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h1 : HasDerivAt (fun x : ℝ => x / Real.sqrt 2) (1 / Real.sqrt 2) y := by
    simpa using (hasDerivAt_id y).div_const (Real.sqrt 2)
  have h2 := ((Real.hasDerivAt_arcsin (by linarith [(abs_lt.mp hdiv_lt).1])
    (by linarith [(abs_lt.mp hdiv_lt).2])).comp y h1).sub_const (Real.pi / 4)
  refine h2.congr_deriv ?_
  have hdiff : Real.cos (swFinalA0C3CosAddSinInv y) - Real.sin (swFinalA0C3CosAddSinInv y) =
      Real.sqrt 2 * Real.cos (Real.arcsin (y / Real.sqrt 2)) := by
    unfold swFinalA0C3CosAddSinInv
    rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  rw [hdiff, Real.cos_arcsin]
  have hpos : 0 < Real.sqrt (1 - (y / Real.sqrt 2) ^ 2) := by
    have hsq1 : (y / Real.sqrt 2) ^ 2 < 1 := by rw [← sq_abs]; nlinarith [hdiv_lt, abs_nonneg (y / Real.sqrt 2)]
    exact Real.sqrt_pos.mpr (by linarith)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne, hpos.ne']

lemma swFinalA0C3_cos_add_sin_strictMono :
    StrictMonoOn (fun t : ℝ => Real.cos t + Real.sin t) (Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (Real.continuous_cos.add Real.continuous_sin).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht; rw [((Real.hasDerivAt_cos t).fun_add (Real.hasDerivAt_sin t)).deriv]
  have habs : |t| ≤ 1 / 4 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans habs)).2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  linarith

lemma swFinalA0C3_cos_add_sin_inv_abs_lt_of_Ioo {y : ℝ} (hy : y ∈ Ioo (63 / 64 : ℝ) (65 / 64)) :
    |swFinalA0C3CosAddSinInv y| < 1 / 48 := by
  have hsq := swFinalA0C3_sqrt2_bounds
  have hlo : Real.cos (-(1 / 48 : ℝ)) + Real.sin (-(1 / 48 : ℝ)) < y := by
    rw [Real.cos_neg, Real.sin_neg]
    have h1 := Real.cos_le_one (1 / 48 : ℝ)
    have h2 : (1 / 48 : ℝ) - (1 / 48 : ℝ) ^ 3 / 6 < Real.sin (1 / 48) := Real.sin_gt_sub_cube (by norm_num)
    linarith [hy.1]
  have hhi : y < Real.cos (1 / 48 : ℝ) + Real.sin (1 / 48 : ℝ) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 48 : ℝ))
    have h2 : (1 / 48 : ℝ) - (1 / 48 : ℝ) ^ 3 / 6 < Real.sin (1 / 48) := Real.sin_gt_sub_cube (by norm_num)
    linarith [hy.2]
  have hy_eq := swFinalA0C3_cos_add_sin_inv_eq (y := y) (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have ht_mem : swFinalA0C3CosAddSinInv y ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := by
    have hpi := Real.pi_gt_three; have hpi4 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have hsin_lo : Real.sin (Real.pi / 4 - 1 / 4) < y / Real.sqrt 2 := by
      have h1 : Real.sin (Real.pi / 4 - 1 / 4) = (Real.cos (1 / 4) - Real.sin (1 / 4)) / Real.sqrt 2 := by
        rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, swFinalA0C3_div_sqrt2_eq]; ring
      rw [h1, div_lt_div_iff_of_pos_right (by linarith : 0 < Real.sqrt 2)]
      have h2 := Real.cos_le_one (1 / 4 : ℝ)
      have h3 : (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 3 / 6 < Real.sin (1 / 4) := Real.sin_gt_sub_cube (by norm_num)
      linarith [hy.1]
    have hsin_hi : y / Real.sqrt 2 < Real.sin (Real.pi / 4 + 1 / 4) := by
      have h1 : Real.sin (Real.pi / 4 + 1 / 4) = (Real.cos (1 / 4) + Real.sin (1 / 4)) / Real.sqrt 2 := by
        rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, swFinalA0C3_div_sqrt2_eq]; ring
      rw [h1, div_lt_div_iff_of_pos_right (by linarith : 0 < Real.sqrt 2)]
      have h2 := Real.one_sub_sq_div_two_le_cos (x := (1 / 4 : ℝ))
      have h3 : (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 3 / 6 < Real.sin (1 / 4) := Real.sin_gt_sub_cube (by norm_num)
      linarith [hy.2]
    have hlo' : Real.pi / 4 - 1 / 4 ≤ Real.arcsin (y / Real.sqrt 2) := by
      rw [← Real.arcsin_sin (x := Real.pi / 4 - 1 / 4) (by linarith) (by linarith)]
      exact Real.arcsin_le_arcsin hsin_lo.le
    have hhi' : Real.arcsin (y / Real.sqrt 2) ≤ Real.pi / 4 + 1 / 4 := by
      rw [← Real.arcsin_sin (x := Real.pi / 4 + 1 / 4) (by linarith) (by linarith)]
      exact Real.arcsin_le_arcsin hsin_hi.le
    unfold swFinalA0C3CosAddSinInv; exact ⟨by linarith, by linarith⟩
  rw [← hy_eq] at hlo hhi
  exact abs_lt.mpr
    ⟨(swFinalA0C3_cos_add_sin_strictMono.lt_iff_lt (by norm_num) ht_mem).mp hlo,
     (swFinalA0C3_cos_add_sin_strictMono.lt_iff_lt ht_mem (by norm_num)).mp hhi⟩

lemma swFinalA0C3_cos_add_sin_inv_close_neg_alpha {α y : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hy : |y - (Real.cos α - Real.sin α)| ≤ 1 / 128) :
    y ∈ Ioo (63 / 64 : ℝ) (65 / 64) ∧ |swFinalA0C3CosAddSinInv y + α| ≤ 1 / 96 := by
  have hcos_lo := Real.one_sub_sq_div_two_le_cos (x := α)
  have hcos_hi := Real.cos_le_one α
  have hα_abs : |α| ≤ 1 / 200 := by rw [abs_of_pos hα0]; exact hα
  have hsin_hi := (abs_le.mp (Real.abs_sin_le_abs.trans hα_abs)).2
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.pi_gt_three])
  have hy_mem : y ∈ Ioo (63 / 64 : ℝ) (65 / 64) :=
    ⟨by nlinarith [(abs_le.mp hy).1, hcos_lo, hsin_hi, hα0, hα], by linarith [(abs_le.mp hy).2, hcos_hi, hsin_nn]⟩
  refine ⟨hy_mem, ?_⟩
  set t := swFinalA0C3CosAddSinInv y
  have ht_abs : |t| < 1 / 48 := swFinalA0C3_cos_add_sin_inv_abs_lt_of_Ioo hy_mem
  have hsq := swFinalA0C3_sqrt2_bounds
  have hEq : Real.cos t + Real.sin t = y :=
    swFinalA0C3_cos_add_sin_inv_eq (abs_le.mpr ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩)
  have hEq0 : Real.cos (-α) + Real.sin (-α) = Real.cos α - Real.sin α := by
    rw [Real.cos_neg, Real.sin_neg]; ring
  have hlip : ∀ a b : ℝ, a ∈ Icc (-(1 / 48 : ℝ)) (1 / 48) → b ∈ Icc (-(1 / 48 : ℝ)) (1 / 48) → a ≤ b →
      (3 / 4 : ℝ) * (b - a) ≤ (Real.cos b + Real.sin b) - (Real.cos a + Real.sin a) := by
    intro a b ha hb hab
    exact Convex.mul_sub_le_image_sub_of_le_deriv
      (f := fun s : ℝ => Real.cos s + Real.sin s) (C := (3 / 4 : ℝ))
      (convex_Icc a b) (Real.continuous_cos.add Real.continuous_sin).continuousOn
      (fun s _ => ((Real.hasDerivAt_cos s).fun_add (Real.hasDerivAt_sin s)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' : s ∈ Icc (-(1 / 48 : ℝ)) (1 / 48) := ⟨ha.1.trans (interior_subset hs).1, (interior_subset hs).2.trans hb.2⟩
        rw [((Real.hasDerivAt_cos s).fun_add (Real.hasDerivAt_sin s)).deriv]
        have hs_abs : |s| ≤ 1 / 48 := abs_le.mpr hs'
        have hs1 := (abs_le.mp (Real.abs_sin_le_abs.trans hs_abs)).2
        have hs2 := Real.one_sub_sq_div_two_le_cos (x := s)
        have hs3 : s ^ 2 ≤ (1 / 48 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hs_abs, abs_nonneg s]
        linarith)
      a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  have hna : (-α) ∈ Icc (-(1 / 48 : ℝ)) (1 / 48) := ⟨by linarith, by linarith⟩
  have htm : t ∈ Icc (-(1 / 48 : ℝ)) (1 / 48) := ⟨(abs_lt.mp ht_abs).1.le, (abs_lt.mp ht_abs).2.le⟩
  rcases le_total (-α) t with hle | hle
  · have h1 := hlip (-α) t hna htm hle; rw [hEq, hEq0] at h1
    exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hy).2]⟩
  · have h1 := hlip t (-α) htm hna hle; rw [hEq, hEq0] at h1
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hy).1], by linarith⟩

end CosAddSinInv


#print axioms Poincare4DModern.Core.swFinalA0C3_cos_add_sin_inv_eq
#print axioms Poincare4DModern.Core.swFinalA0C3_cos_add_sin_inv_contDiffOn
#print axioms Poincare4DModern.Core.swFinalA0C3_cos_add_sin_inv_hasDerivAt

end Poincare4DModern.Core
