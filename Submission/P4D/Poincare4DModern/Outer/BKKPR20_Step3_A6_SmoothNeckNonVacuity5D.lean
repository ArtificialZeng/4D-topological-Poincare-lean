import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_PartnerAndCharts5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapCoordinates5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckFlatStripAssembly5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedSmoothNeckWitness5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A6 Continuation 1/2 Module 3b: Complete Non-Vacuity Witness for `Step3PreparedSmoothNeckWitness5D`

Assembles the closed-form endpoint coordinate maps `HG_A6` (partner ends) and `HL_A6` (Clifford
torus ends), verifies their exact `fderiv` at `0` and exact ambient chart agreements with
`G_of_delta_A6` and `L_of_params_A6`, invokes `exists_euclidean_neck_exactBlend_interior_A6` and
`SmoothDoubleTubeNeckData.ofFlatStrips` to build `SmoothDoubleTubedCliffordNeckFamily`, and
exports the concrete non-vacuity witness
`step3PreparedSmoothNeckWitness_A6 : Step3PreparedSmoothNeckWitness5D orientS2xS2_A6 collar_A6 S_big_A6`
on `M = SphereS2 × SphereS2` with `ι₁ = ι₂ = χ = Unit`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

section SmoothNeckNonVacuityA6

private local instance instChartedSpaceS2xS2_A6_SmoothNeck :
    ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
private local instance instIsManifoldS2xS2_A6_SmoothNeck :
    IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7

private lemma hasFDerivAt_eq_of_ext_A6 {f : Euc4 → ℝ} {L L' : Euc4 →L[ℝ] ℝ} {x : Euc4}
    (h : HasFDerivAt f L x) (heq : ∀ v : Euc4, L v = L' v) : HasFDerivAt f L' x := by
  have : L = L' := ContinuousLinearMap.ext heq
  rwa [this] at h

private lemma hasFDerivAt_div_A6 {f g : Euc4 → ℝ} {L₁ L₂ : Euc4 →L[ℝ] ℝ} {x : Euc4}
    (hf : HasFDerivAt f L₁ x) (hg : HasFDerivAt g L₂ x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x)⁻¹ • L₁ - (f x / g x ^ 2) • L₂) x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • L₂) x :=
    (hasDerivAt_inv hgx).comp_hasFDerivAt x hg
  have hm := hf.mul hinv
  have hfn : (fun y => f y / g y) = (fun y => f y * (g y)⁻¹) := funext fun y => div_eq_mul_inv _ _
  rw [hfn]
  refine hasFDerivAt_eq_of_ext_A6 hm fun v => ?_
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hgx]; ring

/-! ## Section 1 — Partner-End Coordinate Map `HG_A6` -/

/-- Closed-form Euclidean endpoint map matching the partner sphere `G_of_delta_A6` in polar
tubular chart coordinates (`t₀ = -1` for Neck 1 bottom `gPos`, `t₀ = 1` for Neck 2 top `gNeg`). -/
def HG_A6 (t₀ : ℝ) (z : Euc4) : Euc4 :=
  let A := rc_A6 - sG_A6 * z 2
  let B := z 3
  WithLp.toLp 2 ![z 0, z 1, rc_A6 - Real.sqrt (A ^ 2 + B ^ 2),
    t₀ + (4 / Real.pi) * Real.arctan (B / A)]

private lemma HG_A6_A_pos {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) r_H_A6) :
    32 < rc_A6 - sG_A6 * z 2 := by
  have hz2 : |z 2| < r_H_A6 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (2 : Fin 4))
      (mem_ball_zero_iff.mp hz)
  have hprod : sG_A6 * |z 2| < 1 := by
    have h1 : (4 * rc_A6) * r_H_A6 < 1 := by
      unfold r_H_A6; field_simp [rc_A6_pos.ne']; norm_num
    nlinarith [sG_A6_pos, sG_A6_lt, r_H_A6_pos, abs_nonneg (z 2)]
  have hab : |sG_A6 * z 2| < 1 := by rwa [abs_mul, abs_of_pos sG_A6_pos]
  linarith [rc_A6_ge, (abs_lt.mp hab).2]

lemma HG_A6_zero (t₀ : ℝ) : HG_A6 t₀ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, t₀] := by
  ext i; fin_cases i
  · rfl
  · rfl
  · change rc_A6 - Real.sqrt ((rc_A6 - sG_A6 * 0) ^ 2 + 0 ^ 2) = 0
    rw [mul_zero, sub_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq rc_A6_pos.le, sub_self]
  · change t₀ + (4 / Real.pi) * Real.arctan (0 / (rc_A6 - sG_A6 * 0)) = t₀
    simp [Real.arctan_zero]

lemma HG_A6_contDiffOn (t₀ : ℝ) : ContDiffOn ℝ ∞ (HG_A6 t₀) (Metric.ball (0 : Euc4) r_H_A6) := by
  intro z hz
  have hA : 0 < rc_A6 - sG_A6 * z 2 := lt_trans (by norm_num) (HG_A6_A_pos hz)
  have hsq : 0 < (rc_A6 - sG_A6 * z 2) ^ 2 + z 3 ^ 2 := by positivity
  have hc (i : Fin 4) : ContDiffAt ℝ ∞ (fun y : Euc4 => y i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hAf : ContDiffAt ℝ ∞ (fun y : Euc4 => rc_A6 - sG_A6 * y 2) z :=
    contDiffAt_const.sub (contDiffAt_const.mul (hc 2))
  have hsqf : ContDiffAt ℝ ∞ (fun y : Euc4 => (rc_A6 - sG_A6 * y 2) ^ 2 + y 3 ^ 2) z :=
    (hAf.pow 2).add ((hc 3).pow 2)
  have hpi : ContDiffAt ℝ ∞ (fun y : Euc4 => fun i : Fin 4 =>
      ![y 0, y 1, rc_A6 - Real.sqrt ((rc_A6 - sG_A6 * y 2) ^ 2 + y 3 ^ 2),
        t₀ + (4 / Real.pi) * Real.arctan (y 3 / (rc_A6 - sG_A6 * y 2))] i) z := by
    refine contDiffAt_pi.mpr fun i => match i with
      | 0 => hc 0
      | 1 => hc 1
      | 2 => contDiffAt_const.sub (hsqf.sqrt hsq.ne')
      | 3 => contDiffAt_const.add (contDiffAt_const.mul
          (Real.contDiff_arctan.contDiffAt.comp z ((hc 3).div hAf hA.ne')))
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp z hpi).contDiffWithinAt

lemma HG_A6_fderiv_zero (t₀ : ℝ) (z : Euc4) :
    fderiv ℝ (HG_A6 t₀) 0 z =
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
        (0 : Euc 2 →L[ℝ] Euc 2) (euc4ToEuc2Prod z).1 +
          WithLp.toLp 2 ![sG_A6 * z 2, 0 * z 2 + ((4 / Real.pi) / rc_A6) * z 3]) := by
  let p (i : Fin 4) : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hp (i : Fin 4) : HasFDerivAt (fun y : Euc4 => y i) (p i) 0 := (p i).hasFDerivAt
  have hA : HasFDerivAt (fun y : Euc4 => rc_A6 - sG_A6 * y 2) ((-sG_A6) • p 2) 0 :=
    hasFDerivAt_eq_of_ext_A6 ((hasFDerivAt_const (𝕜 := ℝ) rc_A6 (0 : Euc4)).sub ((hp 2).const_mul sG_A6))
      fun v => by simp [p]
  have hA2 : HasFDerivAt (fun y : Euc4 => (rc_A6 - sG_A6 * y 2) ^ 2) ((-2 * rc_A6 * sG_A6) • p 2) 0 := by
    have hfn : (fun y : Euc4 => (rc_A6 - sG_A6 * y 2) ^ 2) =
        fun y => (rc_A6 - sG_A6 * y 2) * (rc_A6 - sG_A6 * y 2) := funext fun y => sq _
    rw [hfn]
    refine hasFDerivAt_eq_of_ext_A6 (hA.mul hA) fun v => ?_
    simp [p]; ring
  have hB2 : HasFDerivAt (fun y : Euc4 => y 3 ^ 2) (0 : Euc4 →L[ℝ] ℝ) 0 := by
    have hfn : (fun y : Euc4 => y 3 ^ 2) = fun y => y 3 * y 3 := funext fun y => sq _
    rw [hfn]
    refine hasFDerivAt_eq_of_ext_A6 ((hp 3).mul (hp 3)) fun v => ?_
    simp [p]
  have hsq : HasFDerivAt (fun y : Euc4 => (rc_A6 - sG_A6 * y 2) ^ 2 + y 3 ^ 2)
      ((-2 * rc_A6 * sG_A6) • p 2) 0 :=
    hasFDerivAt_eq_of_ext_A6 (hA2.add hB2) fun v => by simp
  have hsqrt : HasFDerivAt (fun y : Euc4 => Real.sqrt ((rc_A6 - sG_A6 * y 2) ^ 2 + y 3 ^ 2))
      ((-sG_A6) • p 2) 0 := by
    have hv : (rc_A6 - sG_A6 * (0 : Euc4) 2) ^ 2 + (0 : Euc4) 3 ^ 2 = rc_A6 ^ 2 := by
      have h02 : (0 : Euc4) 2 = 0 := rfl; have h03 : (0 : Euc4) 3 = 0 := rfl
      rw [h02, h03]; ring
    have hne : (rc_A6 - sG_A6 * (0 : Euc4) 2) ^ 2 + (0 : Euc4) 3 ^ 2 ≠ 0 := by
      rw [hv]; exact pow_ne_zero 2 rc_A6_pos.ne'
    refine hasFDerivAt_eq_of_ext_A6 ((Real.hasDerivAt_sqrt hne).comp_hasFDerivAt (0 : Euc4) hsq) fun v => ?_
    simp only [hv, Real.sqrt_sq rc_A6_pos.le, smul_apply, smul_eq_mul, p]
    field_simp [rc_A6_pos.ne']
  have hc2 : HasFDerivAt (fun y : Euc4 => rc_A6 - Real.sqrt ((rc_A6 - sG_A6 * y 2) ^ 2 + y 3 ^ 2))
      (sG_A6 • p 2) 0 :=
    hasFDerivAt_eq_of_ext_A6 ((hasFDerivAt_const (𝕜 := ℝ) rc_A6 (0 : Euc4)).sub hsqrt) fun v => by simp
  have hdiv : HasFDerivAt (fun y : Euc4 => y 3 / (rc_A6 - sG_A6 * y 2)) ((1 / rc_A6) • p 3) 0 := by
    have hne : rc_A6 - sG_A6 * (0 : Euc4) 2 ≠ 0 := by
      have h02 : (0 : Euc4) 2 = 0 := rfl; rw [h02, mul_zero, sub_zero]; exact rc_A6_pos.ne'
    refine hasFDerivAt_eq_of_ext_A6 (hasFDerivAt_div_A6 (hp 3) hA hne) fun v => ?_
    have h02 : (0 : Euc4) 2 = 0 := rfl; have h03 : (0 : Euc4) 3 = 0 := rfl
    simp only [h02, h03, mul_zero, sub_zero, zero_div, zero_smul, sub_zero, smul_apply, smul_eq_mul, p]
    ring
  have harctan : HasFDerivAt (fun y : Euc4 => Real.arctan (y 3 / (rc_A6 - sG_A6 * y 2)))
      ((1 / rc_A6) • p 3) 0 := by
    have hcomp := (Real.hasDerivAt_arctan ((0 : Euc4) 3 / (rc_A6 - sG_A6 * (0 : Euc4) 2))).comp_hasFDerivAt
      (0 : Euc4) hdiv
    refine hasFDerivAt_eq_of_ext_A6 hcomp fun v => by simp
  have hc3 : HasFDerivAt (fun y : Euc4 => t₀ + (4 / Real.pi) * Real.arctan (y 3 / (rc_A6 - sG_A6 * y 2)))
      (((4 / Real.pi) / rc_A6) • p 3) 0 :=
    hasFDerivAt_eq_of_ext_A6 ((hasFDerivAt_const (𝕜 := ℝ) t₀ (0 : Euc4)).add (harctan.const_mul (4 / Real.pi)))
      fun v => by simp [p]; ring
  let Lpi : Euc4 →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi fun i => match i with
    | 0 => p 0 | 1 => p 1 | 2 => sG_A6 • p 2 | 3 => ((4 / Real.pi) / rc_A6) • p 3
  have hpi : HasFDerivAt (fun y : Euc4 => fun i : Fin 4 => HG_A6 t₀ y i) Lpi 0 :=
    hasFDerivAt_pi.mpr fun i => match i with
      | 0 => hp 0 | 1 => hp 1 | 2 => hc2 | 3 => hc3
  have hfull : HasFDerivAt (HG_A6 t₀)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp Lpi) 0 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp (0 : Euc4) hpi
  rw [hfull.fderiv]
  ext i; fin_cases i <;> simp [Lpi, p, euc2ProdToEuc4, euc4ToEuc2Prod]

private lemma cos_sin_arctan_pos_A6 {A B : ℝ} (hA : 0 < A) :
    Real.sqrt (A ^ 2 + B ^ 2) * Real.cos (Real.arctan (B / A)) = A ∧
      Real.sqrt (A ^ 2 + B ^ 2) * Real.sin (Real.arctan (B / A)) = B := by
  have hsq : Real.sqrt (1 + (B / A) ^ 2) = Real.sqrt (A ^ 2 + B ^ 2) / A := by
    have h1 : 1 + (B / A) ^ 2 = (A ^ 2 + B ^ 2) / A ^ 2 := by field_simp [hA.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hA.le]
  have hρ : 0 < Real.sqrt (A ^ 2 + B ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · rw [Real.cos_arctan, hsq]; field_simp [hA.ne', hρ.ne']
  · rw [Real.sin_arctan, hsq]; field_simp [hA.ne', hρ.ne']

lemma chart1_A6_HG_eq {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) r_H_A6) :
    chart1_A6 (HG_A6 (-1) z) =
      psiS2xS2_A6 (WithLp.toLp 2 ![4 - z 1, yG_A6 - z 3, R_L_A6 + rc_A6 - sG_A6 * z 2, -z 0]) := by
  have hA : 0 < rc_A6 - sG_A6 * z 2 := lt_trans (by norm_num) (HG_A6_A_pos hz)
  obtain ⟨hcos, hsin⟩ := cos_sin_arctan_pos_A6 (B := z 3) hA
  have hθ : Real.pi / 2 + (Real.pi / 4) * ((HG_A6 (-1) z) 3 + 1) =
      Real.arctan (z 3 / (rc_A6 - sG_A6 * z 2)) + Real.pi / 2 := by
    change Real.pi / 2 + (Real.pi / 4) * (-1 + (4 / Real.pi) * Real.arctan (z 3 / (rc_A6 - sG_A6 * z 2)) + 1) = _
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  have hr : rc_A6 - (HG_A6 (-1) z) 2 = Real.sqrt ((rc_A6 - sG_A6 * z 2) ^ 2 + z 3 ^ 2) := by
    change rc_A6 - (rc_A6 - Real.sqrt ((rc_A6 - sG_A6 * z 2) ^ 2 + z 3 ^ 2)) = _; ring
  have hy_gt : 6 + W_H_A6 < yG_A6 - z 3 := by
    have hz3 : |z 3| < r_H_A6 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (3 : Fin 4))
        (mem_ball_zero_iff.mp hz)
    unfold yG_A6; linarith [(abs_lt.mp hz3).2, r_H_A6_lt]
  rw [chart1_A6_eq_att]; dsimp only
  rw [hθ, hr, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg, hsin, hcos]
  have hsub : yG_A6 + -z 3 = yG_A6 - z 3 := by ring
  have hadd : R_L_A6 + (rc_A6 - sG_A6 * z 2) = R_L_A6 + rc_A6 - sG_A6 * z 2 := by ring
  rw [hsub, hadd, att_A6_extMap_of_y_ge hy_gt]
  apply congrArg psiS2xS2_A6; ext i; fin_cases i
  · change 4 + -z 1 = 4 - z 1; ring
  · rfl
  · rfl
  · rfl

lemma chart2_A6_HG_eq {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) r_H_A6) :
    chart2_A6 (HG_A6 1 z) =
      psiS2xS2_A6 (WithLp.toLp 2 ![4 - z 1, yG_A6 + z 3, -(R_L_A6 + rc_A6) + sG_A6 * z 2, -z 0]) := by
  have hA : 0 < rc_A6 - sG_A6 * z 2 := lt_trans (by norm_num) (HG_A6_A_pos hz)
  obtain ⟨hcos, hsin⟩ := cos_sin_arctan_pos_A6 (B := z 3) hA
  have hθ : Real.pi + (Real.pi / 4) * ((HG_A6 1 z) 3 + 1) =
      (Real.arctan (z 3 / (rc_A6 - sG_A6 * z 2)) + Real.pi / 2) + Real.pi := by
    change Real.pi + (Real.pi / 4) * (1 + (4 / Real.pi) * Real.arctan (z 3 / (rc_A6 - sG_A6 * z 2)) + 1) = _
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  have hr : rc_A6 - (HG_A6 1 z) 2 = Real.sqrt ((rc_A6 - sG_A6 * z 2) ^ 2 + z 3 ^ 2) := by
    change rc_A6 - (rc_A6 - Real.sqrt ((rc_A6 - sG_A6 * z 2) ^ 2 + z 3 ^ 2)) = _; ring
  have hy_gt : 6 + W_H_A6 < yG_A6 + z 3 := by
    have hz3 : |z 3| < r_H_A6 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (3 : Fin 4))
        (mem_ball_zero_iff.mp hz)
    unfold yG_A6; linarith [(abs_lt.mp hz3).1, r_H_A6_lt]
  rw [chart2_A6_eq_att]; dsimp only
  rw [hθ, hr, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    neg_neg, mul_neg, hsin, hcos]
  have hx2 : -R_L_A6 + -(rc_A6 - sG_A6 * z 2) = -(R_L_A6 + rc_A6) + sG_A6 * z 2 := by ring
  rw [hx2, att_A6_extMap_of_y_ge hy_gt]
  apply congrArg psiS2xS2_A6; ext i; fin_cases i
  · change 4 + -z 1 = 4 - z 1; ring
  · rfl
  · rfl
  · rfl

private lemma mobiusTo4_scaled_southCap_A6 {δ : ℝ} (hδ : 0 < δ) {u : Euc 2} (hu : ‖u‖ < 3) :
    mobiusTo4_A6 (mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk u)) =
      sphereS2HemispherePlus (WithLp.toLp 2 ![4 - (δ • blendCapMap 0 u) 1, -(δ • blendCapMap 0 u) 0]) := by
  have hs_mem : smoothSouthCapDisk u ∈ SphereS2 := smoothSouthCapDisk_mem_sphere hu
  let w' : SphereS2 := ⟨mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk u),
    mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one hδ) ⟨smoothSouthCapDisk u, hs_mem⟩⟩
  have hw'_lt : w'.1 2 < 1 := by
    have hlt_s : (smoothSouthCapDisk u) 2 < 1 := by
      change smoothSouthCapLat (u 0 ^ 2 + u 1 ^ 2) < 1
      have hsq : u 0 ^ 2 + u 1 ^ 2 < 9 := by
        have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at h
        simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith [norm_nonneg u]
      exact lt_trans (smoothSouthCapLat_bounds (by positivity) hsq).2.1 zero_lt_one
    have hμ := mobiusSouthParam_abs_lt_one hδ
    have hden := mobiusBoostZ_denom_pos (w := ⟨smoothSouthCapDisk u, hs_mem⟩) hμ
    change (smoothSouthCapDisk u 2 + mobiusSouthParam δ) / (1 + mobiusSouthParam δ * smoothSouthCapDisk u 2) < 1
    rw [div_lt_one hden]; nlinarith [(abs_lt.mp hμ).2]
  have hmob := mobiusTo4_A6_of_neckSouthStereo hw'_lt
  have hns : neckSouthStereo w'.1 = δ • blendCapMap 0 u := neckSouthStereo_scaled_smoothSouthCapDisk hδ hu
  dsimp only at hmob; rw [hmob, hns]

lemma chart1_A6_HG_eq_gPos {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hr₀_le : ‖v1_A6‖ + δ * ε ≤ 1)
    {u v : Euc 2} (hu : ‖u‖ < 3)
    (hz : euc2ProdToEuc4 (δ • blendCapMap 0 u, (δ * ε) • v) ∈ Metric.ball (0 : Euc4) r_H_A6) :
    chart1_A6 (HG_A6 (-1) (euc2ProdToEuc4 (δ • blendCapMap 0 u, (δ * ε) • v))) =
      ((G_of_delta_A6 hδ).shiftFrame v1_A6 (δ * ε) (mul_pos hδ hε) hr₀_le).extMap (smoothSouthCapDisk u, v) := by
  rw [chart1_A6_HG_eq hz, psiS2xS2_A6_apply]
  have hs_mem : smoothSouthCapDisk u ∈ SphereS2 := smoothSouthCapDisk_mem_sphere hu
  have hs_ne : smoothSouthCapDisk u ≠ 0 := fun h0 => by
    have h := mem_sphere_zero_iff_norm.mp hs_mem; rw [h0, norm_zero] at h; norm_num at h
  change _ = (G_of_delta_A6 hδ).extMap (smoothSouthCapDisk u, v1_A6 + (δ * ε) • v)
  rw [G_of_delta_A6_extMap hδ hs_ne]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · dsimp only
    rw [unitVec3_of_mem_sphere hs_mem, mobiusTo4_scaled_southCap_A6 hδ hu]
    apply congrArg sphereS2HemispherePlus; ext i; fin_cases i <;> rfl
  · apply congrArg sphereS2HemispherePlus; ext i; fin_cases i
    · change yG_A6 - (δ * ε) * v 1 = yG_A6 - (v1_A6 1 + (δ * ε) * v 1); simp [v1_A6]
    · change R_L_A6 + rc_A6 - sG_A6 * ((δ * ε) * v 0) = -sG_A6 * (v1_A6 0 + (δ * ε) * v 0)
      unfold sG_A6 v1_A6; simp; ring

lemma chart2_A6_HG_eq_gNeg {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hr₀_le : ‖v2_A6‖ + δ * ε ≤ 1)
    {u v : Euc 2} (hu : ‖u‖ < 3)
    (hz : euc2ProdToEuc4 (δ • blendCapMap 0 u, (δ * ε) • reflectV1Euc2CLE v) ∈ Metric.ball (0 : Euc4) r_H_A6) :
    chart2_A6 (HG_A6 1 (euc2ProdToEuc4 (δ • blendCapMap 0 u, (δ * ε) • reflectV1Euc2CLE v))) =
      (((G_of_delta_A6 hδ).shiftFrame v2_A6 (δ * ε) (mul_pos hδ hε) hr₀_le).reverseOrientZ4D).extMap
        (reflectZEuc3CLE (smoothSouthCapDisk u), v) := by
  rw [chart2_A6_HG_eq hz, psiS2xS2_A6_apply]
  have hs_mem : smoothSouthCapDisk u ∈ SphereS2 := smoothSouthCapDisk_mem_sphere hu
  have hs_ne : smoothSouthCapDisk u ≠ 0 := fun h0 => by
    have h := mem_sphere_zero_iff_norm.mp hs_mem; rw [h0, norm_zero] at h; norm_num at h
  have href : reflectZEuc3CLE (reflectZEuc3CLE (smoothSouthCapDisk u)) = smoothSouthCapDisk u := by
    ext i; fin_cases i <;> simp [reflectZEuc3CLE]
  change _ = (G_of_delta_A6 hδ).extMap (reflectZEuc3CLE (reflectZEuc3CLE (smoothSouthCapDisk u)),
    v2_A6 + (δ * ε) • reflectV0Euc2CLE v)
  rw [href, G_of_delta_A6_extMap hδ hs_ne]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · dsimp only
    rw [unitVec3_of_mem_sphere hs_mem, mobiusTo4_scaled_southCap_A6 hδ hu]
    apply congrArg sphereS2HemispherePlus; ext i; fin_cases i <;> rfl
  · apply congrArg sphereS2HemispherePlus; ext i; fin_cases i
    · change yG_A6 + (δ * ε) * (-v 1) = yG_A6 - (v2_A6 1 + (δ * ε) * v 1)
      simp [v2_A6]; ring
    · change -(R_L_A6 + rc_A6) + sG_A6 * ((δ * ε) * v 0) = -sG_A6 * (v2_A6 0 + (δ * ε) * (-v 0))
      unfold sG_A6 v2_A6; simp; ring

/-! ## Section 2 — Clifford-Torus Endpoint Coordinate Map `HL_A6` -/

/-- Closed-form Euclidean endpoint map matching the Clifford torus `L_of_params_A6` in polar
tubular chart coordinates (`σ = 1` for Neck 1 top north pole, `σ = -1` for Neck 2 bottom south pole). -/
def HL_A6 (σ : ℝ) (z : Euc4) : Euc4 :=
  let pL := L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3])
  let X₀ := -pL 3
  let X₁ := 2 * (pL 1 + 2 * pL 0 ^ 2 - 2)
  let y := (pL 0 + X₁) / 2 - 7 / 2
  let A := yG_A6 - y
  let B := σ * R_L_A6 - pL 2
  WithLp.toLp 2 ![X₀, X₁, rc_A6 - Real.sqrt (A ^ 2 + B ^ 2),
    σ + (4 / Real.pi) * Real.arctan (B / A)]

private lemma HL_A6_w_ne {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : Euc4) :
    (WithLp.toLp 2 ![z 0, z 1, σ] : Euc 3) ≠ 0 := fun h0 => by
  have h2 := congrArg (fun w : Euc 3 => w 2) h0
  rcases hσ with rfl | rfl <;> norm_num at h2

private lemma D_L_A6_pole {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    D_L_A6 (WithLp.toLp 2 ![(0 : ℝ), 0, σ]) = 1 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  unfold D_L_A6
  have h0 : ((0 : ℝ) ^ 2 + σ ^ 2) ^ m_L_A6 + ((0 : ℝ) ^ 2) ^ m_L_A6 = 1 := by
    rw [zero_pow two_ne_zero, zero_add, hσ2, one_pow, zero_pow (by have := m_L_A6_ge_two; omega), add_zero]
  change (((0 : ℝ) ^ 2 + σ ^ 2) ^ m_L_A6 + ((0 : ℝ) ^ 2) ^ m_L_A6) ^ (1 / (2 * (m_L_A6 : ℝ))) = 1
  rw [h0, Real.one_rpow]

private lemma HL_A6_box_bounds {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : Euc4}
    (hz : z ∈ Metric.ball (0 : Euc4) r_H_A6) :
    let pL := L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3]);
    let X₁ := 2 * (pL 1 + 2 * pL 0 ^ 2 - 2);
    let y := (pL 0 + X₁) / 2 - 7 / 2;
    -9 / 2 ≤ y ∧ y ≤ -5 / 2 ∧ |4 + (-X₁)| ≤ 10 ∧ pL 2 ^ 2 + pL 3 ^ 2 ≤ 4 ∧
      |2 * (y + 7 / 2) + (-X₁)| ≤ 2 ∧ 25 < yG_A6 - y := by
  have hv_le : ‖(WithLp.toLp 2 ![z 2, -σ * z 3] : Euc 2)‖ ≤ 1 := by
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hz_lt : ‖z‖ < r_H_A6 := mem_ball_zero_iff.mp hz
    have hsq : ‖(WithLp.toLp 2 ![z 2, -σ * z 3] : Euc 2)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hmul : (-σ * z 3) ^ 2 = z 3 ^ 2 := by rw [mul_pow, neg_sq, hσ2, one_mul]
      rw [hmul]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have hle : ‖(WithLp.toLp 2 ![z 2, -σ * z 3] : Euc 2)‖ ≤ ‖z‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z 2, -σ * z 3] : Euc 2), norm_nonneg z]
    linarith [r_H_A6_lt]
  have htb := L_base_euc_A6_mem_thinBox (HL_A6_w_ne hσ z) hv_le
  set pL := L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3])
  have hp0 : |pL 0| < 1 / 4096 := htb.1
  have hp23 : pL 2 ^ 2 + pL 3 ^ 2 < (1 + 1 / 4096) ^ 2 := htb.2.2.2
  have hz1 : |z 1| < 1 / 1000000 :=
    (lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (1 : Fin 4))
      (mem_ball_zero_iff.mp hz)).trans r_H_A6_lt
  have hD_ge1 : 1 ≤ D_L_A6 (WithLp.toLp 2 ![z 0, z 1, σ]) := by
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hin : (1 : ℝ) ≤ (z 0 ^ 2 + σ ^ 2) ^ m_L_A6 + (z 1 ^ 2) ^ m_L_A6 := by
      have h1 : 1 ≤ (z 0 ^ 2 + σ ^ 2) ^ m_L_A6 := one_le_pow₀ (by nlinarith [sq_nonneg (z 0)])
      have h2 : 0 ≤ (z 1 ^ 2) ^ m_L_A6 := by positivity
      linarith
    exact Real.one_le_rpow hin (by positivity)
  have hb_lt : |z 1 / D_L_A6 (WithLp.toLp 2 ![z 0, z 1, σ])| < 1 / 1000000 := by
    have hD_pos : 0 < D_L_A6 (WithLp.toLp 2 ![z 0, z 1, σ]) := by linarith
    rw [abs_div, abs_of_pos hD_pos]
    exact (div_le_self (abs_nonneg (z 1)) hD_ge1).trans_lt hz1
  have hf1_lt : |f1_L_A6 (z 1 / D_L_A6 (WithLp.toLp 2 ![z 0, z 1, σ]))| < 1 / 1000 := by
    set b := z 1 / D_L_A6 (WithLp.toLp 2 ![z 0, z 1, σ])
    have hb2 : b ^ 2 < 1 / 1000000 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
    have hval : f1_L_A6 b = (11 / 16 + η_L_A6 / 2) * b + (5 / 16) * b ^ 2 := rfl
    unfold η_L_A6 at hval
    rw [hval, abs_lt]; constructor <;> linarith [(abs_lt.mp hb_lt).1, (abs_lt.mp hb_lt).2, sq_nonneg b]
  have hs_bd : |1 + (η_L_A6 / 16) * (-σ * z 3)| ≤ 2 := by
    have hz3 : |z 3| < 1 / 1000000 :=
      (lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (3 : Fin 4))
        (mem_ball_zero_iff.mp hz)).trans r_H_A6_lt
    have hσa : |-σ * z 3| < 1 / 1000000 := by rcases hσ with rfl | rfl <;> simpa using hz3
    unfold η_L_A6; rw [abs_le]; constructor <;> linarith [(abs_lt.mp hσa).1, (abs_lt.mp hσa).2]
  have hX1_lt : |2 * (pL 1 + 2 * pL 0 ^ 2 - 2)| < 1 / 100 := by
    have hEq : 2 * (pL 1 + 2 * pL 0 ^ 2 - 2) =
        2 * (f1_L_A6 (z 1 / D_L_A6 (WithLp.toLp 2 ![z 0, z 1, σ])) * (1 + (η_L_A6 / 16) * (-σ * z 3))) := by
      change 2 * ((2 - 2 * pL 0 ^ 2 +
        f1_L_A6 (z 1 / D_L_A6 (WithLp.toLp 2 ![z 0, z 1, σ])) * (1 + (η_L_A6 / 16) * (-σ * z 3))) +
        2 * pL 0 ^ 2 - 2) = _; ring
    rw [hEq, abs_mul, abs_of_pos two_pos, abs_mul]
    nlinarith [abs_nonneg (f1_L_A6 (z 1 / D_L_A6 (WithLp.toLp 2 ![z 0, z 1, σ]))),
      abs_nonneg (1 + (η_L_A6 / 16) * (-σ * z 3))]
  dsimp only
  refine ⟨?_, ?_, ?_, by linarith, ?_, ?_⟩
  · linarith [(abs_lt.mp hp0).1, (abs_lt.mp hX1_lt).1]
  · linarith [(abs_lt.mp hp0).2, (abs_lt.mp hX1_lt).2]
  · rw [abs_le]; constructor <;> linarith [(abs_lt.mp hX1_lt).1, (abs_lt.mp hX1_lt).2]
  · have hEq : 2 * ((pL 0 + 2 * (pL 1 + 2 * pL 0 ^ 2 - 2)) / 2 - 7 / 2 + 7 / 2) +
        -(2 * (pL 1 + 2 * pL 0 ^ 2 - 2)) = pL 0 := by ring
    rw [hEq]; linarith [hp0]
  · linarith [yG_A6_ge, (abs_lt.mp hp0).2, (abs_lt.mp hX1_lt).2]

lemma HL_A6_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    HL_A6 σ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, σ] := by
  have hD : D_L_A6 (WithLp.toLp 2 ![(0 : ℝ), 0, σ]) = 1 := D_L_A6_pole hσ
  have hp0 : L_base_euc_A6 (WithLp.toLp 2 ![(0 : ℝ), 0, σ], WithLp.toLp 2 ![(0 : ℝ), -σ * 0]) =
      WithLp.toLp 2 ![(0 : ℝ), 2, σ * R_L_A6, 0] := by
    ext i; fin_cases i
    · change (η_L_A6 / 8) * (0 : ℝ) = 0; ring
    · change 2 - 2 * ((η_L_A6 / 8) * 0) ^ 2 +
        f1_L_A6 (0 / D_L_A6 (WithLp.toLp 2 ![(0 : ℝ), 0, σ])) * (1 + (η_L_A6 / 16) * (-σ * 0)) = 2
      rw [hD, zero_div]; unfold f1_L_A6; ring
    · change R_L_A6 * (1 + (η_L_A6 / 16) * (-σ * 0)) * (σ / D_L_A6 (WithLp.toLp 2 ![(0 : ℝ), 0, σ])) = σ * R_L_A6
      rw [hD]; ring
    · change -(R_L_A6 * (1 + (η_L_A6 / 16) * (-σ * 0)) * (0 / D_L_A6 (WithLp.toLp 2 ![(0 : ℝ), 0, σ]))) = 0
      rw [hD]; ring
  have hy_eq : yG_A6 - ((0 + 2 * (2 + 2 * 0 ^ 2 - 2)) / 2 - 7 / 2) = rc_A6 := by unfold rc_A6; ring
  unfold HL_A6; dsimp only
  have hz0 : (0 : Euc4) 0 = 0 := rfl; have hz1 : (0 : Euc4) 1 = 0 := rfl
  have hz2 : (0 : Euc4) 2 = 0 := rfl; have hz3 : (0 : Euc4) 3 = 0 := rfl
  rw [hz0, hz1, hz2, hz3, hp0]
  ext i; fin_cases i
  · simp
  · simp
  · change rc_A6 - Real.sqrt ((yG_A6 - ((0 + 2 * (2 + 2 * 0 ^ 2 - 2)) / 2 - 7 / 2)) ^ 2 +
      (σ * R_L_A6 - σ * R_L_A6) ^ 2) = 0
    rw [hy_eq, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq rc_A6_pos.le, sub_self]
  · change σ + (4 / Real.pi) * Real.arctan ((σ * R_L_A6 - σ * R_L_A6) /
      (yG_A6 - ((0 + 2 * (2 + 2 * 0 ^ 2 - 2)) / 2 - 7 / 2))) = σ
    simp [Real.arctan_zero]

lemma HL_A6_contDiffOn {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContDiffOn ℝ ∞ (HL_A6 σ) (Metric.ball (0 : Euc4) r_H_A6) := by
  intro z hz
  have hA_pos : 0 < yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3]) 0 +
      2 * (L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3]) 1 +
      2 * L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3]) 0 ^ 2 - 2)) / 2 - 7 / 2) :=
    lt_trans (by norm_num) (HL_A6_box_bounds hσ hz).2.2.2.2.2
  have hc (i : Fin 4) : ContDiffAt ℝ ∞ (fun y : Euc4 => y i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun y : Euc4 =>
      (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) : Euc4 → Euc 3 × Euc 2) z := by
    refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp z
      (contDiffAt_pi.mpr fun i => match i with | 0 => hc 0 | 1 => hc 1 | 2 => contDiffAt_const)).prodMk
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp z
      (contDiffAt_pi.mpr fun i => match i with | 0 => hc 2 | 1 => contDiffAt_const.mul (hc 3)))
  have hpL_at : ContDiffAt ℝ ∞ L_base_euc_A6
      (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3]) :=
    L_base_euc_A6_contDiffOn.contDiffAt (isOpen_annularSphereDomain.mem_nhds ⟨HL_A6_w_ne hσ z, trivial⟩)
  have hpL : ContDiffAt ℝ ∞ (fun y : Euc4 =>
      L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3])) z :=
    ContDiffAt.comp (g := L_base_euc_A6) z hpL_at hq
  have hpLc (i : Fin 4) : ContDiffAt ℝ ∞ (fun y : Euc4 =>
      L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hpL
  have hX0 : ContDiffAt ℝ ∞ (fun y : Euc4 =>
      -(L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 3)) z := (hpLc 3).neg
  have hX1 : ContDiffAt ℝ ∞ (fun y : Euc4 =>
      2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
      2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2)) z :=
    contDiffAt_const.mul (((hpLc 1).add (contDiffAt_const.mul ((hpLc 0).pow 2))).sub contDiffAt_const)
  have hAf : ContDiffAt ℝ ∞ (fun y : Euc4 =>
      yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 +
      2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
      2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2)) / 2 - 7 / 2)) z :=
    contDiffAt_const.sub ((((hpLc 0).add hX1).div_const 2).sub contDiffAt_const)
  have hBf : ContDiffAt ℝ ∞ (fun y : Euc4 =>
      σ * R_L_A6 - L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 2) z :=
    contDiffAt_const.sub (hpLc 2)
  have hsq_pos : 0 < (yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3]) 0 +
      2 * (L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3]) 1 +
      2 * L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3]) 0 ^ 2 - 2)) / 2 - 7 / 2)) ^ 2 +
      (σ * R_L_A6 - L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3]) 2) ^ 2 := by
    positivity
  have hpi : ContDiffAt ℝ ∞ (fun y : Euc4 => fun i : Fin 4 => HL_A6 σ y i) z := by
    refine contDiffAt_pi.mpr fun i => match i with
      | 0 => hX0
      | 1 => hX1
      | 2 => contDiffAt_const.sub (((hAf.pow 2).add (hBf.pow 2)).sqrt hsq_pos.ne')
      | 3 => contDiffAt_const.add (contDiffAt_const.mul
          (Real.contDiff_arctan.contDiffAt.comp z (hBf.div hAf hA_pos.ne')))
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp z hpi).contDiffWithinAt

/-- Diagonal `2×2` horizontal derivative `P_L = diag(R_L_A6, 11/8 + η_L_A6)` of `HL_A6` at `0`. -/
def PL_A6 : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 ![R_L_A6 * w 0, (11 / 8 + η_L_A6) * w 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring }

lemma PL_A6_det_pos : 0 < LinearMap.det PL_A6.toLinearMap := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  have h1 : 0 < 11 / 8 + η_L_A6 := by unfold η_L_A6; norm_num
  have hR := R_L_A6_pos
  have hm00 : LinearMap.toMatrix B B PL_A6.toLinearMap 0 0 = R_L_A6 := by
    simp [B, PL_A6, LinearMap.toMatrix_apply]
  have hm11 : LinearMap.toMatrix B B PL_A6.toLinearMap 1 1 = 11 / 8 + η_L_A6 := by
    simp [B, PL_A6, LinearMap.toMatrix_apply]
  have hm01 : LinearMap.toMatrix B B PL_A6.toLinearMap 0 1 = 0 := by
    simp [B, PL_A6, LinearMap.toMatrix_apply]
  have hm10 : LinearMap.toMatrix B B PL_A6.toLinearMap 1 0 = 0 := by
    simp [B, PL_A6, LinearMap.toMatrix_apply]
  rw [hm00, hm11, hm01, hm10, mul_zero, sub_zero]
  exact mul_pos hR h1

/-- Normal coupling `K_L (X₀, X₁) = ((1/2) X₁, 0)` of `HL_A6` at `0` (with `(K_L X) 1 = 0`!). -/
def KL_A6 : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 ![(1 / 2 : ℝ) * X 1, 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by
        ext i; fin_cases i
        · simp; ring
        · simp }

lemma KL_A6_one (X : Euc 2) : (KL_A6 X) 1 = 0 := rfl

private lemma hasFDerivAt_D_L_A6_pole {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    HasFDerivAt (fun y : Euc4 => D_L_A6 (WithLp.toLp 2 ![y 0, y 1, σ])) (0 : Euc4 →L[ℝ] ℝ) 0 := by
  let p (i : Fin 4) : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hp (i : Fin 4) : HasFDerivAt (fun y : Euc4 => y i) (p i) 0 := (p i).hasFDerivAt
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hy0_sq : HasFDerivAt (fun y : Euc4 => y 0 ^ 2) (0 : Euc4 →L[ℝ] ℝ) 0 := by
    have hfn : (fun y : Euc4 => y 0 ^ 2) = fun y => y 0 * y 0 := funext fun y => sq _
    rw [hfn]; refine hasFDerivAt_eq_of_ext_A6 ((hp 0).mul (hp 0)) fun v => by simp
  have hy1_sq : HasFDerivAt (fun y : Euc4 => y 1 ^ 2) (0 : Euc4 →L[ℝ] ℝ) 0 := by
    have hfn : (fun y : Euc4 => y 1 ^ 2) = fun y => y 1 * y 1 := funext fun y => sq _
    rw [hfn]; refine hasFDerivAt_eq_of_ext_A6 ((hp 1).mul (hp 1)) fun v => by simp
  have h02 : HasFDerivAt (fun y : Euc4 => y 0 ^ 2 + σ ^ 2) (0 : Euc4 →L[ℝ] ℝ) 0 :=
    hasFDerivAt_eq_of_ext_A6 (hy0_sq.add (hasFDerivAt_const (𝕜 := ℝ) (σ ^ 2) (0 : Euc4))) fun v => by simp
  have hp1 : HasFDerivAt (fun y : Euc4 => (y 0 ^ 2 + σ ^ 2) ^ m_L_A6) (0 : Euc4 →L[ℝ] ℝ) 0 :=
    hasFDerivAt_eq_of_ext_A6
      ((hasDerivAt_pow m_L_A6 ((0 : Euc4) 0 ^ 2 + σ ^ 2)).comp_hasFDerivAt (0 : Euc4) h02) fun v => by simp
  have hp2 : HasFDerivAt (fun y : Euc4 => (y 1 ^ 2) ^ m_L_A6) (0 : Euc4 →L[ℝ] ℝ) 0 :=
    hasFDerivAt_eq_of_ext_A6
      ((hasDerivAt_pow m_L_A6 ((0 : Euc4) 1 ^ 2)).comp_hasFDerivAt (0 : Euc4) hy1_sq) fun v => by simp
  have hin : HasFDerivAt (fun y : Euc4 => (y 0 ^ 2 + σ ^ 2) ^ m_L_A6 + (y 1 ^ 2) ^ m_L_A6) (0 : Euc4 →L[ℝ] ℝ) 0 :=
    hasFDerivAt_eq_of_ext_A6 (hp1.add hp2) fun v => by simp
  have hval : ((0 : Euc4) 0 ^ 2 + σ ^ 2) ^ m_L_A6 + ((0 : Euc4) 1 ^ 2) ^ m_L_A6 = 1 := by
    have h00 : (0 : Euc4) 0 = 0 := rfl; have h01 : (0 : Euc4) 1 = 0 := rfl
    rw [h00, h01, zero_pow two_ne_zero, zero_add, hσ2, one_pow,
      zero_pow (by have := m_L_A6_ge_two; omega), add_zero]
  have hrp := (Real.hasDerivAt_rpow_const (p := 1 / (2 * (m_L_A6 : ℝ)))
    (Or.inl (by rw [hval]; norm_num : ((0 : Euc4) 0 ^ 2 + σ ^ 2) ^ m_L_A6 + ((0 : Euc4) 1 ^ 2) ^ m_L_A6 ≠ 0))).comp_hasFDerivAt
    (0 : Euc4) hin
  refine hasFDerivAt_eq_of_ext_A6 hrp fun v => by simp

lemma HL_A6_fderiv_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : Euc4) :
    let X := PL_A6 (euc4ToEuc2Prod z).1
    fderiv ℝ (HL_A6 σ) 0 z =
      euc2ProdToEuc4 (X, KL_A6 X +
        WithLp.toLp 2 ![(η_L_A6 / 16) * z 2,
          0 * z 2 + ((4 / Real.pi) * R_L_A6 * (η_L_A6 / 16) / rc_A6) * z 3]) := by
  let p (i : Fin 4) : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hp (i : Fin 4) : HasFDerivAt (fun y : Euc4 => y i) (p i) 0 := (p i).hasFDerivAt
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hD0 : D_L_A6 (WithLp.toLp 2 ![(0 : ℝ), 0, σ]) = 1 := D_L_A6_pole hσ
  have hD0' : D_L_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ]) = 1 := D_L_A6_pole hσ
  have hDne : D_L_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ]) ≠ 0 := by rw [hD0']; norm_num
  have hDd := hasFDerivAt_D_L_A6_pole hσ
  have hs_d : HasFDerivAt (fun y : Euc4 => 1 + (η_L_A6 / 16) * (-σ * y 3))
      ((-σ * (η_L_A6 / 16)) • p 3) 0 :=
    hasFDerivAt_eq_of_ext_A6
      ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0 : Euc4)).add (((hp 3).const_mul (-σ)).const_mul (η_L_A6 / 16)))
      fun v => by simp [p]; ring
  have ha_d : HasFDerivAt (fun y : Euc4 => y 0 / D_L_A6 (WithLp.toLp 2 ![y 0, y 1, σ])) (p 0) 0 :=
    hasFDerivAt_eq_of_ext_A6 (hasFDerivAt_div_A6 (hp 0) hDd hDne) fun v => by simp [hD0]
  have hb_d : HasFDerivAt (fun y : Euc4 => y 1 / D_L_A6 (WithLp.toLp 2 ![y 0, y 1, σ])) (p 1) 0 :=
    hasFDerivAt_eq_of_ext_A6 (hasFDerivAt_div_A6 (hp 1) hDd hDne) fun v => by simp [hD0]
  have hc_d : HasFDerivAt (fun y : Euc4 => σ / D_L_A6 (WithLp.toLp 2 ![y 0, y 1, σ])) (0 : Euc4 →L[ℝ] ℝ) 0 :=
    hasFDerivAt_eq_of_ext_A6 (hasFDerivAt_div_A6 (hasFDerivAt_const (𝕜 := ℝ) σ (0 : Euc4)) hDd hDne) fun v => by simp
  have hpL0_d : HasFDerivAt (fun y : Euc4 =>
      L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0)
      ((η_L_A6 / 8) • p 2) 0 := (hp 2).const_mul (η_L_A6 / 8)
  have hX0_d : HasFDerivAt (fun y : Euc4 =>
      -(L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 3))
      (R_L_A6 • p 0) 0 := by
    have hfn : (fun y : Euc4 =>
        -(L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 3)) =
        fun y => (R_L_A6 * (1 + (η_L_A6 / 16) * (-σ * y 3))) * (y 0 / D_L_A6 (WithLp.toLp 2 ![y 0, y 1, σ])) := by
      funext y
      change -(-(R_L_A6 * (1 + (η_L_A6 / 16) * (-σ * y 3)) * (y 0 / D_L_A6 (WithLp.toLp 2 ![y 0, y 1, σ])))) = _
      ring
    rw [hfn]
    refine hasFDerivAt_eq_of_ext_A6 ((hs_d.const_mul R_L_A6).mul ha_d) fun v => by simp [p]
  have hX1_d : HasFDerivAt (fun y : Euc4 =>
      2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
      2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2))
      ((11 / 8 + η_L_A6) • p 1) 0 := by
    have hfn : (fun y : Euc4 =>
        2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
        2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2)) =
        fun y => 2 * (f1_L_A6 (y 1 / D_L_A6 (WithLp.toLp 2 ![y 0, y 1, σ])) *
          (1 + (η_L_A6 / 16) * (-σ * y 3))) := by
      funext y
      change 2 * ((2 - 2 * ((η_L_A6 / 8) * y 2) ^ 2 +
        f1_L_A6 (y 1 / D_L_A6 (WithLp.toLp 2 ![y 0, y 1, σ])) * (1 + (η_L_A6 / 16) * (-σ * y 3))) +
        2 * ((η_L_A6 / 8) * y 2) ^ 2 - 2) = _
      ring
    rw [hfn]
    have hf1_d := (hasDerivAt_f1_L_A6 ((0 : Euc4) 1 / D_L_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ]))).comp_hasFDerivAt
      (0 : Euc4) hb_d
    refine hasFDerivAt_eq_of_ext_A6 ((hf1_d.mul hs_d).const_mul (2 : ℝ)) fun v => ?_
    have h01 : (0 : Euc4) 1 = 0 := rfl; have h03 : (0 : Euc4) 3 = 0 := rfl
    simp only [Function.comp_apply, h01, h03, zero_div, mul_zero, add_zero, f1_L_A6, f1Deriv_L_A6,
      smul_apply, add_apply, smul_eq_mul, p]
    ring
  have hpL2_d : HasFDerivAt (fun y : Euc4 =>
      L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 2)
      ((-R_L_A6 * (η_L_A6 / 16)) • p 3) 0 := by
    have hfn : (fun y : Euc4 =>
        L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 2) =
        fun y => (R_L_A6 * (1 + (η_L_A6 / 16) * (-σ * y 3))) * (σ / D_L_A6 (WithLp.toLp 2 ![y 0, y 1, σ])) := rfl
    rw [hfn]
    refine hasFDerivAt_eq_of_ext_A6 ((hs_d.const_mul R_L_A6).mul hc_d) fun v => ?_
    have h03 : (0 : Euc4) 3 = 0 := rfl
    simp only [hD0', h03, div_one, smul_apply, smul_zero, zero_add, smul_eq_mul, p]
    calc σ * (R_L_A6 * (-σ * (η_L_A6 / 16) * v 3))
        = -R_L_A6 * (η_L_A6 / 16) * σ ^ 2 * v 3 := by ring
      _ = -R_L_A6 * (η_L_A6 / 16) * v 3 := by rw [hσ2, mul_one]
  let dA : Euc4 →L[ℝ] ℝ := (-(1 / 2 : ℝ) * (11 / 8 + η_L_A6)) • p 1 + (-(η_L_A6 / 16)) • p 2
  have hA_d : HasFDerivAt (fun y : Euc4 =>
      yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 +
      2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
      2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2)) / 2 - 7 / 2))
      dA 0 := by
    have hfn : (fun y : Euc4 =>
        yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 +
        2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
        2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2)) / 2 - 7 / 2)) =
        fun y => yG_A6 - ((1 / 2 : ℝ) * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 +
        2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
        2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2)) - 7 / 2) := by
      funext y; ring
    rw [hfn]
    refine hasFDerivAt_eq_of_ext_A6
      ((hasFDerivAt_const (𝕜 := ℝ) yG_A6 (0 : Euc4)).sub
        (((hpL0_d.add hX1_d).const_mul (1 / 2 : ℝ)).sub (hasFDerivAt_const (𝕜 := ℝ) (7 / 2 : ℝ) (0 : Euc4))))
      fun v => by simp [dA, p]; ring
  let dB : Euc4 →L[ℝ] ℝ := (R_L_A6 * (η_L_A6 / 16)) • p 3
  have hB_d : HasFDerivAt (fun y : Euc4 =>
      σ * R_L_A6 - L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 2)
      dB 0 :=
    hasFDerivAt_eq_of_ext_A6 ((hasFDerivAt_const (𝕜 := ℝ) (σ * R_L_A6) (0 : Euc4)).sub hpL2_d)
      fun v => by simp [dB, p]
  have hA0 : yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ],
        WithLp.toLp 2 ![((0 : Euc4) 2), -σ * (0 : Euc4) 3]) 0 +
      2 * (L_base_euc_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ],
        WithLp.toLp 2 ![((0 : Euc4) 2), -σ * (0 : Euc4) 3]) 1 +
      2 * L_base_euc_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ],
        WithLp.toLp 2 ![((0 : Euc4) 2), -σ * (0 : Euc4) 3]) 0 ^ 2 - 2)) / 2 - 7 / 2) = rc_A6 := by
    have h01 : (0 : Euc4) 1 = 0 := rfl; have h02 : (0 : Euc4) 2 = 0 := rfl; have h03 : (0 : Euc4) 3 = 0 := rfl
    change yG_A6 - (((η_L_A6 / 8) * (0 : Euc4) 2 +
      2 * ((2 - 2 * ((η_L_A6 / 8) * (0 : Euc4) 2) ^ 2 +
        f1_L_A6 ((0 : Euc4) 1 / D_L_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ])) *
          (1 + (η_L_A6 / 16) * (-σ * (0 : Euc4) 3))) +
      2 * ((η_L_A6 / 8) * (0 : Euc4) 2) ^ 2 - 2)) / 2 - 7 / 2) = rc_A6
    rw [hD0', h01, h02, h03, zero_div]; unfold f1_L_A6 rc_A6; ring
  have hB0 : σ * R_L_A6 - L_base_euc_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ],
      WithLp.toLp 2 ![((0 : Euc4) 2), -σ * (0 : Euc4) 3]) 2 = 0 := by
    have h03 : (0 : Euc4) 3 = 0 := rfl
    change σ * R_L_A6 - R_L_A6 * (1 + (η_L_A6 / 16) * (-σ * (0 : Euc4) 3)) *
      (σ / D_L_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ])) = 0
    rw [hD0', h03]; ring
  have hsq_d : HasFDerivAt (fun y : Euc4 =>
      (yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 +
      2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
      2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2)) / 2 - 7 / 2)) ^ 2 +
      (σ * R_L_A6 - L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 2) ^ 2)
      ((2 * rc_A6) • dA) 0 := by
    have hfn : (fun y : Euc4 =>
        (yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 +
        2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
        2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2)) / 2 - 7 / 2)) ^ 2 +
        (σ * R_L_A6 - L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 2) ^ 2) =
        fun y => (yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 +
        2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
        2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2)) / 2 - 7 / 2)) *
        (yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 +
        2 * (L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 1 +
        2 * L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 0 ^ 2 - 2)) / 2 - 7 / 2)) +
        (σ * R_L_A6 - L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 2) *
        (σ * R_L_A6 - L_base_euc_A6 (WithLp.toLp 2 ![y 0, y 1, σ], WithLp.toLp 2 ![y 2, -σ * y 3]) 2) := by
      funext y; simp [sq]
    rw [hfn]
    refine hasFDerivAt_eq_of_ext_A6 ((hA_d.mul hA_d).add (hB_d.mul hB_d)) fun v => ?_
    simp only [add_apply, smul_apply, smul_eq_mul, hA0, hB0]; ring
  have hc2_d : HasFDerivAt (fun y : Euc4 => HL_A6 σ y 2) (-dA) 0 := by
    have hsq0 : (yG_A6 - ((L_base_euc_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ],
          WithLp.toLp 2 ![((0 : Euc4) 2), -σ * (0 : Euc4) 3]) 0 +
        2 * (L_base_euc_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ],
          WithLp.toLp 2 ![((0 : Euc4) 2), -σ * (0 : Euc4) 3]) 1 +
        2 * L_base_euc_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ],
          WithLp.toLp 2 ![((0 : Euc4) 2), -σ * (0 : Euc4) 3]) 0 ^ 2 - 2)) / 2 - 7 / 2)) ^ 2 +
        (σ * R_L_A6 - L_base_euc_A6 (WithLp.toLp 2 ![((0 : Euc4) 0), (0 : Euc4) 1, σ],
          WithLp.toLp 2 ![((0 : Euc4) 2), -σ * (0 : Euc4) 3]) 2) ^ 2 = rc_A6 ^ 2 := by
      rw [hA0, hB0]; ring
    have hsqrt := (Real.hasDerivAt_sqrt (by rw [hsq0]; exact pow_ne_zero 2 rc_A6_pos.ne')).comp_hasFDerivAt (0 : Euc4) hsq_d
    refine hasFDerivAt_eq_of_ext_A6 ((hasFDerivAt_const (𝕜 := ℝ) rc_A6 (0 : Euc4)).sub hsqrt) fun v => ?_
    simp only [hsq0, Real.sqrt_sq rc_A6_pos.le, neg_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul]
    field_simp [rc_A6_pos.ne']; ring
  have hc3_d : HasFDerivAt (fun y : Euc4 => HL_A6 σ y 3)
      (((4 / Real.pi) * R_L_A6 * (η_L_A6 / 16) / rc_A6) • p 3) 0 := by
    have hdiv := hasFDerivAt_div_A6 hB_d hA_d (by rw [hA0]; exact rc_A6_pos.ne')
    have harctan := (Real.hasDerivAt_arctan _).comp_hasFDerivAt (0 : Euc4) hdiv
    refine hasFDerivAt_eq_of_ext_A6 ((hasFDerivAt_const (𝕜 := ℝ) σ (0 : Euc4)).add (harctan.const_mul (4 / Real.pi))) fun v => ?_
    simp only [add_apply, sub_apply, zero_apply,
      smul_apply, smul_eq_mul, hA0, hB0, zero_div, zero_pow two_ne_zero, add_zero, div_one, zero_mul, sub_zero, dB, p]
    field_simp [rc_A6_pos.ne']; ring
  let Lpi : Euc4 →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi fun i => match i with
    | 0 => R_L_A6 • p 0 | 1 => (11 / 8 + η_L_A6) • p 1 | 2 => -dA
    | 3 => ((4 / Real.pi) * R_L_A6 * (η_L_A6 / 16) / rc_A6) • p 3
  have hpi : HasFDerivAt (fun y : Euc4 => fun i : Fin 4 => HL_A6 σ y i) Lpi 0 :=
    hasFDerivAt_pi.mpr fun i => match i with
      | 0 => hX0_d | 1 => hX1_d | 2 => hc2_d | 3 => hc3_d
  have hfull : HasFDerivAt (HL_A6 σ)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp Lpi) 0 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp (0 : Euc4) hpi
  rw [hfull.fderiv]
  ext i; fin_cases i
  · simp [Lpi, p, PL_A6, euc2ProdToEuc4, euc4ToEuc2Prod]
  · simp [Lpi, p, PL_A6, euc2ProdToEuc4, euc4ToEuc2Prod]
  · simp [Lpi, dA, p, PL_A6, KL_A6, euc2ProdToEuc4, euc4ToEuc2Prod]; ring
  · simp [Lpi, p, KL_A6, euc2ProdToEuc4, euc4ToEuc2Prod]

lemma chart1_A6_HL_eq {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) r_H_A6) :
    chart1_A6 (HL_A6 1 z) =
      psiS2xS2_A6 (L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, 1], WithLp.toLp 2 ![z 2, -z 3])) := by
  set pL := L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, 1], WithLp.toLp 2 ![z 2, -1 * z 3])
  set X₀ := -pL 3
  set X₁ := 2 * (pL 1 + 2 * pL 0 ^ 2 - 2)
  set y := (pL 0 + X₁) / 2 - 7 / 2
  set A := yG_A6 - y
  set B := 1 * R_L_A6 - pL 2
  have hbd := HL_A6_box_bounds (Or.inl rfl) hz
  have hA : 0 < A := lt_trans (by norm_num) hbd.2.2.2.2.2
  obtain ⟨hcos, hsin⟩ := cos_sin_arctan_pos_A6 (B := B) hA
  have hθ : Real.pi / 2 + (Real.pi / 4) * ((HL_A6 1 z) 3 + 1) = Real.arctan (B / A) + Real.pi := by
    change Real.pi / 2 + (Real.pi / 4) * (1 + (4 / Real.pi) * Real.arctan (B / A) + 1) = _
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  have hr : rc_A6 - (HL_A6 1 z) 2 = Real.sqrt (A ^ 2 + B ^ 2) := by
    change rc_A6 - (rc_A6 - Real.sqrt (A ^ 2 + B ^ 2)) = _; ring
  rw [chart1_A6_eq_att]; dsimp only
  rw [hθ, hr, Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg, hcos, hsin]
  have hy_eq : yG_A6 + -A = y := by dsimp only [A]; ring
  have hx2_eq : R_L_A6 + -B = pL 2 := by dsimp only [B]; ring
  rw [hy_eq, hx2_eq]
  change att_A6.extMap (sphereS2HemispherePlus (WithLp.toLp 2 ![y, pL 2]), WithLp.toLp 2 ![-X₁, -X₀]) = _
  have h_arch := att_A6_extMap_near_arch (y := y) (x₂ := pL 2) (u₀ := -X₁) (u₁ := -X₀)
    hbd.1 hbd.2.1 hbd.2.2.1 (by dsimp only [X₀]; rw [neg_neg]; exact hbd.2.2.2.1) hbd.2.2.2.2.1
  rw [h_arch]
  have hpL_eq : pL = L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, 1], WithLp.toLp 2 ![z 2, -z 3]) := by
    dsimp only [pL]; congr 2; ext i; fin_cases i <;> simp
  rw [← hpL_eq]
  apply congrArg psiS2xS2_A6; ext i; fin_cases i
  · change 2 * (y + 7 / 2) + -X₁ = pL 0; dsimp only [y]; ring
  · change 2 - -X₁ / 2 - 2 * (2 * (y + 7 / 2) + -X₁) ^ 2 = pL 1; dsimp only [y, X₁]; ring
  · rfl
  · change -X₀ = pL 3; dsimp only [X₀]; ring

lemma chart2_A6_HL_eq {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) r_H_A6) :
    chart2_A6 (HL_A6 (-1) z) =
      psiS2xS2_A6 (L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, -1], WithLp.toLp 2 ![z 2, z 3])) := by
  set pL := L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, -1], WithLp.toLp 2 ![z 2, -(-1) * z 3])
  set X₀ := -pL 3
  set X₁ := 2 * (pL 1 + 2 * pL 0 ^ 2 - 2)
  set y := (pL 0 + X₁) / 2 - 7 / 2
  set A := yG_A6 - y
  set B := (-1) * R_L_A6 - pL 2
  have hbd := HL_A6_box_bounds (Or.inr rfl) hz
  have hA : 0 < A := lt_trans (by norm_num) hbd.2.2.2.2.2
  obtain ⟨hcos, hsin⟩ := cos_sin_arctan_pos_A6 (B := B) hA
  have hθ : Real.pi + (Real.pi / 4) * ((HL_A6 (-1) z) 3 + 1) = Real.arctan (B / A) + Real.pi := by
    change Real.pi + (Real.pi / 4) * (-1 + (4 / Real.pi) * Real.arctan (B / A) + 1) = _
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  have hr : rc_A6 - (HL_A6 (-1) z) 2 = Real.sqrt (A ^ 2 + B ^ 2) := by
    change rc_A6 - (rc_A6 - Real.sqrt (A ^ 2 + B ^ 2)) = _; ring
  rw [chart2_A6_eq_att]; dsimp only
  rw [hθ, hr, Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg, hcos, hsin]
  have hy_eq : yG_A6 + -A = y := by dsimp only [A]; ring
  have hx2_eq : -R_L_A6 + -B = pL 2 := by dsimp only [B]; ring
  rw [hy_eq, hx2_eq]
  change att_A6.extMap (sphereS2HemispherePlus (WithLp.toLp 2 ![y, pL 2]), WithLp.toLp 2 ![-X₁, -X₀]) = _
  have h_arch := att_A6_extMap_near_arch (y := y) (x₂ := pL 2) (u₀ := -X₁) (u₁ := -X₀)
    hbd.1 hbd.2.1 hbd.2.2.1 (by dsimp only [X₀]; rw [neg_neg]; exact hbd.2.2.2.1) hbd.2.2.2.2.1
  rw [h_arch]
  have hpL_eq : pL = L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, -1], WithLp.toLp 2 ![z 2, z 3]) := by
    dsimp only [pL]; congr 2; ext i; fin_cases i <;> simp
  rw [← hpL_eq]
  apply congrArg psiS2xS2_A6; ext i; fin_cases i
  · change 2 * (y + 7 / 2) + -X₁ = pL 0; dsimp only [y]; ring
  · change 2 - -X₁ / 2 - 2 * (2 * (y + 7 / 2) + -X₁) ^ 2 = pL 1; dsimp only [y, X₁]; ring
  · rfl
  · change -X₀ = pL 3; dsimp only [X₀]; ring

lemma chart1_A6_HL_eq_L {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hr₀_le : δ * ε ≤ 1)
    {u v : Euc 2} (hu : ‖u‖ < 3)
    (hz : euc2ProdToEuc4 (δ • blendCapMap 1 u, (δ * ε) • reflectV1Euc2CLE v) ∈ Metric.ball (0 : Euc4) r_H_A6) :
    chart1_A6 (HL_A6 1 (euc2ProdToEuc4 (δ • blendCapMap 1 u, (δ * ε) • reflectV1Euc2CLE v))) =
      (L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le).extMap (smoothNorthCapDiskL u, v) := by
  rw [chart1_A6_HL_eq hz, L_of_params_A6_extMap hδ (mul_pos hδ hε) hr₀_le]
  have hs_mem : smoothNorthCapDiskL u ∈ SphereS2 := smoothNorthCapDiskL_mem_sphere hu
  rw [unitVec3_of_mem_sphere hs_mem]
  have hsq : u 0 ^ 2 + u 1 ^ 2 < 9 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith [norm_nonneg u]
  have hw2_pos : 0 < (sphereLatStretch δ⁻¹ (smoothNorthCapDiskL u)) 2 := by
    have hz_pos : 0 < (smoothNorthCapDiskL u) 2 := (smoothNorthCapLatL_bounds (by positivity) hsq).1
    change 0 < (δ⁻¹ * smoothNorthCapDiskL u 2) / Real.sqrt _
    have hrad : 0 < Real.sqrt (smoothNorthCapDiskL u 0 ^ 2 + smoothNorthCapDiskL u 1 ^ 2 +
        (δ⁻¹ * smoothNorthCapDiskL u 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact div_pos (mul_pos (inv_pos.mpr hδ) hz_pos) hrad
  rw [L_base_euc_A6_polar_formula hw2_pos.ne']
  have hpol := neckPolarGnomonic_scaled_smoothNorthCapDiskL hδ hu
  congr 1; apply congrArg L_base_euc_A6; refine Prod.ext ?_ ?_
  · ext i; fin_cases i
    · change (δ • blendCapMap 1 u) 0 = (neckPolarGnomonic (sphereLatStretch δ⁻¹ (smoothNorthCapDiskL u))) 0
      rw [hpol]
    · change (δ • blendCapMap 1 u) 1 = (neckPolarGnomonic (sphereLatStretch δ⁻¹ (smoothNorthCapDiskL u))) 1
      rw [hpol]
    · simp [hw2_pos]
  · ext i; fin_cases i
    · change (δ * ε) * v 0 = (δ * ε) * v 0; rfl
    · change -((δ * ε) * (-v 1)) = (δ * ε) * v 1; ring

lemma chart2_A6_HL_eq_L {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hr₀_le : δ * ε ≤ 1)
    {u v : Euc 2} (hu : ‖u‖ < 3)
    (hz : euc2ProdToEuc4 (δ • blendCapMap 1 u, (δ * ε) • v) ∈ Metric.ball (0 : Euc4) r_H_A6) :
    chart2_A6 (HL_A6 (-1) (euc2ProdToEuc4 (δ • blendCapMap 1 u, (δ * ε) • v))) =
      (L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le).extMap (smoothSouthCapDiskL u, v) := by
  rw [chart2_A6_HL_eq hz, L_of_params_A6_extMap hδ (mul_pos hδ hε) hr₀_le]
  have hs_mem : smoothSouthCapDiskL u ∈ SphereS2 := smoothSouthCapDiskL_mem_sphere hu
  rw [unitVec3_of_mem_sphere hs_mem]
  have hsq : u 0 ^ 2 + u 1 ^ 2 < 9 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith [norm_nonneg u]
  have hw2_neg : (sphereLatStretch δ⁻¹ (smoothSouthCapDiskL u)) 2 < 0 := by
    have hz_pos : 0 < (smoothNorthCapDiskL u) 2 := (smoothNorthCapLatL_bounds (by positivity) hsq).1
    have hz_neg : (smoothSouthCapDiskL u) 2 < 0 := by
      change -(smoothNorthCapDiskL u 2) < 0; linarith
    change (δ⁻¹ * smoothSouthCapDiskL u 2) / Real.sqrt _ < 0
    have hsq_pos : 0 < (δ⁻¹ * smoothSouthCapDiskL u 2) ^ 2 :=
      sq_pos_of_neg (mul_neg_of_pos_of_neg (inv_pos.mpr hδ) hz_neg)
    have hrad : 0 < Real.sqrt (smoothSouthCapDiskL u 0 ^ 2 + smoothSouthCapDiskL u 1 ^ 2 +
        (δ⁻¹ * smoothSouthCapDiskL u 2) ^ 2) :=
      Real.sqrt_pos.mpr (by linarith [sq_nonneg (smoothSouthCapDiskL u 0), sq_nonneg (smoothSouthCapDiskL u 1)])
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (inv_pos.mpr hδ) hz_neg) hrad
  rw [L_base_euc_A6_polar_formula hw2_neg.ne]
  have hpol := neckPolarGnomonic_scaled_smoothSouthCapDiskL hδ hu
  congr 1; apply congrArg L_base_euc_A6; refine Prod.ext ?_ ?_
  · ext i; fin_cases i
    · change (δ • blendCapMap 1 u) 0 = (neckPolarGnomonic (sphereLatStretch δ⁻¹ (smoothSouthCapDiskL u))) 0
      rw [hpol]
    · change (δ • blendCapMap 1 u) 1 = (neckPolarGnomonic (sphereLatStretch δ⁻¹ (smoothSouthCapDiskL u))) 1
      rw [hpol]
    · simp [not_lt.mpr hw2_neg.le]
  · ext i; fin_cases i <;> rfl

/-! ## Section 3 — Modular Avoidance Lemmas & `Step3PreparedSmoothNeckWitness5D` -/

private lemma exists_blendCapMap_bound_A6 (lam : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : Euc 2, ‖u‖ ≤ 5 / 2 → ‖blendCapMap lam u‖ ≤ M := by
  have hcont : ContinuousOn (blendCapMap lam) (Metric.closedBall (0 : Euc 2) (5 / 2)) := by
    intro u hu
    have hlt : ‖u‖ < 3 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hu) (by norm_num)
    exact (((contDiffAt_blendCapMap_A6 (lam := lam) hlt).comp u
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Euc 2) (5 / 2)).image_of_continuousOn hcont).isBounded.subset_closedBall 0
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u hu => ?_⟩
  exact (mem_closedBall_zero_iff.mp (hM ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩)).trans (le_max_left _ _)

private lemma neckH_bounds_A6 (s : ℝ) : -1 ≤ neckH s ∧ neckH s ≤ 1 := by
  unfold neckH
  constructor <;> linarith [Real.smoothTransition.nonneg (4 * (1 / 8 - s)),
    Real.smoothTransition.le_one (4 * (1 / 8 - s))]

private lemma neckH_eq_neg_one_iff_A6 (s : ℝ) : neckH s = -1 ↔ 1 / 8 ≤ s := by
  constructor
  · intro h
    by_contra hlt; push Not at hlt
    have hpos := Real.smoothTransition.pos_of_pos (show 0 < 4 * (1 / 8 - s) by linarith)
    unfold neckH at h; linarith
  · exact neckH_of_ge

private lemma neckH_eq_one_iff_A6 (s : ℝ) : neckH s = 1 ↔ s ≤ -1 / 8 := by
  constructor
  · intro h
    by_contra hgt; push Not at hgt
    have hlt := Real.smoothTransition.lt_one_of_lt_one (show 4 * (1 / 8 - s) < 1 by linarith)
    unfold neckH at h; linarith
  · exact neckH_of_le

private lemma neckModelMapZ_zero_coords_A6 (c ε : ℝ) (w : Euc 3) :
    (euc4ToEuc2Prod (neckModelMapZ c ε (w, 0))).1 = neckSourceHorizontal c w ∧
      neckModelMapZ c ε (w, 0) 2 = 0 ∧
      neckModelMapZ c ε (w, 0) 3 = neckH (2 * (w 2 - c)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i
    · change (neckR (2 * (w 2 - c)) + ε * 0 * _) * _ = _; simp [neckSourceHorizontal]
    · change (neckR (2 * (w 2 - c)) + ε * 0 * _) * _ = _; simp [neckSourceHorizontal]
  · change ε * (0 : Euc 2) 0 = 0; simp
  · change neckH (2 * (w 2 - c)) + ε * (0 : Euc 2) 1 * _ = _; simp

private lemma HG_off_disj_cores_A6 {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hr₀_le : r₀ ≤ 1) (hb₁ : ‖v1_A6‖ + r₀ ≤ 1) (hb₂ : ‖v2_A6‖ + r₀ ≤ 1)
    {t₀ : ℝ} (ht₀ : t₀ = -1 ∨ t₀ = 1) {z : Euc4}
    (hz : z ∈ Metric.ball (0 : Euc4) r_H_A6) (hz2 : z 2 = 0)
    (hz3 : if t₀ = -1 then 0 < z 3 else z 3 < 0) :
    let pt := if t₀ = -1 then chart1_A6 (HG_A6 (-1) z) else chart2_A6 (HG_A6 1 z)
    (∀ w : SphereS2, pt ≠ (L_of_params_A6 hδ hr₀ hr₀_le).core w) ∧
    (∀ w : SphereS2, pt ≠ ((G_of_delta_A6 hδ).shiftFrame v1_A6 r₀ hr₀ hb₁).core w) ∧
    (∀ w : SphereS2, pt ≠ (((G_of_delta_A6 hδ).shiftFrame v2_A6 r₀ hr₀ hb₂).reverseOrientZ4D).core w) := by
  have hw_ne : ∀ w : SphereS2, w.1 ≠ 0 := fun w h0 => by
    have h := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at h; norm_num at h
  rcases ht₀ with rfl | rfl
  · simp only [↓reduceIte] at hz3 ⊢
    rw [chart1_A6_HG_eq hz, hz2, mul_zero, sub_zero]
    refine ⟨fun w hEq => ?_, fun w hEq => ?_, fun w hEq => ?_⟩
    · rw [L_of_params_A6_core hδ hr₀ hr₀_le] at hEq
      have hx2 := congrArg (fun x : Euc4 => x 2) (psiS2xS2_A6_injective hEq)
      have hle := (abs_le.mp (L_base_euc_A6_abs_x2_le_R (hw_ne ⟨_, sphereLatStretch_mem_sphere (inv_pos.mpr hδ) w⟩))).2
      change R_L_A6 + rc_A6 = _ at hx2; linarith [rc_A6_pos]
    · have hy := G0_A6_second_y_ge (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph w)
        (v := ⟨v1_A6 + r₀ • 0, by simpa [mem_closedBall_zero_iff, norm_v1_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩) hEq
      have hv1 : (v1_A6 + r₀ • (0 : Euc 2)) 1 = 0 := by simp [v1_A6]
      have h1 : yG_A6 - z 3 = yG_A6 - (v1_A6 + r₀ • (0 : Euc 2)) 1 := hy.1
      linarith
    · have hy := G0_A6_second_y_ge (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph (reflectZSphereS2 w))
        (v := ⟨v2_A6 + r₀ • (reflectV0Euc2CLE 0), by simpa [mem_closedBall_zero_iff, norm_v2_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩) hEq
      have hv1 : (v2_A6 + r₀ • (reflectV0Euc2CLE 0)) 1 = 0 := by simp [v2_A6, reflectV0Euc2CLE]
      have h1 : yG_A6 - z 3 = yG_A6 - (v2_A6 + r₀ • (reflectV0Euc2CLE 0)) 1 := hy.1
      linarith
  · simp only [show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte] at hz3 ⊢
    rw [chart2_A6_HG_eq hz, hz2, mul_zero, add_zero]
    refine ⟨fun w hEq => ?_, fun w hEq => ?_, fun w hEq => ?_⟩
    · rw [L_of_params_A6_core hδ hr₀ hr₀_le] at hEq
      have hx2 := congrArg (fun x : Euc4 => x 2) (psiS2xS2_A6_injective hEq)
      have hlo := (abs_le.mp (L_base_euc_A6_abs_x2_le_R (hw_ne ⟨_, sphereLatStretch_mem_sphere (inv_pos.mpr hδ) w⟩))).1
      change -(R_L_A6 + rc_A6) = _ at hx2; linarith [rc_A6_pos]
    · have hy := G0_A6_second_y_ge (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph w)
        (v := ⟨v1_A6 + r₀ • 0, by simpa [mem_closedBall_zero_iff, norm_v1_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩) hEq
      have hv1 : (v1_A6 + r₀ • (0 : Euc 2)) 1 = 0 := by simp [v1_A6]
      have h1 : yG_A6 + z 3 = yG_A6 - (v1_A6 + r₀ • (0 : Euc 2)) 1 := hy.1
      linarith
    · have hy := G0_A6_second_y_ge (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph (reflectZSphereS2 w))
        (v := ⟨v2_A6 + r₀ • (reflectV0Euc2CLE 0), by simpa [mem_closedBall_zero_iff, norm_v2_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩) hEq
      have hv1 : (v2_A6 + r₀ • (reflectV0Euc2CLE 0)) 1 = 0 := by simp [v2_A6, reflectV0Euc2CLE]
      have h1 : yG_A6 + z 3 = yG_A6 - (v2_A6 + r₀ • (reflectV0Euc2CLE 0)) 1 := hy.1
      linarith

private lemma HL_off_disj_cores_A6 {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hr₀_le : r₀ ≤ 1) (hb₁ : ‖v1_A6‖ + r₀ ≤ 1) (hb₂ : ‖v2_A6‖ + r₀ ≤ 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : Euc4}
    (hz : z ∈ Metric.ball (0 : Euc4) r_H_A6) (hz3 : z 3 ≠ 0) :
    let pt := if σ = 1 then chart1_A6 (HL_A6 1 z) else chart2_A6 (HL_A6 (-1) z)
    (∀ w : SphereS2, pt ≠ (L_of_params_A6 hδ hr₀ hr₀_le).core w) ∧
    (∀ w : SphereS2, pt ≠ ((G_of_delta_A6 hδ).shiftFrame v1_A6 r₀ hr₀ hb₁).core w) ∧
    (∀ w : SphereS2, pt ≠ (((G_of_delta_A6 hδ).shiftFrame v2_A6 r₀ hr₀ hb₂).reverseOrientZ4D).core w) := by
  have hv_lt : ‖(WithLp.toLp 2 ![z 2, -σ * z 3] : Euc 2)‖ ≤ 1 := by
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hz_lt : ‖z‖ < r_H_A6 := mem_ball_zero_iff.mp hz
    have hsq : ‖(WithLp.toLp 2 ![z 2, -σ * z 3] : Euc 2)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hmul : (-σ * z 3) ^ 2 = z 3 ^ 2 := by rw [mul_pow, neg_sq, hσ2, one_mul]
      rw [hmul]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![z 2, -σ * z 3] : Euc 2), norm_nonneg z, r_H_A6_lt]
  have hpt_eq : (if σ = 1 then chart1_A6 (HL_A6 1 z) else chart2_A6 (HL_A6 (-1) z)) =
      psiS2xS2_A6 (L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3])) := by
    rcases hσ with rfl | rfl
    · simp only [↓reduceIte, chart1_A6_HL_eq hz]; congr 3; ext i; fin_cases i <;> simp
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, chart2_A6_HL_eq hz]; congr 3; ext i; fin_cases i <;> simp
  dsimp only; rw [hpt_eq]
  have hw_ne := HL_A6_w_ne hσ z
  have htb := L_base_euc_A6_mem_thinBox hw_ne hv_lt
  refine ⟨fun w hEq => ?_, fun w hEq => ?_, fun w hEq => ?_⟩
  · rw [L_of_params_A6_core hδ hr₀ hr₀_le] at hEq
    have hxEq := psiS2xS2_A6_injective hEq
    have hunit : L_base_euc_A6 (unitVec3 (WithLp.toLp 2 ![z 0, z 1, σ]), WithLp.toLp 2 ![z 2, -σ * z 3]) =
        L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3]) :=
      L_base_euc_A6_homog hw_ne (inv_pos.mpr (norm_pos_iff.mpr hw_ne)) _
    rw [← hunit] at hxEq
    have hs_mem := sphereLatStretch_mem_sphere (inv_pos.mpr hδ) w
    let q₁ : SphereS2 × Euc 2 :=
      (⟨unitVec3 (WithLp.toLp 2 ![z 0, z 1, σ]), unitVec3_mem_sphere hw_ne⟩,
        WithLp.toLp 2 ![z 2, -σ * z 3])
    let q₂ : SphereS2 × Euc 2 := (⟨sphereLatStretch δ⁻¹ w.1, hs_mem⟩, 0)
    have hq₁ : q₁ ∈ (Set.univ : Set SphereS2) ×ˢ Metric.closedBall (0 : Euc 2) 2 :=
      ⟨trivial, mem_closedBall_zero_iff.mpr (hv_lt.trans (by norm_num))⟩
    have hq₂ : q₂ ∈ (Set.univ : Set SphereS2) ×ˢ Metric.closedBall (0 : Euc 2) 2 :=
      ⟨trivial, mem_closedBall_self (by norm_num)⟩
    have hinj := L_base_euc_A6_injOn_ball2 (x₁ := q₁) hq₁ (x₂ := q₂) hq₂ hxEq
    have hv1 := congrArg (fun p : SphereS2 × Euc 2 => p.2 1) hinj
    change -σ * z 3 = 0 at hv1
    rcases hσ with rfl | rfl <;> exact hz3 (by linarith)
  · have hy := G0_A6_second_y_ge (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph w)
      (v := ⟨v1_A6 + r₀ • 0, by simpa [mem_closedBall_zero_iff, norm_v1_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩) hEq
    linarith [htb.2.2.1, hy.2.2]
  · have hy := G0_A6_second_y_ge (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph (reflectZSphereS2 w))
      (v := ⟨v2_A6 + r₀ • (reflectV0Euc2CLE 0), by simpa [mem_closedBall_zero_iff, norm_v2_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩) hEq
    linarith [htb.2.2.1, hy.2.2]

private lemma neck1_avoid_rest_A6 {δ ε εB₁ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hεB₁ : 0 < εB₁)
    (hεB₁_le : εB₁ ≤ 1 / 16) (hε_le16 : ε ≤ 1 / 16)
    (hr₀_le : δ * ε ≤ 1) (hb₁ : ‖v1_A6‖ + δ * ε ≤ 1) (hb₂ : ‖v2_A6‖ + δ * ε ≤ 1)
    (hball_in : ∀ (lam : ℝ), lam = 0 ∨ lam = 1 → ∀ (u w_n : Euc 2), ‖u‖ ≤ 5 / 2 → ‖w_n‖ ≤ 2 * δ →
      euc2ProdToEuc4 (δ • blendCapMap lam u, w_n) ∈ Metric.ball (0 : Euc4) r_H_A6)
    {Ψ₁ : Euc4 → Euc4}
    (hΨ₁_lo : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₁ → |z 3 + 1| ≤ 2 * εB₁ →
      Ψ₁ z = HG_A6 (-1) (euc2ProdToEuc4 (δ • blendCapMap 0 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])))
    (hΨ₁_hi : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₁ → |z 3 - 1| ≤ 2 * εB₁ →
      Ψ₁ z = HL_A6 1 (euc2ProdToEuc4 (δ • blendCapMap 1 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])))
    (hΨ₁_int : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → z 2 = 0 → |z 3| ≤ 1 - 2 * εB₁ → |(Ψ₁ z) 3| < 1)
    (hlo₁ : ∀ (u v : Euc 2), ‖u‖ ≤ 5 / 2 → ‖v‖ ≤ 3 / 2 →
      chart1_A6 (Ψ₁ (neckFlatLower ε u v)) =
        ((G_of_delta_A6 hδ).shiftFrame v1_A6 (δ * ε) (mul_pos hδ hε) hb₁).extMap (smoothSouthCapDisk u, v))
    (hhi₁ : ∀ (u v : Euc 2), ‖u‖ ≤ 5 / 2 → ‖v‖ ≤ 3 / 2 →
      chart1_A6 (Ψ₁ (neckFlatUpper ε u v)) = (L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le).extMap (smoothNorthCapDiskL u, v))
    (hL_inj : Function.Injective (L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le).core)
    (hgPos_inj : Function.Injective ((G_of_delta_A6 hδ).shiftFrame v1_A6 (δ * ε) (mul_pos hδ hε) hb₁).core)
    {w₁ w₂ : SphereS2} (hw₁ : |w₁.1 2 - 1 / 2| ≤ 1 / 8)
    (hbox : |(Ψ₁ (neckModelMapZ (1 / 2) ε (w₁.1, 0))) 2| < r_box_A6) :
    let pt := chart1_A6 (Ψ₁ (neckModelMapZ (1 / 2) ε (w₁.1, 0)))
    (∀ hL : |w₂.1 2| < 3 / 8, pt ≠ (L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le).core
      ⟨doubleBeltMid w₂.1, doubleBeltMid_mem_sphere (by linarith [hL])⟩) ∧
    (∀ hN : 5 / 8 < w₂.1 2, pt ≠ ((G_of_delta_A6 hδ).shiftFrame v1_A6 (δ * ε) (mul_pos hδ hε) hb₁).core
      ⟨doubleCapNorth w₂.1, doubleCapNorth_mem_sphere (by linarith [hN])⟩) ∧
    (∀ hS : w₂.1 2 < -5 / 8, pt ≠ (((G_of_delta_A6 hδ).shiftFrame v2_A6 (δ * ε) (mul_pos hδ hε) hb₂).reverseOrientZ4D).core
      ⟨doubleCapSouth w₂.1, doubleCapSouth_mem_sphere (by linarith [hS])⟩) := by
  let L := L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le
  let gPos := (G_of_delta_A6 hδ).shiftFrame v1_A6 (δ * ε) (mul_pos hδ hε) hb₁
  let gNeg := ((G_of_delta_A6 hδ).shiftFrame v2_A6 (δ * ε) (mul_pos hδ hε) hb₂).reverseOrientZ4D
  have hdisj_L_gPos : ∀ u₁ u₂ : SphereS2, L.core u₁ ≠ gPos.core u₂ := fun u₁ u₂ =>
    G_of_delta_A6_disj_L hδ (mul_pos hδ hε) hr₀_le u₁ u₂
      ⟨v1_A6 + (δ * ε) • 0, by simpa [mem_closedBall_zero_iff, norm_v1_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
  have hdisj_L_gNeg : ∀ u₁ u₂ : SphereS2, L.core u₁ ≠ gNeg.core u₂ := fun u₁ u₂ =>
    G_of_delta_A6_disj_L hδ (mul_pos hδ hε) hr₀_le u₁ (reflectZSphereS2 u₂)
      ⟨v2_A6 + (δ * ε) • (reflectV0Euc2CLE 0), by simpa [mem_closedBall_zero_iff, norm_v2_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
  let z := neckModelMapZ (1 / 2) ε (w₁.1, 0)
  have hcyl := neckModelMapZ_blendCylinder (Or.inl rfl) hε hε_le16 w₁ 0 (by linarith) (by simp; norm_num)
  obtain ⟨hu_eq, hz2, hz3_eq⟩ := neckModelMapZ_zero_coords_A6 (1 / 2) ε w₁.1
  have hz2' : z 2 = 0 := hz2
  have hbdH := neckH_bounds_A6 (2 * (w₁.1 2 - 1 / 2))
  by_cases hbot : z 3 = -1
  · have hs_ge : 1 / 8 ≤ 2 * (w₁.1 2 - 1 / 2) := (neckH_eq_neg_one_iff_A6 _).mp (hz3_eq.symm.trans hbot)
    have hlo : 9 / 16 ≤ w₁.1 2 := by linarith
    have hhi : w₁.1 2 ≤ 5 / 8 := by linarith [(abs_le.mp hw₁).2]
    have hu_le : ‖neckSourceHorizontal (1 / 2) w₁.1‖ ≤ 5 / 2 := by rw [← hu_eq]; exact hcyl.2.1.le
    have hcap_eq : smoothSouthCapDisk (neckSourceHorizontal (1 / 2) w₁.1) = doubleCapNorth w₁.1 :=
      smoothSouthCapDisk_eq_doubleCapNorth hlo (by linarith)
    have hmem_s : doubleCapNorth w₁.1 ∈ SphereS2 :=
      hcap_eq ▸ smoothSouthCapDisk_mem_sphere (by linarith)
    have hψ_eq : chart1_A6 (Ψ₁ z) = gPos.core ⟨doubleCapNorth w₁.1, hmem_s⟩ := by
      have hfl : z = neckFlatLower ε (neckSourceHorizontal (1 / 2) w₁.1) 0 := by
        ext i; fin_cases i
        · exact congrArg (fun v : Euc 2 => v 0) hu_eq
        · exact congrArg (fun v : Euc 2 => v 1) hu_eq
        · simpa [neckFlatLower, euc2ProdToEuc4] using hz2'
        · simp [neckFlatLower, euc2ProdToEuc4, hbot]
      rw [hfl, hlo₁ _ _ hu_le (by simp; norm_num), hcap_eq]
      exact gPos.extMap_eq ⟨doubleCapNorth w₁.1, hmem_s⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    dsimp only; rw [hψ_eq]
    refine ⟨fun _ => (hdisj_L_gPos _ _).symm, fun hN hEq => ?_, fun _ => gPos_A6_disj_gNeg_A6 hδ (mul_pos hδ hε) hb₁ hb₂ _ _⟩
    have hlat := congrArg (fun s : SphereS2 => s.1 2) (hgPos_inj hEq)
    change doubleCapLatNorth (w₁.1 2) = doubleCapLatNorth (w₂.1 2) at hlat
    linarith [strictMono_doubleCapLatNorth (lt_of_le_of_lt hhi hN)]
  · by_cases htop : z 3 = 1
    · have hs_le : 2 * (w₁.1 2 - 1 / 2) ≤ -1 / 8 := (neckH_eq_one_iff_A6 _).mp (hz3_eq.symm.trans htop)
      have hlo : 3 / 8 ≤ w₁.1 2 := by linarith [(abs_le.mp hw₁).1]
      have hhi : w₁.1 2 ≤ 7 / 16 := by linarith
      have hu_le : ‖neckSourceHorizontal (1 / 2) w₁.1‖ ≤ 5 / 2 := by rw [← hu_eq]; exact hcyl.2.1.le
      have hcap_eq : smoothNorthCapDiskL (neckSourceHorizontal (1 / 2) w₁.1) = doubleBeltMid w₁.1 :=
        smoothNorthCapDiskL_eq_doubleBeltMid (by linarith) hhi
      have hmem_m : doubleBeltMid w₁.1 ∈ SphereS2 :=
        hcap_eq ▸ smoothNorthCapDiskL_mem_sphere (by linarith)
      have hψ_eq : chart1_A6 (Ψ₁ z) = L.core ⟨doubleBeltMid w₁.1, hmem_m⟩ := by
        have hfl : z = neckFlatUpper ε (neckSourceHorizontal (1 / 2) w₁.1) 0 := by
          ext i; fin_cases i
          · exact congrArg (fun v : Euc 2 => v 0) hu_eq
          · exact congrArg (fun v : Euc 2 => v 1) hu_eq
          · simpa [neckFlatUpper, euc2ProdToEuc4] using hz2'
          · simp [neckFlatUpper, euc2ProdToEuc4, htop]
        rw [hfl, hhi₁ _ _ hu_le (by simp; norm_num), hcap_eq]
        exact L.extMap_eq ⟨doubleBeltMid w₁.1, hmem_m⟩ ⟨0, mem_closedBall_self zero_le_one⟩
      dsimp only; rw [hψ_eq]
      refine ⟨fun hL hEq => ?_, fun _ => hdisj_L_gPos _ _, fun _ => hdisj_L_gNeg _ _⟩
      have hlat := congrArg (fun s : SphereS2 => s.1 2) (hL_inj hEq)
      change 2 * w₁.1 2 = 2 * w₂.1 2 at hlat
      linarith [(abs_lt.mp hL).2]
    · have hmiss : (∀ w, chart1_A6 (Ψ₁ z) ≠ L.core w) ∧ (∀ w, chart1_A6 (Ψ₁ z) ≠ gPos.core w) ∧
          (∀ w, chart1_A6 (Ψ₁ z) ≠ gNeg.core w) := by
        by_cases h1 : z 3 ≤ -1 + 2 * εB₁
        · have hz3_gt : -1 < z 3 := lt_of_le_of_ne (hz3_eq ▸ hbdH.1) (Ne.symm hbot)
          have hPsi := hΨ₁_lo z hcyl.2.1.le (by rw [hz2', abs_zero]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
          let wn : Euc 2 := WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]
          have hwn : ‖wn‖ ≤ 2 * δ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [wn, hz2', mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
              Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
            rw [abs_mul, abs_of_pos hδ, abs_of_pos (by linarith)]; nlinarith
          have hball := hball_in 0 (Or.inl rfl) (euc4ToEuc2Prod z).1 wn hcyl.2.1.le hwn
          have hdisj := HG_off_disj_cores_A6 hδ (mul_pos hδ hε) hr₀_le hb₁ hb₂ (Or.inl rfl) hball
            (by change δ * z 2 = 0; rw [hz2', mul_zero])
            (by simp only [↓reduceIte]; change 0 < δ * (z 3 + 1); exact mul_pos hδ (by linarith))
          simpa only [hPsi, ↓reduceIte] using hdisj
        · by_cases h2 : 1 - 2 * εB₁ ≤ z 3
          · have hz3_lt : z 3 < 1 := lt_of_le_of_ne (hz3_eq ▸ hbdH.2) htop
            have hPsi := hΨ₁_hi z hcyl.2.1.le (by rw [hz2', abs_zero]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
            let wn : Euc 2 := WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]
            have hwn : ‖wn‖ ≤ 2 * δ := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
              simp only [wn, hz2', mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
                Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
              rw [abs_mul, abs_of_pos hδ, abs_of_neg (by linarith)]; nlinarith
            have hball := hball_in 1 (Or.inr rfl) (euc4ToEuc2Prod z).1 wn hcyl.2.1.le hwn
            have hdisj := HL_off_disj_cores_A6 hδ (mul_pos hδ hε) hr₀_le hb₁ hb₂ (Or.inl rfl) hball
              (by change δ * (z 3 - 1) ≠ 0; exact (mul_neg_of_pos_of_neg hδ (by linarith)).ne)
            simpa only [hPsi, ↓reduceIte] using hdisj
          · push Not at h1 h2
            exact chart1_A6_interior_disj_cores hδ (mul_pos hδ hε) hb₁ hb₂ (mul_pos hδ hε) hr₀_le
              hbox (hΨ₁_int z hcyl.2.1.le hz2' (abs_le.mpr ⟨by linarith, by linarith⟩))
      exact ⟨fun _ => hmiss.1 _, fun _ => hmiss.2.1 _, fun _ => hmiss.2.2 _⟩

private lemma neck2_avoid_rest_A6 {δ ε εB₂ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hεB₂ : 0 < εB₂)
    (hεB₂_le : εB₂ ≤ 1 / 16) (hε_le16 : ε ≤ 1 / 16)
    (hr₀_le : δ * ε ≤ 1) (hb₁ : ‖v1_A6‖ + δ * ε ≤ 1) (hb₂ : ‖v2_A6‖ + δ * ε ≤ 1)
    (hball_in : ∀ (lam : ℝ), lam = 0 ∨ lam = 1 → ∀ (u w_n : Euc 2), ‖u‖ ≤ 5 / 2 → ‖w_n‖ ≤ 2 * δ →
      euc2ProdToEuc4 (δ • blendCapMap lam u, w_n) ∈ Metric.ball (0 : Euc4) r_H_A6)
    {Ψ₂ : Euc4 → Euc4}
    (hΨ₂_lo : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₂ → |z 3 + 1| ≤ 2 * εB₂ →
      Ψ₂ z = HL_A6 (-1) (euc2ProdToEuc4 (δ • blendCapMap 1 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])))
    (hΨ₂_hi : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₂ → |z 3 - 1| ≤ 2 * εB₂ →
      Ψ₂ z = HG_A6 1 (euc2ProdToEuc4 (δ • blendCapMap 0 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])))
    (hΨ₂_int : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → z 2 = 0 → |z 3| ≤ 1 - 2 * εB₂ → |(Ψ₂ z) 3| < 1)
    (hlo₂ : ∀ (u v : Euc 2), ‖u‖ ≤ 5 / 2 → ‖v‖ ≤ 3 / 2 →
      chart2_A6 (Ψ₂ (neckFlatLower ε u v)) = (L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le).extMap (smoothSouthCapDiskL u, v))
    (hhi₂ : ∀ (u v : Euc 2), ‖u‖ ≤ 5 / 2 → ‖v‖ ≤ 3 / 2 →
      chart2_A6 (Ψ₂ (neckFlatUpper ε u v)) =
        (((G_of_delta_A6 hδ).shiftFrame v2_A6 (δ * ε) (mul_pos hδ hε) hb₂).reverseOrientZ4D).extMap
          (reflectZEuc3CLE (smoothSouthCapDisk u), v))
    (hL_inj : Function.Injective (L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le).core)
    (hgNeg_inj : Function.Injective (((G_of_delta_A6 hδ).shiftFrame v2_A6 (δ * ε) (mul_pos hδ hε) hb₂).reverseOrientZ4D).core)
    {w₁ w₂ : SphereS2} (hw₁ : |w₁.1 2 + 1 / 2| ≤ 1 / 8)
    (hbox : |(Ψ₂ (neckModelMapZ (-1 / 2) ε (w₁.1, 0))) 2| < r_box_A6) :
    let pt := chart2_A6 (Ψ₂ (neckModelMapZ (-1 / 2) ε (w₁.1, 0)))
    (∀ hL : |w₂.1 2| < 3 / 8, pt ≠ (L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le).core
      ⟨doubleBeltMid w₂.1, doubleBeltMid_mem_sphere (by linarith [hL])⟩) ∧
    (∀ hN : 5 / 8 < w₂.1 2, pt ≠ ((G_of_delta_A6 hδ).shiftFrame v1_A6 (δ * ε) (mul_pos hδ hε) hb₁).core
      ⟨doubleCapNorth w₂.1, doubleCapNorth_mem_sphere (by linarith [hN])⟩) ∧
    (∀ hS : w₂.1 2 < -5 / 8, pt ≠ (((G_of_delta_A6 hδ).shiftFrame v2_A6 (δ * ε) (mul_pos hδ hε) hb₂).reverseOrientZ4D).core
      ⟨doubleCapSouth w₂.1, doubleCapSouth_mem_sphere (by linarith [hS])⟩) := by
  let L := L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le
  let gPos := (G_of_delta_A6 hδ).shiftFrame v1_A6 (δ * ε) (mul_pos hδ hε) hb₁
  let gNeg := ((G_of_delta_A6 hδ).shiftFrame v2_A6 (δ * ε) (mul_pos hδ hε) hb₂).reverseOrientZ4D
  have hdisj_L_gPos : ∀ u₁ u₂ : SphereS2, L.core u₁ ≠ gPos.core u₂ := fun u₁ u₂ =>
    G_of_delta_A6_disj_L hδ (mul_pos hδ hε) hr₀_le u₁ u₂
      ⟨v1_A6 + (δ * ε) • 0, by simpa [mem_closedBall_zero_iff, norm_v1_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
  have hdisj_L_gNeg : ∀ u₁ u₂ : SphereS2, L.core u₁ ≠ gNeg.core u₂ := fun u₁ u₂ =>
    G_of_delta_A6_disj_L hδ (mul_pos hδ hε) hr₀_le u₁ (reflectZSphereS2 u₂)
      ⟨v2_A6 + (δ * ε) • (reflectV0Euc2CLE 0), by simpa [mem_closedBall_zero_iff, norm_v2_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
  let z := neckModelMapZ (-1 / 2) ε (w₁.1, 0)
  have hw1' : |w₁.1 2 - (-1 / 2)| ≤ 1 / 8 := by rwa [show w₁.1 2 - (-1 / 2) = w₁.1 2 + 1 / 2 by ring]
  have hcyl := neckModelMapZ_blendCylinder (Or.inr rfl) hε hε_le16 w₁ 0 (by linarith) (by simp; norm_num)
  obtain ⟨hu_eq, hz2, hz3_eq⟩ := neckModelMapZ_zero_coords_A6 (-1 / 2) ε w₁.1
  have hz2' : z 2 = 0 := hz2
  have hbdH := neckH_bounds_A6 (2 * (w₁.1 2 - (-1 / 2)))
  have hsh : neckSourceHorizontal (-1 / 2) w₁.1 =
      WithLp.toLp 2 ![neckR (2 * (w₁.1 2 + 1 / 2)) * (w₁.1 0 / Real.sqrt (w₁.1 0 ^ 2 + w₁.1 1 ^ 2)),
        neckR (2 * (w₁.1 2 + 1 / 2)) * (w₁.1 1 / Real.sqrt (w₁.1 0 ^ 2 + w₁.1 1 ^ 2))] := by
    have ha : w₁.1 2 - (-1 / 2) = w₁.1 2 + 1 / 2 := by ring
    unfold neckSourceHorizontal; rw [ha]
  by_cases hbot : z 3 = -1
  · have hs_ge : 1 / 8 ≤ 2 * (w₁.1 2 - (-1 / 2)) := (neckH_eq_neg_one_iff_A6 _).mp (hz3_eq.symm.trans hbot)
    have hlo : -7 / 16 ≤ w₁.1 2 := by linarith
    have hhi : w₁.1 2 ≤ -3 / 8 := by linarith [(abs_le.mp hw₁).2]
    have hu_le : ‖neckSourceHorizontal (-1 / 2) w₁.1‖ ≤ 5 / 2 := by rw [← hu_eq]; exact hcyl.2.1.le
    have hcap_eq : smoothSouthCapDiskL (neckSourceHorizontal (-1 / 2) w₁.1) = doubleBeltMid w₁.1 := by
      rw [hsh]; exact smoothSouthCapDiskL_eq_doubleBeltMid hlo (by linarith)
    have hmem_m : doubleBeltMid w₁.1 ∈ SphereS2 :=
      hcap_eq ▸ smoothSouthCapDiskL_mem_sphere (by linarith)
    have hψ_eq : chart2_A6 (Ψ₂ z) = L.core ⟨doubleBeltMid w₁.1, hmem_m⟩ := by
      have hfl : z = neckFlatLower ε (neckSourceHorizontal (-1 / 2) w₁.1) 0 := by
        ext i; fin_cases i
        · exact congrArg (fun v : Euc 2 => v 0) hu_eq
        · exact congrArg (fun v : Euc 2 => v 1) hu_eq
        · simpa [neckFlatLower, euc2ProdToEuc4] using hz2'
        · simp [neckFlatLower, euc2ProdToEuc4, hbot]
      rw [hfl, hlo₂ _ _ hu_le (by simp; norm_num), hcap_eq]
      exact L.extMap_eq ⟨doubleBeltMid w₁.1, hmem_m⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    dsimp only; rw [hψ_eq]
    refine ⟨fun hL hEq => ?_, fun _ => hdisj_L_gPos _ _, fun _ => hdisj_L_gNeg _ _⟩
    have hlat := congrArg (fun s : SphereS2 => s.1 2) (hL_inj hEq)
    change 2 * w₁.1 2 = 2 * w₂.1 2 at hlat
    linarith [(abs_lt.mp hL).1]
  · by_cases htop : z 3 = 1
    · have hs_le : 2 * (w₁.1 2 - (-1 / 2)) ≤ -1 / 8 := (neckH_eq_one_iff_A6 _).mp (hz3_eq.symm.trans htop)
      have hlo : -5 / 8 ≤ w₁.1 2 := by linarith [(abs_le.mp hw₁).1]
      have hhi : w₁.1 2 ≤ -9 / 16 := by linarith
      have hu_le : ‖neckSourceHorizontal (-1 / 2) w₁.1‖ ≤ 5 / 2 := by rw [← hu_eq]; exact hcyl.2.1.le
      have hcap_eq : reflectZEuc3CLE (smoothSouthCapDisk (neckSourceHorizontal (-1 / 2) w₁.1)) = doubleCapSouth w₁.1 := by
        rw [hsh]; exact reflectZ_smoothSouthCapDisk_eq_doubleCapSouth (by linarith) hhi
      have hmem_s : doubleCapSouth w₁.1 ∈ SphereS2 :=
        hcap_eq ▸ (reflectZSphereS2 ⟨smoothSouthCapDisk (neckSourceHorizontal (-1 / 2) w₁.1),
          smoothSouthCapDisk_mem_sphere (by linarith)⟩).2
      have hψ_eq : chart2_A6 (Ψ₂ z) = gNeg.core ⟨doubleCapSouth w₁.1, hmem_s⟩ := by
        have hfl : z = neckFlatUpper ε (neckSourceHorizontal (-1 / 2) w₁.1) 0 := by
          ext i; fin_cases i
          · exact congrArg (fun v : Euc 2 => v 0) hu_eq
          · exact congrArg (fun v : Euc 2 => v 1) hu_eq
          · simpa [neckFlatUpper, euc2ProdToEuc4] using hz2'
          · simp [neckFlatUpper, euc2ProdToEuc4, htop]
        rw [hfl, hhi₂ _ _ hu_le (by simp; norm_num), hcap_eq]
        exact gNeg.extMap_eq ⟨doubleCapSouth w₁.1, hmem_s⟩ ⟨0, mem_closedBall_self zero_le_one⟩
      dsimp only; rw [hψ_eq]
      refine ⟨fun _ => (hdisj_L_gNeg _ _).symm,
        fun _ => (gPos_A6_disj_gNeg_A6 hδ (mul_pos hδ hε) hb₁ hb₂ _ _).symm, fun hS hEq => ?_⟩
      have hlat := congrArg (fun s : SphereS2 => s.1 2) (hgNeg_inj hEq)
      change -doubleCapLatNorth (-w₁.1 2) = -doubleCapLatNorth (-w₂.1 2) at hlat
      linarith [strictMono_doubleCapLatNorth (show -w₁.1 2 < -w₂.1 2 by linarith)]
    · have hmiss : (∀ w, chart2_A6 (Ψ₂ z) ≠ L.core w) ∧ (∀ w, chart2_A6 (Ψ₂ z) ≠ gPos.core w) ∧
          (∀ w, chart2_A6 (Ψ₂ z) ≠ gNeg.core w) := by
        by_cases h1 : z 3 ≤ -1 + 2 * εB₂
        · have hz3_gt : -1 < z 3 := lt_of_le_of_ne (hz3_eq ▸ hbdH.1) (Ne.symm hbot)
          have hPsi := hΨ₂_lo z hcyl.2.1.le (by rw [hz2', abs_zero]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
          let wn : Euc 2 := WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]
          have hwn : ‖wn‖ ≤ 2 * δ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [wn, hz2', mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
              Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
            rw [abs_mul, abs_of_pos hδ, abs_of_pos (by linarith)]; nlinarith
          have hball := hball_in 1 (Or.inr rfl) (euc4ToEuc2Prod z).1 wn hcyl.2.1.le hwn
          have hdisj := HL_off_disj_cores_A6 hδ (mul_pos hδ hε) hr₀_le hb₁ hb₂ (Or.inr rfl) hball
            (by change δ * (z 3 + 1) ≠ 0; exact (mul_pos hδ (by linarith)).ne')
          simpa only [hPsi, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] using hdisj
        · by_cases h2 : 1 - 2 * εB₂ ≤ z 3
          · have hz3_lt : z 3 < 1 := lt_of_le_of_ne (hz3_eq ▸ hbdH.2) htop
            have hPsi := hΨ₂_hi z hcyl.2.1.le (by rw [hz2', abs_zero]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
            let wn : Euc 2 := WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]
            have hwn : ‖wn‖ ≤ 2 * δ := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
              simp only [wn, hz2', mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
                Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
              rw [abs_mul, abs_of_pos hδ, abs_of_neg (by linarith)]; nlinarith
            have hball := hball_in 0 (Or.inl rfl) (euc4ToEuc2Prod z).1 wn hcyl.2.1.le hwn
            have hdisj := HG_off_disj_cores_A6 hδ (mul_pos hδ hε) hr₀_le hb₁ hb₂ (Or.inr rfl) hball
              (by change δ * z 2 = 0; rw [hz2', mul_zero])
              (by simp only [show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte]; change δ * (z 3 - 1) < 0
                  exact mul_neg_of_pos_of_neg hδ (by linarith))
            simpa only [hPsi, show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte] using hdisj
          · push Not at h1 h2
            exact chart2_A6_interior_disj_cores hδ (mul_pos hδ hε) hb₁ hb₂ (mul_pos hδ hε) hr₀_le
              hbox (hΨ₂_int z hcyl.2.1.le hz2' (abs_le.mpr ⟨by linarith, by linarith⟩))
      exact ⟨fun _ => hmiss.1 _, fun _ => hmiss.2.1 _, fun _ => hmiss.2.2 _⟩

private lemma neck_bij_A6 {ε : ℝ} {Ψ₁ Ψ₂ : Euc4 → Euc4}
    (hΨ₁_cd : ContDiff ℝ ∞ Ψ₁) (hΨ₂_cd : ContDiff ℝ ∞ Ψ₂)
    (hΨ₁_reg : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 → ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - c| ≤ 1 / 8 →
      Function.Bijective (fderiv ℝ Ψ₁ (neckModelMapZ c ε (p.1.1, p.2.1))) ∧
      Function.Bijective (fderiv ℝ (fun z : Euc4 => neckModelMapZ c ε
        (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D p.1, p.2.1))))
    (hΨ₂_reg : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 → ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - c| ≤ 1 / 8 →
      Function.Bijective (fderiv ℝ Ψ₂ (neckModelMapZ c ε (p.1.1, p.2.1))) ∧
      Function.Bijective (fderiv ℝ (fun z : Euc4 => neckModelMapZ c ε
        (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D p.1, p.2.1))))
    (hΨ₁_box : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 → ∀ (w : SphereS2) (v : Euc 2),
      |w.1 2 - c| ≤ 9 / 64 → ‖v‖ ≤ 3 / 2 →
      let z := Ψ₁ (neckModelMapZ c ε (w.1, v))
      ‖(euc4ToEuc2Prod z).1‖ < r_box_A6 ∧ |z 2| < r_box_A6 ∧ |z 3| < 1 + r_box_A6 ∧ (euc4ToEuc2Prod z).1 ≠ 0)
    (hΨ₂_box : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 → ∀ (w : SphereS2) (v : Euc 2),
      |w.1 2 - c| ≤ 9 / 64 → ‖v‖ ≤ 3 / 2 →
      let z := Ψ₂ (neckModelMapZ c ε (w.1, v))
      ‖(euc4ToEuc2Prod z).1‖ < r_box_A6 ∧ |z 2| < r_box_A6 ∧ |z 3| < 1 + r_box_A6 ∧ (euc4ToEuc2Prod z).1 ≠ 0) :
    (∀ p : SphereS2 × ClosedD2, |p.1.1 2 - 1 / 2| ≤ 1 / 8 →
      let x := neckModelMapZ (1 / 2) ε (p.1.1, p.2.1)
      Function.Bijective (fderiv ℝ (chartAt Euc4 (chart1_A6 (Ψ₁ x)) ∘ (fun z => chart1_A6 (Ψ₁ z))) x)) ∧
    (∀ p : SphereS2 × ClosedD2, |p.1.1 2 + 1 / 2| ≤ 1 / 8 →
      let x := neckModelMapZ (-1 / 2) ε (p.1.1, p.2.1)
      Function.Bijective (fderiv ℝ (chartAt Euc4 (chart2_A6 (Ψ₂ x)) ∘ (fun z => chart2_A6 (Ψ₂ z))) x)) := by
  constructor
  · intro p hp; dsimp only; let x := neckModelMapZ (1 / 2) ε (p.1.1, p.2.1)
    have hbox := hΨ₁_box (1 / 2) (Or.inl rfl) p.1 p.2.1 (by linarith only [hp])
      ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
    have hch_diff : DifferentiableAt ℝ (chartAt Euc4 (chart1_A6 (Ψ₁ x)) ∘ chart1_A6) (Ψ₁ x) := by
      have hec := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (chart1_A6 (Ψ₁ x))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas hec).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Ψ₁ x)
          chart1_A6_contMDiff.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (chart1_A6 (Ψ₁ x)) ∘ chart1_A6) ∘ Ψ₁) x)
    rw [fderiv_comp x hch_diff (hΨ₁_cd.differentiable (by simp) x)]
    exact (chart1_A6_bijective_fderiv hbox.2.1).comp (hΨ₁_reg (1 / 2) (Or.inl rfl) p hp).1
  · intro p hp; dsimp only; let x := neckModelMapZ (-1 / 2) ε (p.1.1, p.2.1)
    have hp' : |p.1.1 2 - (-1 / 2)| ≤ 1 / 8 := by rwa [show p.1.1 2 - (-1 / 2) = p.1.1 2 + 1 / 2 by ring]
    have hbox := hΨ₂_box (-1 / 2) (Or.inr rfl) p.1 p.2.1 (by linarith only [hp'])
      ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
    have hch_diff : DifferentiableAt ℝ (chartAt Euc4 (chart2_A6 (Ψ₂ x)) ∘ chart2_A6) (Ψ₂ x) := by
      have hec := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (chart2_A6 (Ψ₂ x))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas hec).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Ψ₂ x)
          chart2_A6_contMDiff.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (chart2_A6 (Ψ₂ x)) ∘ chart2_A6) ∘ Ψ₂) x)
    rw [fderiv_comp x hch_diff (hΨ₂_cd.differentiable (by simp) x)]
    exact (chart2_A6_bijective_fderiv hbox.2.1).comp (hΨ₂_reg (-1 / 2) (Or.inr rfl) p hp').1

private lemma neck_flat_strips_A6 {δ ε εB₁ εB₂ : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε_le_B1 : ε ≤ εB₁) (hε_le_B2 : ε ≤ εB₂) (hε_le16 : ε ≤ 1 / 16)
    (hr₀_le : δ * ε ≤ 1) (hb₁ : ‖v1_A6‖ + δ * ε ≤ 1) (hb₂ : ‖v2_A6‖ + δ * ε ≤ 1)
    (hball_in : ∀ (lam : ℝ), lam = 0 ∨ lam = 1 → ∀ (u w_n : Euc 2), ‖u‖ ≤ 5 / 2 → ‖w_n‖ ≤ 2 * δ →
      euc2ProdToEuc4 (δ • blendCapMap lam u, w_n) ∈ Metric.ball (0 : Euc4) r_H_A6)
    {Ψ₁ Ψ₂ : Euc4 → Euc4}
    (hΨ₁_lo : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₁ → |z 3 + 1| ≤ 2 * εB₁ →
      Ψ₁ z = HG_A6 (-1) (euc2ProdToEuc4 (δ • blendCapMap 0 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])))
    (hΨ₁_hi : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₁ → |z 3 - 1| ≤ 2 * εB₁ →
      Ψ₁ z = HL_A6 1 (euc2ProdToEuc4 (δ • blendCapMap 1 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])))
    (hΨ₂_lo : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₂ → |z 3 + 1| ≤ 2 * εB₂ →
      Ψ₂ z = HL_A6 (-1) (euc2ProdToEuc4 (δ • blendCapMap 1 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])))
    (hΨ₂_hi : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₂ → |z 3 - 1| ≤ 2 * εB₂ →
      Ψ₂ z = HG_A6 1 (euc2ProdToEuc4 (δ • blendCapMap 0 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]))) :
    (∀ (u v : Euc 2), ‖u‖ ≤ 5 / 2 → ‖v‖ ≤ 3 / 2 →
      chart1_A6 (Ψ₁ (neckFlatLower ε u v)) =
        ((G_of_delta_A6 hδ).shiftFrame v1_A6 (δ * ε) (mul_pos hδ hε) hb₁).extMap (smoothSouthCapDisk u, v)) ∧
    (∀ (u v : Euc 2), ‖u‖ ≤ 5 / 2 → ‖v‖ ≤ 3 / 2 →
      chart1_A6 (Ψ₁ (neckFlatUpper ε u v)) =
        (L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le).extMap (smoothNorthCapDiskL u, v)) ∧
    (∀ (u v : Euc 2), ‖u‖ ≤ 5 / 2 → ‖v‖ ≤ 3 / 2 →
      chart2_A6 (Ψ₂ (neckFlatLower ε u v)) =
        (L_of_params_A6 hδ (mul_pos hδ hε) hr₀_le).extMap (smoothSouthCapDiskL u, v)) ∧
    (∀ (u v : Euc 2), ‖u‖ ≤ 5 / 2 → ‖v‖ ≤ 3 / 2 →
      chart2_A6 (Ψ₂ (neckFlatUpper ε u v)) =
        (((G_of_delta_A6 hδ).shiftFrame v2_A6 (δ * ε) (mul_pos hδ hε) hb₂).reverseOrientZ4D).extMap
          (reflectZEuc3CLE (smoothSouthCapDisk u), v)) := by
  have hr₀_pos : 0 < δ * ε := mul_pos hδ hε
  have hnorm_ref : ∀ v : Euc 2, ‖reflectV1Euc2CLE v‖ = ‖v‖ := fun v => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [reflectV1Euc2CLE]
  refine ⟨fun u v hu hv => ?_, fun u v hu hv => ?_, fun u v hu hv => ?_, fun u v hu hv => ?_⟩
  · have hv0 : |v 0| ≤ 3 / 2 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)) hv
    have hv1 : |v 1| ≤ 3 / 2 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)) hv
    have h1 : ‖(euc4ToEuc2Prod (neckFlatLower ε u v)).1‖ ≤ 5 / 2 := by
      rw [neckFlatLower, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu
    have h2 : |neckFlatLower ε u v 2| ≤ 2 * εB₁ := by
      change |ε * v 0| ≤ 2 * εB₁; rw [abs_mul, abs_of_pos hε]; nlinarith only [hε, hε_le_B1, hv0]
    have h3 : |neckFlatLower ε u v 3 + 1| ≤ 2 * εB₁ := by
      change |(-1 + ε * v 1) + 1| ≤ 2 * εB₁
      rw [show (-1 + ε * v 1) + 1 = ε * v 1 by ring, abs_mul, abs_of_pos hε]
      nlinarith only [hε, hε_le_B1, hv1]
    have hEq_z : euc2ProdToEuc4 (δ • blendCapMap 0 (euc4ToEuc2Prod (neckFlatLower ε u v)).1,
        WithLp.toLp 2 ![δ * neckFlatLower ε u v 2, δ * (neckFlatLower ε u v 3 + 1)]) =
        euc2ProdToEuc4 (δ • blendCapMap 0 u, (δ * ε) • v) := by
      rw [neckFlatLower, euc4ToEuc2Prod_euc2ProdToEuc4]
      congr 1; refine Prod.ext rfl ?_; ext i; fin_cases i
      · change δ * (ε * v 0) = (δ * ε) * v 0; ring
      · change δ * ((-1 + ε * v 1) + 1) = (δ * ε) * v 1; ring
    have hwn : ‖(δ * ε) • v‖ ≤ 2 * δ := by
      have hεv : ε * ‖v‖ ≤ 2 := by nlinarith only [hε, hε_le16, hv, norm_nonneg v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, mul_assoc]; nlinarith only [hδ, hεv]
    rw [hΨ₁_lo _ h1 h2 h3, hEq_z]
    exact chart1_A6_HG_eq_gPos hδ hε hb₁ (by linarith only [hu]) (hball_in 0 (Or.inl rfl) u _ hu hwn)
  · have hv0 : |v 0| ≤ 3 / 2 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)) hv
    have hv1 : |v 1| ≤ 3 / 2 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)) hv
    have h1 : ‖(euc4ToEuc2Prod (neckFlatUpper ε u v)).1‖ ≤ 5 / 2 := by
      rw [neckFlatUpper, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu
    have h2 : |neckFlatUpper ε u v 2| ≤ 2 * εB₁ := by
      change |ε * v 0| ≤ 2 * εB₁; rw [abs_mul, abs_of_pos hε]; nlinarith only [hε, hε_le_B1, hv0]
    have h3 : |neckFlatUpper ε u v 3 - 1| ≤ 2 * εB₁ := by
      change |(1 - ε * v 1) - 1| ≤ 2 * εB₁
      rw [show (1 - ε * v 1) - 1 = -(ε * v 1) by ring, abs_neg, abs_mul, abs_of_pos hε]
      nlinarith only [hε, hε_le_B1, hv1]
    have hEq_z : euc2ProdToEuc4 (δ • blendCapMap 1 (euc4ToEuc2Prod (neckFlatUpper ε u v)).1,
        WithLp.toLp 2 ![δ * neckFlatUpper ε u v 2, δ * (neckFlatUpper ε u v 3 - 1)]) =
        euc2ProdToEuc4 (δ • blendCapMap 1 u, (δ * ε) • reflectV1Euc2CLE v) := by
      rw [neckFlatUpper, euc4ToEuc2Prod_euc2ProdToEuc4]
      congr 1; refine Prod.ext rfl ?_; ext i; fin_cases i
      · change δ * (ε * v 0) = (δ * ε) * v 0; ring
      · change δ * ((1 - ε * v 1) - 1) = (δ * ε) * (-v 1); ring
    have hwn : ‖(δ * ε) • reflectV1Euc2CLE v‖ ≤ 2 * δ := by
      have hεv : ε * ‖v‖ ≤ 2 := by nlinarith only [hε, hε_le16, hv, norm_nonneg v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, hnorm_ref, mul_assoc]; nlinarith only [hδ, hεv]
    rw [hΨ₁_hi _ h1 h2 h3, hEq_z]
    exact chart1_A6_HL_eq_L hδ hε hr₀_le (by linarith only [hu]) (hball_in 1 (Or.inr rfl) u _ hu hwn)
  · have hv0 : |v 0| ≤ 3 / 2 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)) hv
    have hv1 : |v 1| ≤ 3 / 2 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)) hv
    have h1 : ‖(euc4ToEuc2Prod (neckFlatLower ε u v)).1‖ ≤ 5 / 2 := by
      rw [neckFlatLower, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu
    have h2 : |neckFlatLower ε u v 2| ≤ 2 * εB₂ := by
      change |ε * v 0| ≤ 2 * εB₂; rw [abs_mul, abs_of_pos hε]; nlinarith only [hε, hε_le_B2, hv0]
    have h3 : |neckFlatLower ε u v 3 + 1| ≤ 2 * εB₂ := by
      change |(-1 + ε * v 1) + 1| ≤ 2 * εB₂
      rw [show (-1 + ε * v 1) + 1 = ε * v 1 by ring, abs_mul, abs_of_pos hε]
      nlinarith only [hε, hε_le_B2, hv1]
    have hEq_z : euc2ProdToEuc4 (δ • blendCapMap 1 (euc4ToEuc2Prod (neckFlatLower ε u v)).1,
        WithLp.toLp 2 ![δ * neckFlatLower ε u v 2, δ * (neckFlatLower ε u v 3 + 1)]) =
        euc2ProdToEuc4 (δ • blendCapMap 1 u, (δ * ε) • v) := by
      rw [neckFlatLower, euc4ToEuc2Prod_euc2ProdToEuc4]
      congr 1; refine Prod.ext rfl ?_; ext i; fin_cases i
      · change δ * (ε * v 0) = (δ * ε) * v 0; ring
      · change δ * ((-1 + ε * v 1) + 1) = (δ * ε) * v 1; ring
    have hwn : ‖(δ * ε) • v‖ ≤ 2 * δ := by
      have hεv : ε * ‖v‖ ≤ 2 := by nlinarith only [hε, hε_le16, hv, norm_nonneg v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, mul_assoc]; nlinarith only [hδ, hεv]
    rw [hΨ₂_lo _ h1 h2 h3, hEq_z]
    exact chart2_A6_HL_eq_L hδ hε hr₀_le (by linarith only [hu]) (hball_in 1 (Or.inr rfl) u _ hu hwn)
  · have hv0 : |v 0| ≤ 3 / 2 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)) hv
    have hv1 : |v 1| ≤ 3 / 2 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)) hv
    have h1 : ‖(euc4ToEuc2Prod (neckFlatUpper ε u v)).1‖ ≤ 5 / 2 := by
      rw [neckFlatUpper, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu
    have h2 : |neckFlatUpper ε u v 2| ≤ 2 * εB₂ := by
      change |ε * v 0| ≤ 2 * εB₂; rw [abs_mul, abs_of_pos hε]; nlinarith only [hε, hε_le_B2, hv0]
    have h3 : |neckFlatUpper ε u v 3 - 1| ≤ 2 * εB₂ := by
      change |(1 - ε * v 1) - 1| ≤ 2 * εB₂
      rw [show (1 - ε * v 1) - 1 = -(ε * v 1) by ring, abs_neg, abs_mul, abs_of_pos hε]
      nlinarith only [hε, hε_le_B2, hv1]
    have hEq_z : euc2ProdToEuc4 (δ • blendCapMap 0 (euc4ToEuc2Prod (neckFlatUpper ε u v)).1,
        WithLp.toLp 2 ![δ * neckFlatUpper ε u v 2, δ * (neckFlatUpper ε u v 3 - 1)]) =
        euc2ProdToEuc4 (δ • blendCapMap 0 u, (δ * ε) • reflectV1Euc2CLE v) := by
      rw [neckFlatUpper, euc4ToEuc2Prod_euc2ProdToEuc4]
      congr 1; refine Prod.ext rfl ?_; ext i; fin_cases i
      · change δ * (ε * v 0) = (δ * ε) * v 0; ring
      · change δ * ((1 - ε * v 1) - 1) = (δ * ε) * (-v 1); ring
    have hwn : ‖(δ * ε) • reflectV1Euc2CLE v‖ ≤ 2 * δ := by
      have hεv : ε * ‖v‖ ≤ 2 := by nlinarith only [hε, hε_le16, hv, norm_nonneg v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, hnorm_ref, mul_assoc]; nlinarith only [hδ, hεv]
    rw [hΨ₂_hi _ h1 h2 h3, hEq_z]
    exact chart2_A6_HG_eq_gNeg hδ hε hb₂ (by linarith only [hu]) (hball_in 0 (Or.inl rfl) u _ hu hwn)

private lemma mk_neck_family_A6 {δ ε εB₁ εB₂ : ℝ}
    (hδ_pos : 0 < δ) (hε_pos : 0 < ε) (hεB₁_pos : 0 < εB₁) (hεB₂_pos : 0 < εB₂)
    (hεB₁_le : εB₁ ≤ 1 / 16) (hεB₂_le : εB₂ ≤ 1 / 16) (hε_le_B1 : ε ≤ εB₁) (hε_le_B2 : ε ≤ εB₂)
    (hε_le16 : ε ≤ 1 / 16)
    (hr₀_le1 : δ * ε ≤ 1) (hb₁ : ‖v1_A6‖ + δ * ε ≤ 1) (hb₂ : ‖v2_A6‖ + δ * ε ≤ 1)
    (hball_in : ∀ (lam : ℝ), lam = 0 ∨ lam = 1 → ∀ (u w_n : Euc 2), ‖u‖ ≤ 5 / 2 → ‖w_n‖ ≤ 2 * δ →
      euc2ProdToEuc4 (δ • blendCapMap lam u, w_n) ∈ Metric.ball (0 : Euc4) r_H_A6)
    {Ψ₁ Ψ₂ : Euc4 → Euc4}
    (hΨ₁_cd : ContDiff ℝ ∞ Ψ₁) (hΨ₂_cd : ContDiff ℝ ∞ Ψ₂)
    (hΨ₁_lo : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₁ → |z 3 + 1| ≤ 2 * εB₁ →
      Ψ₁ z = HG_A6 (-1) (euc2ProdToEuc4 (δ • blendCapMap 0 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])))
    (hΨ₁_hi : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₁ → |z 3 - 1| ≤ 2 * εB₁ →
      Ψ₁ z = HL_A6 1 (euc2ProdToEuc4 (δ • blendCapMap 1 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])))
    (hΨ₂_lo : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₂ → |z 3 + 1| ≤ 2 * εB₂ →
      Ψ₂ z = HL_A6 (-1) (euc2ProdToEuc4 (δ • blendCapMap 1 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])))
    (hΨ₂_hi : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB₂ → |z 3 - 1| ≤ 2 * εB₂ →
      Ψ₂ z = HG_A6 1 (euc2ProdToEuc4 (δ • blendCapMap 0 (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])))
    (hΨ₁_inj : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 →
      Set.InjOn (fun w : SphereS2 => Ψ₁ (neckModelMapZ c ε (w.1, 0))) {w : SphereS2 | |w.1 2 - c| ≤ 1 / 8})
    (hΨ₂_inj : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 →
      Set.InjOn (fun w : SphereS2 => Ψ₂ (neckModelMapZ c ε (w.1, 0))) {w : SphereS2 | |w.1 2 - c| ≤ 1 / 8})
    (hΨ₁_reg : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 → ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - c| ≤ 1 / 8 →
      Function.Bijective (fderiv ℝ Ψ₁ (neckModelMapZ c ε (p.1.1, p.2.1))) ∧
      Function.Bijective (fderiv ℝ (fun z : Euc4 => neckModelMapZ c ε
        (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D p.1, p.2.1))))
    (hΨ₂_reg : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 → ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - c| ≤ 1 / 8 →
      Function.Bijective (fderiv ℝ Ψ₂ (neckModelMapZ c ε (p.1.1, p.2.1))) ∧
      Function.Bijective (fderiv ℝ (fun z : Euc4 => neckModelMapZ c ε
        (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D p.1, p.2.1))))
    (hΨ₁_box : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 → ∀ (w : SphereS2) (v : Euc 2),
      |w.1 2 - c| ≤ 9 / 64 → ‖v‖ ≤ 3 / 2 →
      let z := Ψ₁ (neckModelMapZ c ε (w.1, v))
      ‖(euc4ToEuc2Prod z).1‖ < r_box_A6 ∧ |z 2| < r_box_A6 ∧ |z 3| < 1 + r_box_A6 ∧ (euc4ToEuc2Prod z).1 ≠ 0)
    (hΨ₂_box : ∀ c : ℝ, c = 1 / 2 ∨ c = -1 / 2 → ∀ (w : SphereS2) (v : Euc 2),
      |w.1 2 - c| ≤ 9 / 64 → ‖v‖ ≤ 3 / 2 →
      let z := Ψ₂ (neckModelMapZ c ε (w.1, v))
      ‖(euc4ToEuc2Prod z).1‖ < r_box_A6 ∧ |z 2| < r_box_A6 ∧ |z 3| < 1 + r_box_A6 ∧ (euc4ToEuc2Prod z).1 ≠ 0)
    (hΨ₁_int : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → z 2 = 0 → |z 3| ≤ 1 - 2 * εB₁ → |(Ψ₁ z) 3| < 1)
    (hΨ₂_int : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → z 2 = 0 → |z 3| ≤ 1 - 2 * εB₂ → |(Ψ₂ z) 3| < 1) :
    Nonempty (Step3PreparedSmoothNeckWitness5D orientS2xS2_A6 collar_A6 S_big_A6) := by
  let r₀ : ℝ := δ * ε
  have hr₀_pos : 0 < r₀ := mul_pos hδ_pos hε_pos
  let I_A6 := mkPreparedInput_A6 hδ_pos hr₀_pos hr₀_le1
  let L := I_A6.L ()
  let G := G_of_delta_A6 hδ_pos
  let gPos := G.shiftFrame v1_A6 r₀ hr₀_pos hb₁
  let gNeg := (G.shiftFrame v2_A6 r₀ hr₀_pos hb₂).reverseOrientZ4D
  obtain ⟨hbij₁, hbij₂⟩ := neck_bij_A6 hΨ₁_cd hΨ₂_cd hΨ₁_reg hΨ₂_reg hΨ₁_box hΨ₂_box
  obtain ⟨hlo₁, hhi₁, hlo₂, hhi₂⟩ := neck_flat_strips_A6 hδ_pos hε_pos hε_le_B1 hε_le_B2 hε_le16
    hr₀_le1 hb₁ hb₂ hball_in hΨ₁_lo hΨ₁_hi hΨ₂_lo hΨ₂_hi
  let N : SmoothDoubleTubeNeckData L G v1_A6 v2_A6 r₀ hr₀_pos hb₁ hb₂ :=
    SmoothDoubleTubeNeckData.ofFlatStrips L G v1_A6 v2_A6 r₀ hr₀_pos hb₁ hb₂
      hε_pos hε_pos hε_le16 hε_le16
      (fun p hp => (hΨ₁_reg (1 / 2) (Or.inl rfl) p hp).2)
      (fun p hp => (hΨ₂_reg (-1 / 2) (Or.inr rfl) p (by rwa [show p.1.1 2 - (-1 / 2) = p.1.1 2 + 1 / 2 by ring])).2)
      (fun z => chart1_A6 (Ψ₁ z)) (fun z => chart2_A6 (Ψ₂ z))
      (chart1_A6_contMDiff.comp hΨ₁_cd.contMDiff) (chart2_A6_contMDiff.comp hΨ₂_cd.contMDiff)
      (fun _ _ => False.elim) (fun _ _ => False.elim) hbij₁ hbij₂ hlo₁ hhi₁ hlo₂ hhi₂
  have hL_inj : Function.Injective L.core := fun w₁ w₂ hEq =>
    congrArg Prod.fst (I_A6.L_inj ()
      (a₁ := (w₁, ⟨0, mem_closedBall_self zero_le_one⟩)) (a₂ := (w₂, ⟨0, mem_closedBall_self zero_le_one⟩)) hEq)
  have hgPos_inj : Function.Injective gPos.core := fun w₁ w₂ hEq =>
    congrArg Prod.fst (G.shiftFrame_framing_inj (G_of_delta_A6_framing_inj hδ_pos) v1_A6 r₀ hr₀_pos hb₁
      (a₁ := (w₁, ⟨0, mem_closedBall_self zero_le_one⟩)) (a₂ := (w₂, ⟨0, mem_closedBall_self zero_le_one⟩)) hEq)
  have hgNeg_inj : Function.Injective gNeg.core := fun w₁ w₂ hEq => by
    have hinj_sh := G.shiftFrame_framing_inj (G_of_delta_A6_framing_inj hδ_pos) v2_A6 r₀ hr₀_pos hb₂
    have href : reflectZSphereS2 w₁ = reflectZSphereS2 w₂ := congrArg Prod.fst (hinj_sh hEq)
    apply Subtype.ext; ext i; fin_cases i
    · simpa [reflectZSphereS2, reflectZEuc3CLE] using congrArg (fun s : SphereS2 => s.1 0) href
    · simpa [reflectZSphereS2, reflectZEuc3CLE] using congrArg (fun s : SphereS2 => s.1 1) href
    · have h2 := congrArg (fun s : SphereS2 => s.1 2) href
      change -w₁.1 2 = -w₂.1 2 at h2; change w₁.1 2 = w₂.1 2; linarith only [h2]
  have h_w_ne : ∀ w : SphereS2, w.1 ≠ 0 := fun w h0 => by
    have h := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at h; norm_num at h
  have hcore_neck₁ : ∀ w : SphereS2, |w.1 2 - 1 / 2| ≤ 1 / 8 →
      N.toAnnularCInfFramedSphere.core w = chart1_A6 (Ψ₁ (neckModelMapZ (1 / 2) ε (w.1, 0))) := fun w hw => by
    change N.extMapRaw (w.1, 0) = _
    rw [N.extMapRaw_eq_neck1 (h_w_ne w)
      (by rw [unitVec3_of_mem_sphere w.2]; linarith only [(abs_le.mp hw).1])
      (by rw [unitVec3_of_mem_sphere w.2]; linarith only [(abs_le.mp hw).2]) (by simp; norm_num),
      unitVec3_of_mem_sphere w.2]
    rfl
  have hcore_neck₂ : ∀ w : SphereS2, |w.1 2 + 1 / 2| ≤ 1 / 8 →
      N.toAnnularCInfFramedSphere.core w = chart2_A6 (Ψ₂ (neckModelMapZ (-1 / 2) ε (w.1, 0))) := fun w hw => by
    change N.extMapRaw (w.1, 0) = _
    rw [N.extMapRaw_eq_neck2 (h_w_ne w)
      (by rw [unitVec3_of_mem_sphere w.2]; linarith only [(abs_le.mp hw).1])
      (by rw [unitVec3_of_mem_sphere w.2]; linarith only [(abs_le.mp hw).2]) (by simp; norm_num),
      unitVec3_of_mem_sphere w.2]
    rfl
  have hcore_rest : ∀ w : SphereS2,
      (∀ hw : |w.1 2| < 3 / 8, N.toAnnularCInfFramedSphere.core w =
        L.core ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (by linarith only [hw])⟩) ∧
      (∀ hw : 5 / 8 < w.1 2, N.toAnnularCInfFramedSphere.core w =
        gPos.core ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith only [hw])⟩) ∧
      (∀ hw : w.1 2 < -5 / 8, N.toAnnularCInfFramedSphere.core w =
        gNeg.core ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith only [hw])⟩) := fun w => by
    refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
    · change N.extMapRaw (w.1, 0) = _
      rw [N.extMapRaw_eq_mid (h_w_ne w) (by rw [unitVec3_of_mem_sphere w.2]; linarith only [(abs_lt.mp hw).1])
        (by rw [unitVec3_of_mem_sphere w.2]; linarith only [(abs_lt.mp hw).2]) (by simp; norm_num),
        unitVec3_of_mem_sphere w.2]
      exact L.extMap_eq ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (by linarith only [hw])⟩
        ⟨0, mem_closedBall_self zero_le_one⟩
    · change N.extMapRaw (w.1, 0) = _
      rw [N.extMapRaw_eq_north (h_w_ne w) (by rw [unitVec3_of_mem_sphere w.2]; linarith only [hw]) (by simp; norm_num),
        unitVec3_of_mem_sphere w.2]
      exact gPos.extMap_eq ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith only [hw])⟩
        ⟨0, mem_closedBall_self zero_le_one⟩
    · change N.extMapRaw (w.1, 0) = _
      rw [N.extMapRaw_eq_south (h_w_ne w) (by rw [unitVec3_of_mem_sphere w.2]; linarith only [hw]) (by simp; norm_num),
        unitVec3_of_mem_sphere w.2]
      exact gNeg.extMap_eq ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith only [hw])⟩
        ⟨0, mem_closedBall_self zero_le_one⟩
  have hdisj_disc_gPos : ∀ (u : ClosedD2) (w : SphereS2), discCInf_A6.core u ≠ gPos.core w := fun u w =>
    G_of_delta_A6_disj_disc hδ_pos u w
      ⟨v1_A6 + r₀ • 0, by simpa [mem_closedBall_zero_iff, norm_v1_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
  have hdisj_disc_gNeg : ∀ (u : ClosedD2) (w : SphereS2), discCInf_A6.core u ≠ gNeg.core w := fun u w =>
    G_of_delta_A6_disj_disc hδ_pos u (reflectZSphereS2 w)
      ⟨v2_A6 + r₀ • (reflectV0Euc2CLE 0), by simpa [mem_closedBall_zero_iff, norm_v2_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
  have hdisj_L_gPos : ∀ (w₁ w₂ : SphereS2), L.core w₁ ≠ gPos.core w₂ := fun w₁ w₂ =>
    G_of_delta_A6_disj_L hδ_pos hr₀_pos hr₀_le1 w₁ w₂
      ⟨v1_A6 + r₀ • 0, by simpa [mem_closedBall_zero_iff, norm_v1_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
  have hdisj_L_gNeg : ∀ (w₁ w₂ : SphereS2), L.core w₁ ≠ gNeg.core w₂ := fun w₁ w₂ =>
    G_of_delta_A6_disj_L hδ_pos hr₀_pos hr₀_le1 w₁ (reflectZSphereS2 w₂)
      ⟨v2_A6 + r₀ • (reflectV0Euc2CLE 0), by simpa [mem_closedBall_zero_iff, norm_v2_A6] using (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
  let F_A6 : SmoothDoubleTubedCliffordNeckFamily orientS2xS2_A6 collar_A6 I_A6.discCInf I_A6.L :=
    { G := fun _ => G, G_bij := fun _ => G_of_delta_A6_bijective_fderiv hδ_pos
      G_disj_bdy := fun _ _ => G_of_delta_A6_disj_bdy hδ_pos
      v₁ := fun _ => v1_A6, v₂ := fun _ => v2_A6, r₀ := fun _ => r₀
      hr₀ := fun _ => hr₀_pos, hb₁ := fun _ => hb₁, hb₂ := fun _ => hb₂
      gPos_retained_disj_KW := fun _ => gPos_A6_retained_disj_KW hδ_pos hr₀_pos hb₁
      gNeg_retained_disj_KW := fun _ => gNeg_A6_retained_disj_KW hδ_pos hr₀_pos hb₂
      N := fun _ => N
      neck₁_disj_KW := fun _ q hq => by
        have hbox := hΨ₁_box (1 / 2) (Or.inl rfl) q.1 q.2.1 (by linarith only [hq])
          ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))
        exact (chart1_A6_avoid_KW_bdy_disc hbox.2.1 hbox.2.2.1 hbox.2.2.2).1
      neck₂_disj_KW := fun _ q hq => by
        have hq' : |q.1.1 2 - (-1 / 2)| ≤ 9 / 64 := by
          rw [show q.1.1 2 - (-1 / 2) = q.1.1 2 + 1 / 2 by ring]; linarith only [hq]
        have hbox := hΨ₂_box (-1 / 2) (Or.inr rfl) q.1 q.2.1 hq'
          ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))
        exact (chart2_A6_avoid_KW_bdy_disc hbox.2.1 hbox.2.2.1 hbox.2.2.2).1
      neck₁_disj_bdy := fun _ _ q hq => by
        have hbox := hΨ₁_box (1 / 2) (Or.inl rfl) q.1 q.2.1 (by linarith only [hq])
          ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))
        exact (chart1_A6_avoid_KW_bdy_disc hbox.2.1 hbox.2.2.1 hbox.2.2.2).2.1
      neck₂_disj_bdy := fun _ _ q hq => by
        have hq' : |q.1.1 2 - (-1 / 2)| ≤ 9 / 64 := by
          rw [show q.1.1 2 - (-1 / 2) = q.1.1 2 + 1 / 2 by ring]; linarith only [hq]
        have hbox := hΨ₂_box (-1 / 2) (Or.inr rfl) q.1 q.2.1 hq'
          ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))
        exact (chart2_A6_avoid_KW_bdy_disc hbox.2.1 hbox.2.2.1 hbox.2.2.2).2.1
      D_small := fun _ => hasControlDiameter_r_A6 _ _
      lf_family := locallyFinite_of_finite _
      disc_avoid_neck₁ := fun _ _ u w hw => by
        rw [hcore_neck₁ w hw]
        have hbox := hΨ₁_box (1 / 2) (Or.inl rfl) w 0 (by linarith only [hw]) (by simp; norm_num)
        exact (chart1_A6_avoid_KW_bdy_disc hbox.2.1 hbox.2.2.1 hbox.2.2.2).2.2 u
      disc_avoid_neck₂ := fun _ _ u w hw => by
        rw [hcore_neck₂ w hw]
        have hw' : |w.1 2 - (-1 / 2)| ≤ 9 / 64 := by
          rw [show w.1 2 - (-1 / 2) = w.1 2 + 1 / 2 by ring]; linarith only [hw]
        have hbox := hΨ₂_box (-1 / 2) (Or.inr rfl) w 0 hw' (by simp; norm_num)
        exact (chart2_A6_avoid_KW_bdy_disc hbox.2.1 hbox.2.2.1 hbox.2.2.2).2.2 u
      disc_gPos_north := fun _ _ u w hEq => (hdisj_disc_gPos u w hEq).elim
      disc_gNeg_south := fun _ _ u w hEq => (hdisj_disc_gNeg u w hEq).elim
      disc_gPos_fin := fun _ _ => Set.finite_empty.subset fun q hq => (hdisj_disc_gPos q.1 q.2 hq).elim
      disc_gNeg_fin := fun _ _ => Set.finite_empty.subset fun q hq => (hdisj_disc_gNeg q.1 q.2 hq).elim
      disc_gPos_tr := fun _ _ q hq => (hdisj_disc_gPos q.1 q.2 hq).elim
      disc_gNeg_tr := fun _ _ q hq => (hdisj_disc_gNeg q.1 q.2 hq).elim
      disc_g_cancel := fun () () => by
        dsimp only
        rw [Finset.sum_eq_zero (fun q _ => (hdisj_disc_gPos q.1.1 q.1.2 q.2).elim),
          Finset.sum_eq_zero (fun q _ => (hdisj_disc_gNeg q.1.1 q.1.2 q.2).elim), add_zero]
      L_avoid_neck₁ := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      L_avoid_neck₂ := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      L_gPos_zone := fun _ _ w₁ w₂ hEq => (hdisj_L_gPos w₁ w₂ hEq).elim
      L_gNeg_zone := fun _ _ w₁ w₂ hEq => (hdisj_L_gNeg w₁ w₂ hEq).elim
      L_gPos_fin := fun _ _ => Set.finite_empty.subset fun q hq => (hdisj_L_gPos q.1 q.2 hq).elim
      L_gNeg_fin := fun _ _ => Set.finite_empty.subset fun q hq => (hdisj_L_gNeg q.1 q.2 hq).elim
      L_gPos_tr := fun _ _ q hq => (hdisj_L_gPos q.1 q.2 hq).elim
      L_gNeg_tr := fun _ _ q hq => (hdisj_L_gNeg q.1 q.2 hq).elim
      L_g_cancel := fun () () => by
        dsimp only
        rw [Finset.sum_eq_zero (fun q _ => (hdisj_L_gPos q.1.1 q.1.2 q.2).elim),
          Finset.sum_eq_zero (fun q _ => (hdisj_L_gNeg q.1.1 q.1.2 q.2).elim), add_zero]
      dual_avoid_neck₁ := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      dual_avoid_neck₂ := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      dual_L_mid := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      dual_gPos_north := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      dual_gNeg_south := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      dual_gPos_fin := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      dual_gNeg_fin := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      dual_gPos_tr := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      dual_gNeg_tr := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      dual_g_cancel := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
      hNeck₁_inj := fun _ w₁ hw₁ w₂ hw₂ hEq => by
        dsimp only at hEq
        rw [hcore_neck₁ w₁ hw₁, hcore_neck₁ w₂ hw₂] at hEq
        have hb1 := hΨ₁_box (1 / 2) (Or.inl rfl) w₁ 0 ((show |w₁.1 2 - 1 / 2| ≤ 1 / 8 from hw₁).trans (by norm_num)) (by simp; norm_num)
        have hb2 := hΨ₁_box (1 / 2) (Or.inl rfl) w₂ 0 ((show |w₂.1 2 - 1 / 2| ≤ 1 / 8 from hw₂).trans (by norm_num)) (by simp; norm_num)
        exact hΨ₁_inj (1 / 2) (Or.inl rfl) hw₁ hw₂
          (chart1_A6_injOn_box ⟨hb1.2.1, hb1.2.2.1⟩ ⟨hb2.2.1, hb2.2.2.1⟩ hEq)
      hNeck₂_inj := fun _ w₁ hw₁ w₂ hw₂ hEq => by
        dsimp only at hEq
        rw [hcore_neck₂ w₁ hw₁, hcore_neck₂ w₂ hw₂] at hEq
        have hw1' : |w₁.1 2 - (-1 / 2)| ≤ 1 / 8 := by rwa [show w₁.1 2 - (-1 / 2) = w₁.1 2 + 1 / 2 by ring]
        have hw2' : |w₂.1 2 - (-1 / 2)| ≤ 1 / 8 := by rwa [show w₂.1 2 - (-1 / 2) = w₂.1 2 + 1 / 2 by ring]
        have hb1 := hΨ₂_box (-1 / 2) (Or.inr rfl) w₁ 0 (by linarith only [hw1']) (by simp; norm_num)
        have hb2 := hΨ₂_box (-1 / 2) (Or.inr rfl) w₂ 0 (by linarith only [hw2']) (by simp; norm_num)
        exact hΨ₂_inj (-1 / 2) (Or.inr rfl) hw1' hw2'
          (chart2_A6_injOn_box ⟨hb1.2.1, hb1.2.2.1⟩ ⟨hb2.2.1, hb2.2.2.1⟩ hEq)
      hNecks_disj := fun _ w₁ w₂ hw₁ hw₂ => by
        rw [hcore_neck₁ w₁ hw₁, hcore_neck₂ w₂ hw₂]
        have hb1 := hΨ₁_box (1 / 2) (Or.inl rfl) w₁ 0 (by linarith only [hw₁]) (by simp; norm_num)
        have hw2' : |w₂.1 2 - (-1 / 2)| ≤ 9 / 64 := by
          rw [show w₂.1 2 - (-1 / 2) = w₂.1 2 + 1 / 2 by ring]; linarith only [hw₂]
        have hb2 := hΨ₂_box (-1 / 2) (Or.inr rfl) w₂ 0 hw2' (by simp; norm_num)
        exact chart1_A6_disj_chart2_A6 hb1.2.1 hb1.2.2.1 hb2.2.1 hb2.2.2.1
      hNeck₁_avoid_rest := fun _ w₁ w₂ hw₁ hw₂ => by
        rw [hcore_neck₁ w₁ hw₁]
        have hbox := hΨ₁_box (1 / 2) (Or.inl rfl) w₁ 0 (by linarith only [hw₁]) (by simp; norm_num)
        have hbox2 : |(Ψ₁ (neckModelMapZ (1 / 2) ε (w₁.1, 0))) 2| < r_box_A6 := hbox.2.1
        have hav := neck1_avoid_rest_A6 (w₂ := w₂) hδ_pos hε_pos hεB₁_pos hεB₁_le hε_le16
          hr₀_le1 hb₁ hb₂ hball_in hΨ₁_lo hΨ₁_hi hΨ₁_int hlo₁ hhi₁ hL_inj hgPos_inj hw₁ hbox2
        rcases hw₂ with hL | hN | hS
        · rw [(hcore_rest w₂).1 hL]; exact hav.1 hL
        · rw [(hcore_rest w₂).2.1 hN]; exact hav.2.1 hN
        · rw [(hcore_rest w₂).2.2 hS]; exact hav.2.2 hS
      hNeck₂_avoid_rest := fun _ w₁ w₂ hw₁ hw₂ => by
        rw [hcore_neck₂ w₁ hw₁]
        have hw1' : |w₁.1 2 - (-1 / 2)| ≤ 9 / 64 := by
          rw [show w₁.1 2 - (-1 / 2) = w₁.1 2 + 1 / 2 by ring]; linarith only [hw₁]
        have hbox := hΨ₂_box (-1 / 2) (Or.inr rfl) w₁ 0 hw1' (by simp; norm_num)
        have hbox2 : |(Ψ₂ (neckModelMapZ (-1 / 2) ε (w₁.1, 0))) 2| < r_box_A6 := hbox.2.1
        have hav := neck2_avoid_rest_A6 (w₂ := w₂) hδ_pos hε_pos hεB₂_pos hεB₂_le hε_le16
          hr₀_le1 hb₁ hb₂ hball_in hΨ₂_lo hΨ₂_hi hΨ₂_int hlo₂ hhi₂ hL_inj hgNeg_inj hw₁ hbox2
        rcases hw₂ with hL | hN | hS
        · rw [(hcore_rest w₂).1 hL]; exact hav.1 hL
        · rw [(hcore_rest w₂).2.1 hN]; exact hav.2.1 hN
        · rw [(hcore_rest w₂).2.2 hS]; exact hav.2.2 hS
      hPP_zone := fun _ w₁ w₂ hne hEq => (hne (hgPos_inj hEq)).elim
      hNN_zone := fun _ w₁ w₂ hne hEq => (hne (hgNeg_inj hEq)).elim
      hPN_zone := fun _ wP wN hEq => (gPos_A6_disj_gNeg_A6 hδ_pos hr₀_pos hb₁ hb₂ wP wN hEq).elim
      hfin_PP := fun _ => Set.finite_empty.subset fun q hq => (hq.1 (hgPos_inj hq.2)).elim
      hfin_NN := fun _ => Set.finite_empty.subset fun q hq => (hq.1 (hgNeg_inj hq.2)).elim
      hfin_PN := fun _ => Set.finite_empty.subset fun q hq =>
        (gPos_A6_disj_gNeg_A6 hδ_pos hr₀_pos hb₁ hb₂ q.1 q.2 hq).elim
      htr_PP := fun _ q hne hEq => (hne (hgPos_inj hEq)).elim
      htr_NN := fun _ q hne hEq => (hne (hgNeg_inj hEq)).elim
      htr_PN := fun _ q hEq => (gPos_A6_disj_gNeg_A6 hδ_pos hr₀_pos hb₁ hb₂ q.1 q.2 hEq).elim
      hsum_G := fun _ => by
        rw [Finset.sum_eq_zero (fun q _ => (q.2.1 (hgPos_inj q.2.2)).elim),
          Finset.sum_eq_zero (fun q _ => (q.2.1 (hgNeg_inj q.2.2)).elim),
          Finset.sum_eq_zero (fun q _ => (gPos_A6_disj_gNeg_A6 hδ_pos hr₀_pos hb₁ hb₂ q.1.1 q.1.2 q.2).elim)]
        ring }
  exact ⟨⟨I_A6, F_A6⟩⟩

private lemma exists_witness_A6 :
    Nonempty (Step3PreparedSmoothNeckWitness5D orientS2xS2_A6 collar_A6 S_big_A6) := by
  have hP0_det : 0 < LinearMap.det (ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap := by simp
  have hK0_1 : ∀ X : Euc 2, ((0 : Euc 2 →L[ℝ] Euc 2) X) 1 = 0 := fun _ => rfl
  have hcG_pos : 0 < (4 / Real.pi) / rc_A6 := div_pos (div_pos (by norm_num) Real.pi_pos) rc_A6_pos
  have haL_pos : 0 < η_L_A6 / 16 := by unfold η_L_A6; norm_num
  have hcL_pos : 0 < (4 / Real.pi) * R_L_A6 * (η_L_A6 / 16) / rc_A6 :=
    div_pos (mul_pos (mul_pos (div_pos (by norm_num) Real.pi_pos) R_L_A6_pos) haL_pos) rc_A6_pos
  obtain ⟨εB₁, εmax₁, δ₀₁, hεmax₁, hεmax₁_le, hεB₁_le, hδ₀₁, hBlend₁⟩ :=
    exists_euclidean_neck_exactBlend_interior_A6 r_H_A6_pos r_box_A6_pos
      (HG_A6 (-1)) (HL_A6 1) (HG_A6_contDiffOn (-1)) (HL_A6_contDiffOn (Or.inl rfl))
      (HG_A6_zero (-1)) (HL_A6_zero (Or.inl rfl))
      (ContinuousLinearMap.id ℝ (Euc 2)) PL_A6 hP0_det PL_A6_det_pos
      0 0 0 0 0 KL_A6 hK0_1 KL_A6_one sG_A6 (η_L_A6 / 16)
      ((4 / Real.pi) / rc_A6) ((4 / Real.pi) * R_L_A6 * (η_L_A6 / 16) / rc_A6)
      sG_A6_pos haL_pos hcG_pos hcL_pos
      (fun z => by simpa using HG_A6_fderiv_zero (-1) z)
      (fun z => by simpa using HL_A6_fderiv_zero (Or.inl rfl) z)
      0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  obtain ⟨εB₂, εmax₂, δ₀₂, hεmax₂, hεmax₂_le, hεB₂_le, hδ₀₂, hBlend₂⟩ :=
    exists_euclidean_neck_exactBlend_interior_A6 r_H_A6_pos r_box_A6_pos
      (HL_A6 (-1)) (HG_A6 1) (HL_A6_contDiffOn (Or.inr rfl)) (HG_A6_contDiffOn 1)
      (HL_A6_zero (Or.inr rfl)) (HG_A6_zero 1)
      PL_A6 (ContinuousLinearMap.id ℝ (Euc 2)) PL_A6_det_pos hP0_det
      0 0 0 0 KL_A6 0 KL_A6_one hK0_1 (η_L_A6 / 16) sG_A6
      ((4 / Real.pi) * R_L_A6 * (η_L_A6 / 16) / rc_A6) ((4 / Real.pi) / rc_A6)
      haL_pos sG_A6_pos hcL_pos hcG_pos
      (fun z => by simpa using HL_A6_fderiv_zero (Or.inr rfl) z)
      (fun z => by simpa using HG_A6_fderiv_zero 1 z)
      1 0 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_blendCapMap_bound_A6 0
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_blendCapMap_bound_A6 1
  let M_cap : ℝ := max M₀ M₁
  have hMcap_pos : 0 < M_cap := lt_of_lt_of_le hM₀_pos (le_max_left _ _)
  let ε : ℝ := min εmax₁ εmax₂
  have hε_pos : 0 < ε := lt_min hεmax₁ hεmax₂
  have hε_le₁ : ε ≤ εmax₁ := min_le_left _ _
  have hε_le₂ : ε ≤ εmax₂ := min_le_right _ _
  have hε_le16 : ε ≤ 1 / 16 := hε_le₁.trans (hεmax₁_le.trans hεB₁_le)
  let δ : ℝ := min (min δ₀₁ δ₀₂) (min (1 / 4) (r_H_A6 / (2 * (M_cap + 2))))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀₁ hδ₀₂) (lt_min (by norm_num) (div_pos r_H_A6_pos (by positivity)))
  have hδ_le₁ : δ ≤ δ₀₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le₂ : δ ≤ δ₀₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le4 : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_rH : δ * (M_cap + 2) < r_H_A6 := by
    have h1 : δ ≤ r_H_A6 / (2 * (M_cap + 2)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ * (2 * (M_cap + 2)) ≤ r_H_A6 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [hδ_pos, hMcap_pos, h2]
  have hr₀_le1 : δ * ε ≤ 1 := by nlinarith only [hδ_pos, hδ_le4, hε_pos, hε_le16]
  have hb₁ : ‖v1_A6‖ + δ * ε ≤ 1 := by rw [norm_v1_A6]; nlinarith only [hδ_pos, hδ_le4, hε_pos, hε_le16]
  have hb₂ : ‖v2_A6‖ + δ * ε ≤ 1 := by rw [norm_v2_A6]; nlinarith only [hδ_pos, hδ_le4, hε_pos, hε_le16]
  obtain ⟨Ψ₁, hΨ₁_cd, hΨ₁_lo, hΨ₁_hi, _, _, hΨ₁_inj, hΨ₁_reg, hΨ₁_box, hΨ₁_int⟩ :=
    hBlend₁ ε hε_pos hε_le₁ δ hδ_pos hδ_le₁
  obtain ⟨Ψ₂, hΨ₂_cd, hΨ₂_lo, hΨ₂_hi, _, _, hΨ₂_inj, hΨ₂_reg, hΨ₂_box, hΨ₂_int⟩ :=
    hBlend₂ ε hε_pos hε_le₂ δ hδ_pos hδ_le₂
  have hball_in : ∀ (lam : ℝ), lam = 0 ∨ lam = 1 → ∀ (u w_n : Euc 2), ‖u‖ ≤ 5 / 2 → ‖w_n‖ ≤ 2 * δ →
      euc2ProdToEuc4 (δ • blendCapMap lam u, w_n) ∈ Metric.ball (0 : Euc4) r_H_A6 := fun lam hlam u w_n hu hw => by
    rw [mem_ball_zero_iff]
    have hcap : ‖blendCapMap lam u‖ ≤ M_cap := by
      rcases hlam with rfl | rfl
      · exact (hM₀ u hu).trans (le_max_left _ _)
      · exact (hM₁ u hu).trans (le_max_right _ _)
    have h1 : ‖δ • blendCapMap lam u‖ ≤ δ * M_cap := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]; nlinarith only [hδ_pos, hcap]
    have hsq : ‖euc2ProdToEuc4 (δ • blendCapMap lam u, w_n)‖ ^ 2 =
        ‖δ • blendCapMap lam u‖ ^ 2 + ‖w_n‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs]; ring
    have hle : ‖euc2ProdToEuc4 (δ • blendCapMap lam u, w_n)‖ ≤ ‖δ • blendCapMap lam u‖ + ‖w_n‖ := by
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (δ • blendCapMap lam u, w_n)),
        norm_nonneg (δ • blendCapMap lam u), norm_nonneg w_n]
    linarith only [hle, h1, hw, hδ_rH]
  exact mk_neck_family_A6 hδ_pos hε_pos
    (lt_of_lt_of_le hεmax₁ hεmax₁_le) (lt_of_lt_of_le hεmax₂ hεmax₂_le)
    hεB₁_le hεB₂_le (hε_le₁.trans hεmax₁_le) (hε_le₂.trans hεmax₂_le) hε_le16
    hr₀_le1 hb₁ hb₂ hball_in hΨ₁_cd hΨ₂_cd hΨ₁_lo hΨ₁_hi hΨ₂_lo hΨ₂_hi
    hΨ₁_inj hΨ₂_inj hΨ₁_reg hΨ₂_reg hΨ₁_box hΨ₂_box hΨ₁_int hΨ₂_int

/-- **Concrete Non-Vacuity Witness for `Step3PreparedSmoothNeckWitness5D`** on
`M = SphereS2 × SphereS2` (`ι₁ = ι₂ = χ = Unit`). -/
def step3PreparedSmoothNeckWitness_A6 :
    Step3PreparedSmoothNeckWitness5D orientS2xS2_A6 collar_A6 S_big_A6 :=
  Classical.choice exists_witness_A6

/-- Existential non-vacuity statement matching `Accept/A6b.lean`. -/
theorem step3PreparedSmoothNeckWitness_nonvacuous_A6 :
    ∃ (M : Type) (_ : MetricSpace M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace Euc4 M) (_ : IsManifold (𝓘(ℝ, Euc4)) ∞ M)
      (r : M → HalfLine) (orient : SmoothOrientation4D M)
      (δ_det : ControlRadius) (ι₁ ι₂ χ : Type) (_ : Nonempty χ)
      (belt : ι₁ → AnnularCInfFramedSphere M ∅)
      (att : ι₂ → AnnularCInfFramedSphere M ∅)
      (perm : ι₁ ≃ ι₂) (p : ι₁ → M)
      (pairX : χ → ι₁) (pairY : χ → ι₂)
      (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
        ι₁ ι₂ χ belt att perm p pairX pairY)
      (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ),
      Nonempty (Step3PreparedSmoothNeckWitness5D orient C S_big) :=
  ⟨SphereS2 × SphereS2, inferInstance, inferInstance,
    chartedSpaceS2xS2_A7, isManifoldS2xS2_A7,
    r_A6, orientS2xS2_A6, δ_det_A6, Unit, Unit, Unit, ⟨()⟩,
    (fun _ => belt_A6), (fun _ => att_A6), Equiv.refl Unit,
    (fun _ => p_A6), (fun _ => ()), (fun _ => ()),
    collar_A6, S_big_A6, ⟨step3PreparedSmoothNeckWitness_A6⟩⟩

end SmoothNeckNonVacuityA6

#print axioms HG_A6_fderiv_zero
#print axioms HL_A6_fderiv_zero
#print axioms chart1_A6_HG_eq_gPos
#print axioms chart2_A6_HG_eq_gNeg
#print axioms chart1_A6_HL_eq_L
#print axioms chart2_A6_HL_eq_L
#print axioms step3PreparedSmoothNeckWitness_A6
#print axioms step3PreparedSmoothNeckWitness_nonvacuous_A6

end Poincare4DModern.Outer
