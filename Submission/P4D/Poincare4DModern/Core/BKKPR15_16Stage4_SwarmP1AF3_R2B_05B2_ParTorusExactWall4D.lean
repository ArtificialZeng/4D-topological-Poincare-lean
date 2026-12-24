import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B1_Stage1BaseCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module R2B_05B2: Exact Parallel-Torus `b_B` Wall, Wide Corridor (`δ_x = 2/5`), & Neck Disjointness
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_05B2_ParTorusExactWall4D`)

Establishes the exact algebraic characterization of `swarmParTorusMap ∩ (b_A ∪ b_B)` on the full
open collar `|v 0| < 5/4 ∧ |v 1| < 5/4` and proves three key theorems eliminating every `K_bB`
obstruction under the existing compiled `V0_03B` interface (`V0Stage1ExtClear` +
`SwarmOblig2BStage1KindClear` + `hCorner_pw`, zero interface churn):

1. **`r2b_swarmParTorusMap_mem_meridianB_iff`** (Exact `b_B` Wall IFF):
   `swarmParTorusMap sgn α ρ (torusThickMap θ φ v)` lies in `swarmModelMeridianB` attaching region
   iff `∃ s, s^2 + β(v 1)^2 ≤ (1/8)^2 ∧ θ''(θ) = rotAngle2D s torusAntiE0 ∧ v 0 = -(stripDeriv (v 1))⁻¹`.
2. **`r2b_swarmParTorusMap_wide_corridor_disj_all_capBdy`** (Uniform `δ_x = 2/5` Corridor):
   For ALL `0 < ε ≤ 1/8` and ALL `v = (1 + ε) • z` with `|v 1| ≤ 1/2` (in particular BOTH
   `|x| ≤ 2/5` AND `|x - π| ≤ 2/5`, giving `δ_x / 2 = 1/5 > 1/8` for Stage-2 `basisA`/`basisB`
   attaching boxes!), `cliffRhoSq > cliffR0 ^ 2` strictly — avoiding ALL `b_A k ∪ b_B k`.
3. **`r2b_parTorus_theta_not_in_wall_of_neg_quad`**, **`r2b_parTorus_theta_not_in_wall_of_near_e0`**,
   and **`r2b_parTorus_innerQ_disj_all_capBdy`**:
   - On `θ = rotAngle2D t torusBaseE0` with `t ∈ [-π/2, 0]`, `swarmParTorusMap` avoids `b_B`
     for ALL `φ ∈ S¹` and ALL `|v 0|, |v 1| < 5/4` (giving 100% `b_B`-free Stage-1 meridian caps `D_μ`
     at BOTH `((0, -1), (1, 0))` and `((1, 0), (0, 1))`, plus 100% `b_B`-free `basisA` cylinder at `θ = (0, -1)`!).
   - Every `w ∈ swarmFullThickTorus4D` hitting `b_A` or `b_B` satisfies `Q(w) > (7/16)^2`; hence by
     `(S1.t l).htor_inj j` + `V0Stage1ExtClear` + `SwarmOblig2BStage1KindClear`, the ENTIRE inner
     region `(S1.t l).torusMap j '' {z ∈ modelPuncturedTorus4D | Q(z) ≤ (7/16)^2}` is **100% disjoint
     from `v0AllCapBdy Qv`**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open scoped Manifold ContDiff InnerProductSpace Classical
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom

section SmoothTransitionAndPinchBounds

/-- Elementary cubic lower bound `x - x^3 / 6 ≤ Real.sin x` for all `0 ≤ x`. -/
lemma r2b_sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := fun t => by
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * t ^ 2 / 6) t := by
        simpa using (hasDerivAt_pow 3 t).div_const 6
      exact ((hasDerivAt_id t).sub hp).congr_deriv (by ring)
    exact h1.sub h2
  have hmono : Monotone f := monotone_of_deriv_nonneg
    (fun t => (hf_deriv t).differentiableAt)
    (fun t => by rw [(hf_deriv t).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)])
  have h0 : f 0 ≤ f x := hmono hx
  simp only [f, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
  linarith

/-- Symmetry `st(x) + st(1 - x) = 1` for `Real.smoothTransition`. -/
lemma r2b_smoothTransition_add_one_sub (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  have hden : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := Real.smoothTransition.pos_denom x
  unfold Real.smoothTransition
  have h1 : 1 - (1 - x) = x := by ring
  rw [h1, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div]
  exact div_self hden.ne'

/-- Exact midpoint `Real.smoothTransition (1 / 2) = 1 / 2`. -/
lemma r2b_smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h := r2b_smoothTransition_add_one_sub (1 / 2)
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1] at h; linarith

/-- Explicit ratio bound on `Real.smoothTransition u` for `u ∈ (0, 1)`. -/
lemma r2b_smoothTransition_eq_inv_one_add_exp {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.smoothTransition u = (1 + Real.exp (u⁻¹ - (1 - u)⁻¹))⁻¹ := by
  unfold Real.smoothTransition
  have h1 : expNegInvGlue u = Real.exp (-u⁻¹) := by simp [expNegInvGlue, not_le.mpr hu0]
  have h2 : expNegInvGlue (1 - u) = Real.exp (-(1 - u)⁻¹) := by
    simp [expNegInvGlue, not_le.mpr (sub_pos.mpr hu1)]
  rw [h1, h2]
  have he : 0 < Real.exp (-u⁻¹) := Real.exp_pos _
  have he2 : 0 < Real.exp (-(1 - u)⁻¹) := Real.exp_pos _
  have hmul : Real.exp (-u⁻¹) * (1 + Real.exp (u⁻¹ - (1 - u)⁻¹)) =
      Real.exp (-u⁻¹) + Real.exp (-(1 - u)⁻¹) := by
    rw [mul_add, mul_one, ← Real.exp_add]; congr 1; ring
  have hpos : 0 < 1 + Real.exp (u⁻¹ - (1 - u)⁻¹) := by positivity
  rw [div_eq_iff (add_pos he he2).ne', mul_comm, ← div_eq_mul_inv, eq_div_iff hpos.ne']
  exact hmul

/-- Cubic Taylor lower bound `1 + y + y^2/2 + y^3/6 ≤ exp y` for `0 ≤ y`. -/
lemma r2b_exp_ge_cubic {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h
  linarith

lemma r2b_st_le_of_exp_ge {u c : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hc0 : 0 < c)
    (he : c ≤ 1 + Real.exp (u⁻¹ - (1 - u)⁻¹)) :
    Real.smoothTransition u ≤ c⁻¹ := by
  rw [r2b_smoothTransition_eq_inv_one_add_exp hu0 hu1]
  exact inv_anti₀ hc0 he

/-- Helper: interval integral of a function vanishing on `uIcc a b` is `0`. -/
private lemma r2b_integral_eq_zero_on {f : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, f x = 0) :
    ∫ x in a..b, f x = 0 := by
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

/-- Exact integral `∫ u in 0..1, Real.smoothTransition u = 1 / 2`. -/
lemma r2b_integral_smoothTransition_unit :
    ∫ u in (0 : ℝ)..1, Real.smoothTransition u = 1 / 2 := by
  have hint : IntervalIntegrable Real.smoothTransition MeasureTheory.volume 0 1 :=
    Real.smoothTransition.continuous.intervalIntegrable 0 1
  have hsub : ∫ u in (0 : ℝ)..1, Real.smoothTransition (1 - u) =
      ∫ u in (0 : ℝ)..1, Real.smoothTransition u := by
    have h := intervalIntegral.integral_comp_sub_left Real.smoothTransition (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num] at h; exact h
  have hadd : (∫ u in (0 : ℝ)..1, Real.smoothTransition u) +
      (∫ u in (0 : ℝ)..1, Real.smoothTransition (1 - u)) = 1 := by
    have hint2 : IntervalIntegrable (fun u : ℝ => Real.smoothTransition (1 - u)) MeasureTheory.volume 0 1 :=
      (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add hint hint2]
    have hc : ∫ u in (0 : ℝ)..1, (Real.smoothTransition u + Real.smoothTransition (1 - u)) =
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr fun u _ => r2b_smoothTransition_add_one_sub u
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  linarith

/-- Exact normalization `circlePinchBumpMass = 1 / 4`. -/
lemma r2b_circlePinchBumpMass_eq : circlePinchBumpMass = 1 / 4 := by
  have hcb : Continuous circlePinchBump := contDiff_circlePinchBump.continuous
  have hi : ∀ a b : ℝ, IntervalIntegrable circlePinchBump MeasureTheory.volume a b :=
    fun a b => hcb.intervalIntegrable a b
  have hsplit : circlePinchBumpMass =
      (∫ s in (0 : ℝ)..(3 / 8 : ℝ), circlePinchBump s) +
      (∫ s in (3 / 8 : ℝ)..(1 / 2 : ℝ), circlePinchBump s) +
      (∫ s in (1 / 2 : ℝ)..(5 / 8 : ℝ), circlePinchBump s) +
      (∫ s in (5 / 8 : ℝ)..(3 / 4 : ℝ), circlePinchBump s) +
      (∫ s in (3 / 4 : ℝ)..(1 : ℝ), circlePinchBump s) := by
    unfold circlePinchBumpMass
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 / 8)) (hi (3 / 8) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (3 / 8) (1 / 2)) (hi (1 / 2) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (1 / 2) (5 / 8)) (hi (5 / 8) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (5 / 8) (3 / 4)) (hi (3 / 4) 1)]
    ring
  have hI1 : ∫ s in (0 : ℝ)..(3 / 8 : ℝ), circlePinchBump s = 0 :=
    r2b_integral_eq_zero_on fun s hs => by
      rw [Set.uIcc_of_le (by norm_num)] at hs; exact circlePinchBump_zero_of_le hs.2
  have hI2 : ∫ s in (3 / 8 : ℝ)..(1 / 2 : ℝ), circlePinchBump s = 1 / 16 := by
    have hcongr : ∫ s in (3 / 8 : ℝ)..(1 / 2 : ℝ), circlePinchBump s =
        ∫ s in (3 / 8 : ℝ)..(1 / 2 : ℝ), Real.smoothTransition (8 * s - 3) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      unfold circlePinchBump
      have h0 : 8 * (s - 5 / 8) ≤ 0 := by linarith [hs.2]
      rw [Real.smoothTransition.zero_of_nonpos h0, sub_zero, mul_one]
      congr 1; ring
    rw [hcongr]
    have hcomp : ∫ s in (3 / 8 : ℝ)..(1 / 2 : ℝ), Real.smoothTransition (8 * s - 3) =
        (8 : ℝ)⁻¹ • ∫ u in (8 * (3 / 8) - 3 : ℝ)..(8 * (1 / 2) - 3), Real.smoothTransition u :=
      intervalIntegral.integral_comp_mul_sub Real.smoothTransition (by norm_num : (8 : ℝ) ≠ 0) (3 : ℝ)
    rw [hcomp]
    have ha : (8 : ℝ) * (3 / 8) - 3 = 0 := by norm_num
    have hb : (8 : ℝ) * (1 / 2) - 3 = 1 := by norm_num
    rw [ha, hb, r2b_integral_smoothTransition_unit, smul_eq_mul]; norm_num
  have hI3 : ∫ s in (1 / 2 : ℝ)..(5 / 8 : ℝ), circlePinchBump s = 1 / 8 := by
    have hcongr : ∫ s in (1 / 2 : ℝ)..(5 / 8 : ℝ), circlePinchBump s =
        ∫ _ in (1 / 2 : ℝ)..(5 / 8 : ℝ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      exact circlePinchBump_one_of_mem hs.1 hs.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hI4 : ∫ s in (5 / 8 : ℝ)..(3 / 4 : ℝ), circlePinchBump s = 1 / 16 := by
    have hcongr : ∫ s in (5 / 8 : ℝ)..(3 / 4 : ℝ), circlePinchBump s =
        ∫ s in (5 / 8 : ℝ)..(3 / 4 : ℝ), (1 - Real.smoothTransition (8 * s - 5)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      unfold circlePinchBump
      have h1 : 1 ≤ 8 * (s - 3 / 8) := by linarith [hs.1]
      rw [Real.smoothTransition.one_of_one_le h1, one_mul]
      congr 2; ring
    rw [hcongr]
    have hcomp : ∫ s in (5 / 8 : ℝ)..(3 / 4 : ℝ), (1 - Real.smoothTransition (8 * s - 5)) =
        (8 : ℝ)⁻¹ • ∫ u in (8 * (5 / 8) - 5 : ℝ)..(8 * (3 / 4) - 5), (1 - Real.smoothTransition u) :=
      intervalIntegral.integral_comp_mul_sub (fun u => 1 - Real.smoothTransition u)
        (by norm_num : (8 : ℝ) ≠ 0) (5 : ℝ)
    rw [hcomp]
    have ha : (8 : ℝ) * (5 / 8) - 5 = 0 := by norm_num
    have hb : (8 : ℝ) * (3 / 4) - 5 = 1 := by norm_num
    rw [ha, hb, intervalIntegral.integral_sub intervalIntegrable_const
      (Real.smoothTransition.continuous.intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, r2b_integral_smoothTransition_unit]
    norm_num
  have hI5 : ∫ s in (3 / 4 : ℝ)..(1 : ℝ), circlePinchBump s = 0 :=
    r2b_integral_eq_zero_on fun s hs => by
      rw [Set.uIcc_of_le (by norm_num)] at hs; exact circlePinchBump_zero_of_ge hs.1
  rw [hsplit, hI1, hI2, hI3, hI4, hI5]; norm_num

/-- Sharp elementary bounds `301 / 1000 < circlePinchChiMass < 331 / 1000`. -/
lemma r2b_circlePinchChiMass_bounds :
    (301 / 1000 : ℝ) < circlePinchChiMass ∧ circlePinchChiMass < (331 / 1000 : ℝ) := by
  let g : ℝ → ℝ := fun s => 1 - circlePinchChi s
  have hg_c : Continuous g := continuous_const.sub contDiff_circlePinchChi.continuous
  have hi : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b => hg_c.intervalIntegrable a b
  have hle1 : ∀ s : ℝ, g s ≤ 1 := fun s => sub_le_self 1 (Real.smoothTransition.nonneg _)
  have hge0 : ∀ s : ℝ, 0 ≤ g s := fun s => sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hzero_ge : ∀ s : ℝ, 354 / 1000 ≤ s → g s = 0 := fun s hs => by
    dsimp only [g, circlePinchChi]
    rw [Real.smoothTransition.one_of_one_le (by nlinarith), sub_self]
  constructor
  · -- Lower bound via exact substitution `s = √(1 + u) / 4` + Chebyshev pairing `u ↔ 1 - u`!
    let sEnd : ℝ := Real.sqrt 2 / 4
    have hsq2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
      have : ((1414 / 1000 : ℝ)) ^ 2 < 2 := by norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hsq2_hi : Real.sqrt 2 < (1415 / 1000 : ℝ) := by
      have : (2 : ℝ) < (1415 / 1000) ^ 2 := by norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hsplit : circlePinchChiMass =
        (∫ s in (0 : ℝ)..(1 / 4 : ℝ), g s) +
        (∫ s in (1 / 4 : ℝ)..sEnd, g s) +
        (∫ s in sEnd..(1 : ℝ), g s) := by
      unfold circlePinchChiMass
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4)) (hi (1 / 4) 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hi (1 / 4) sEnd) (hi sEnd 1)]
      ring
    have hI1 : ∫ s in (0 : ℝ)..(1 / 4 : ℝ), g s = 1 / 4 := by
      have hc : ∫ s in (0 : ℝ)..(1 / 4 : ℝ), g s = ∫ _ in (0 : ℝ)..(1 / 4 : ℝ), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hs
        dsimp only [g]; rw [circlePinchChi_zero (by rw [abs_of_nonneg hs.1]; exact hs.2), sub_zero]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]; norm_num
    have hI3 : 0 ≤ ∫ s in sEnd..(1 : ℝ), g s :=
      intervalIntegral.integral_nonneg (by dsimp only [sEnd]; linarith) fun s _ => hge0 s
    -- Substitution `φ(u) = √(1 + u) / 4`, `φ'(u) = 1 / (8 √(1 + u))` on `[0, 1]`:
    let φ : ℝ → ℝ := fun u => Real.sqrt (1 + u) / 4
    let φ' : ℝ → ℝ := fun u => (8 * Real.sqrt (1 + u))⁻¹
    have hφ_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' u) u := fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpos : (0 : ℝ) < 1 + u := by linarith [hu.1]
      have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
      have hd2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x)) (1 / (2 * Real.sqrt (1 + u))) u :=
        hd1.sqrt hpos.ne'
      have hd3 := hd2.div_const 4
      refine hd3.congr_deriv ?_
      dsimp only [φ']; field_simp [(Real.sqrt_pos.mpr hpos).ne']; ring
    have hφ'_cont : ContinuousOn φ' (Set.uIcc (0 : ℝ) 1) := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpos : 0 < 8 * Real.sqrt (1 + u) := by
        have := Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + u by linarith [hu.1]); positivity
      exact ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).continuousAt.inv₀
        hpos.ne').continuousWithinAt
    have hφ0 : φ 0 = 1 / 4 := by dsimp only [φ]; norm_num
    have hφ1 : φ 1 = sEnd := by dsimp only [φ, sEnd]; norm_num
    have hgu : ∀ u ∈ Set.Icc (0 : ℝ) 1, g (φ u) = 1 - Real.smoothTransition u := fun u hu => by
      dsimp only [g, circlePinchChi, φ]
      have hsq : (Real.sqrt (1 + u) / 4) ^ 2 = (1 + u) / 16 := by
        rw [div_pow, Real.sq_sqrt (by linarith [hu.1])]; norm_num
      rw [hsq]; congr 2; ring
    have hmid_eq : ∫ s in (1 / 4 : ℝ)..sEnd, g s =
        ∫ u in (0 : ℝ)..1, (1 - Real.smoothTransition u) * φ' u := by
      have hsub' := intervalIntegral.integral_comp_mul_deriv hφ_deriv hφ'_cont hg_c
      rw [hφ0, hφ1] at hsub'
      rw [← hsub']
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      show g (φ u) * φ' u = (1 - Real.smoothTransition u) * φ' u
      rw [hgu u hu]
    -- Split `[0, 1] = [0, 1/2] + [1/2, 1]` and reflect `[1/2, 1]` via `u ↦ 1 - u`:
    let hfun : ℝ → ℝ := fun u => (1 - Real.smoothTransition u) * φ' u
    have hh_int : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
        IntervalIntegrable hfun MeasureTheory.volume a b := fun a b ha hb => by
      have hsub_u : Set.uIcc a b ⊆ Set.uIcc (0 : ℝ) 1 := by
        intro u hu; rw [Set.uIcc_of_le zero_le_one]
        rcases le_total a b with h | h
        · rw [Set.uIcc_of_le h] at hu; exact ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
        · rw [Set.uIcc_of_ge h] at hu; exact ⟨hb.1.trans hu.1, hu.2.trans ha.2⟩
      exact ((continuous_const.sub Real.smoothTransition.continuous).continuousOn.mul
        (hφ'_cont.mono hsub_u)).intervalIntegrable
    have hsp01 : ∫ u in (0 : ℝ)..1, hfun u =
        (∫ u in (0 : ℝ)..(1 / 2 : ℝ), hfun u) + (∫ u in (1 / 2 : ℝ)..1, hfun u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hh_int 0 (1 / 2) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩)
        (hh_int (1 / 2) 1 ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩)).symm
    have hrefl : ∫ u in (1 / 2 : ℝ)..1, hfun u =
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.smoothTransition u * φ' (1 - u) := by
      have hc : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), hfun (1 - u) = ∫ x in (1 - 1 / 2 : ℝ)..(1 - 0), hfun x :=
        intervalIntegral.integral_comp_sub_left hfun (1 : ℝ)
      have ha : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have hb : (1 : ℝ) - 0 = 1 := by norm_num
      rw [ha, hb] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only [hfun]; have := r2b_smoothTransition_add_one_sub u; congr 1; linarith
    have hφ'_int01 : IntervalIntegrable φ' MeasureTheory.volume 0 (1 / 2) :=
      (hφ'_cont.mono fun u hu => by
        rw [Set.uIcc_of_le (by norm_num)] at hu; rw [Set.uIcc_of_le zero_le_one]
        exact ⟨hu.1, hu.2.trans (by norm_num)⟩).intervalIntegrable
    have hφ'_int1 : IntervalIntegrable (fun u => φ' (1 - u)) MeasureTheory.volume 0 (1 / 2) := by
      refine ContinuousOn.intervalIntegrable fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      exact (hφ'_cont (1 - u) (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [hu.1, hu.2])).comp
        (continuous_const.sub continuous_id).continuousWithinAt
        (fun v hv => by rw [Set.uIcc_of_le (by norm_num)] at hv; rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [hv.1, hv.2])
    have hst_int1 : IntervalIntegrable (fun u => Real.smoothTransition u * φ' (1 - u)) MeasureTheory.volume 0 (1 / 2) :=
      (Real.smoothTransition.continuous.continuousOn.mul fun u hu => by
        rw [Set.uIcc_of_le (by norm_num)] at hu
        exact (hφ'_cont (1 - u) (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [hu.1, hu.2])).comp
          (continuous_const.sub continuous_id).continuousWithinAt
          (fun v hv => by rw [Set.uIcc_of_le (by norm_num)] at hv; rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [hv.1, hv.2])).intervalIntegrable
    have hcheb : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), (1 / 2 : ℝ) * (φ' u + φ' (1 - u)) ≤
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), (hfun u + Real.smoothTransition u * φ' (1 - u)) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hφ'_int01.add hφ'_int1).const_mul (1 / 2))
        ((hh_int 0 (1 / 2) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩).add hst_int1)
        fun u hu => ?_
      have hst_le : Real.smoothTransition u ≤ 1 / 2 :=
        (Real.smoothTransition.monotone hu.2).trans_eq r2b_smoothTransition_half
      have hφ_ge : φ' (1 - u) ≤ φ' u := by
        dsimp only [φ']
        have hpos : 0 < 8 * Real.sqrt (1 + u) := by
          have := Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + u by linarith [hu.1]); positivity
        refine inv_anti₀ hpos (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hu.2])) (by norm_num))
      dsimp only [hfun]; nlinarith
    have havg_eval : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), (φ' u + φ' (1 - u)) = sEnd - 1 / 4 := by
      rw [intervalIntegral.integral_add hφ'_int01 hφ'_int1]
      have hcomp : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), φ' (1 - u) = ∫ x in (1 - 1 / 2 : ℝ)..(1 - 0), φ' x :=
        intervalIntegral.integral_comp_sub_left φ' (1 : ℝ)
      have ha : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have hb : (1 : ℝ) - 0 = 1 := by norm_num
      rw [ha, hb] at hcomp
      rw [hcomp, intervalIntegral.integral_add_adjacent_intervals hφ'_int01
        (hφ'_cont.mono fun u hu => by
          rw [Set.uIcc_of_le (by norm_num)] at hu; rw [Set.uIcc_of_le zero_le_one]
          exact ⟨by linarith [hu.1], hu.2⟩).intervalIntegrable,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ'_cont.intervalIntegrable, hφ0, hφ1]
    have hI2_ge : (1 / 2 : ℝ) * (sEnd - 1 / 4) ≤ ∫ s in (1 / 4 : ℝ)..sEnd, g s := by
      rw [hmid_eq, hsp01, hrefl]
      have hadd := (intervalIntegral.integral_add
        (hh_int 0 (1 / 2) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩) hst_int1).symm
      change (∫ u in (0 : ℝ)..(1 / 2 : ℝ), hfun u) +
        (∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.smoothTransition u * φ' (1 - u)) =
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), (hfun u + Real.smoothTransition u * φ' (1 - u)) at hadd
      rw [hadd]
      have h2 := hcheb
      rw [intervalIntegral.integral_const_mul, havg_eval] at h2
      exact h2
    dsimp only [sEnd] at hI2_ge
    linarith
  · -- Upper bound: split `[0, 1]` at `307/1000` and `354/1000` (`g ≤ 1`, `g ≤ 1/2`, `g = 0`).
    have hsplit : circlePinchChiMass =
        (∫ s in (0 : ℝ)..(307 / 1000 : ℝ), g s) +
        (∫ s in (307 / 1000 : ℝ)..(354 / 1000 : ℝ), g s) +
        (∫ s in (354 / 1000 : ℝ)..(1 : ℝ), g s) := by
      unfold circlePinchChiMass
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (307 / 1000)) (hi (307 / 1000) 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hi (307 / 1000) (354 / 1000)) (hi (354 / 1000) 1)]
      ring
    have hI1 : ∫ s in (0 : ℝ)..(307 / 1000 : ℝ), g s ≤ 307 / 1000 := by
      have h := intervalIntegral.integral_mono_on (by norm_num) (hi 0 (307 / 1000))
        intervalIntegrable_const (fun s _ => hle1 s)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
    have hI2 : ∫ s in (307 / 1000 : ℝ)..(354 / 1000 : ℝ), g s ≤ (354 / 1000 - 307 / 1000) * (1 / 2) := by
      have h := intervalIntegral.integral_mono_on (by norm_num) (hi (307 / 1000) (354 / 1000))
        (intervalIntegrable_const (c := (1 / 2 : ℝ))) fun s hs => by
          change 1 - Real.smoothTransition (16 * (s ^ 2 - 1 / 16)) ≤ 1 / 2
          have hge : (1 / 2 : ℝ) ≤ 16 * (s ^ 2 - 1 / 16) := by nlinarith [hs.1]
          have hst : (1 / 2 : ℝ) ≤ Real.smoothTransition (16 * (s ^ 2 - 1 / 16)) :=
            r2b_smoothTransition_half.symm.trans_le (Real.smoothTransition.monotone hge)
          linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h; exact h
    have hI3 : ∫ s in (354 / 1000 : ℝ)..(1 : ℝ), g s = 0 :=
      r2b_integral_eq_zero_on fun s hs => by
        rw [Set.uIcc_of_le (by norm_num)] at hs; exact hzero_ge s hs.1
    linarith

/-- Exact `circlePinchDelta (1 / 2) = -(3 / 4) * circlePinchChiMass`, yielding
`1258 / 10000 < swarmNarrowPinchAngle lam (1 / 4)` for ALL `lam ∈ (0, 1]`. -/
lemma r2b_swarmNarrowPinchAngle_quarter_gt {lam : ℝ} (hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) :
    (1258 / 10000 : ℝ) < swarmNarrowPinchAngle lam (1 / 4) := by
  have hd_half : circlePinchDelta (1 / 2) = -(3 / 4 : ℝ) * circlePinchChiMass := by
    unfold circlePinchDelta circlePinchDeltaDeriv
    have hchi_int : IntervalIntegrable (fun t => -(1 - circlePinchChi t)) MeasureTheory.volume 0 (1 / 2) :=
      (continuous_const.sub contDiff_circlePinchChi.continuous).neg.intervalIntegrable _ _
    have hbmp_int : IntervalIntegrable (fun t => (circlePinchChiMass / circlePinchBumpMass) *
        (circlePinchBump t + circlePinchBump (-t))) MeasureTheory.volume 0 (1 / 2) :=
      ((contDiff_circlePinchBump.continuous.add
        (contDiff_circlePinchBump.continuous.comp continuous_neg)).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hchi_int hbmp_int, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul]
    have hC : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - circlePinchChi t) = circlePinchChiMass := by
      unfold circlePinchChiMass
      have hi1 : IntervalIntegrable (fun t => 1 - circlePinchChi t) MeasureTheory.volume 0 (1 / 2) :=
        (continuous_const.sub contDiff_circlePinchChi.continuous).intervalIntegrable 0 (1 / 2)
      have hi2 : IntervalIntegrable (fun t => 1 - circlePinchChi t) MeasureTheory.volume (1 / 2) 1 :=
        (continuous_const.sub contDiff_circlePinchChi.continuous).intervalIntegrable (1 / 2) 1
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hz : ∫ t in (1 / 2 : ℝ)..(1 : ℝ), (1 - circlePinchChi t) = 0 :=
        r2b_integral_eq_zero_on fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          rw [circlePinchChi_one (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]), sub_self]
      rw [hz, add_zero]
    have hB : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (circlePinchBump t + circlePinchBump (-t)) = 1 / 16 := by
      have hc1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (circlePinchBump t + circlePinchBump (-t)) =
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), circlePinchBump t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          have hneg : circlePinchBump (-t) = 0 := circlePinchBump_zero_of_le (by linarith [ht.1])
          rw [hneg, add_zero]
      rw [hc1]
      have hi : ∀ a b : ℝ, IntervalIntegrable circlePinchBump MeasureTheory.volume a b :=
        fun a b => contDiff_circlePinchBump.continuous.intervalIntegrable a b
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 / 8)) (hi (3 / 8) (1 / 2))]
      have hz : ∫ t in (0 : ℝ)..(3 / 8 : ℝ), circlePinchBump t = 0 :=
        r2b_integral_eq_zero_on fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht; exact circlePinchBump_zero_of_le ht.2
      have hseg : ∫ t in (3 / 8 : ℝ)..(1 / 2 : ℝ), circlePinchBump t = 1 / 16 := by
        have hcongr : ∫ s in (3 / 8 : ℝ)..(1 / 2 : ℝ), circlePinchBump s =
            ∫ s in (3 / 8 : ℝ)..(1 / 2 : ℝ), Real.smoothTransition (8 * s - 3) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le (by norm_num)] at hs
          unfold circlePinchBump
          have h0 : 8 * (s - 5 / 8) ≤ 0 := by linarith [hs.2]
          rw [Real.smoothTransition.zero_of_nonpos h0, sub_zero, mul_one]
          congr 1; ring
        rw [hcongr]
        have hcomp : ∫ s in (3 / 8 : ℝ)..(1 / 2 : ℝ), Real.smoothTransition (8 * s - 3) =
            (8 : ℝ)⁻¹ • ∫ u in (8 * (3 / 8) - 3 : ℝ)..(8 * (1 / 2) - 3), Real.smoothTransition u :=
          intervalIntegral.integral_comp_mul_sub Real.smoothTransition (by norm_num : (8 : ℝ) ≠ 0) (3 : ℝ)
        rw [hcomp]
        have ha : (8 : ℝ) * (3 / 8) - 3 = 0 := by norm_num
        have hb : (8 : ℝ) * (1 / 2) - 3 = 1 := by norm_num
        rw [ha, hb, r2b_integral_smoothTransition_unit, smul_eq_mul]; norm_num
      rw [hz, zero_add, hseg]
    rw [hC, hB, r2b_circlePinchBumpMass_eq]; ring
  unfold swarmNarrowPinchAngle circlePinchAngle
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, hd_half]
  have hcm := r2b_circlePinchChiMass_bounds
  nlinarith

/-- Oddness of `swarmNarrowPinchAngle`. -/
lemma r2b_swarmNarrowPinchAngle_neg (lam s : ℝ) :
    swarmNarrowPinchAngle lam (-s) = -swarmNarrowPinchAngle lam s := by
  unfold swarmNarrowPinchAngle circlePinchAngle
  rw [show 2 * (-s) = -(2 * s) by ring, circlePinchDelta_odd]; ring

/-- Sharper upper bound `swarmParZeroAngle < -415 / 1000`. -/
lemma r2b_swarmParZeroAngle_lt : swarmParZeroAngle < -(415 / 1000 : ℝ) := by
  by_contra hge; push Not at hge
  have hmono := strictMono_swarmShiftAngle.monotone hge
  rw [swarmShiftAngle_swarmParZeroAngle] at hmono
  unfold swarmShiftAngle at hmono
  rw [Real.sin_neg] at hmono
  have hsin := r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 415 / 1000)
  linarith

/-- Upper bound `circlePinchAngle (1 / 64) t < 165 / 1000` for all `0 ≤ t ≤ 4412 / 10000`. -/
lemma r2b_circlePinchAngle_near_7_16_lt {t : ℝ} (ht_le : t ≤ 4412 / 10000) :
    circlePinchAngle (1 / 64) t < 165 / 1000 := by
  have hmono : circlePinchAngle (1 / 64) t ≤ circlePinchAngle (1 / 64) (4412 / 10000) :=
    (circlePinchAngle_strictMono (by norm_num) (by norm_num)).monotone ht_le
  refine hmono.trans_lt ?_
  set T : ℝ := 4412 / 10000
  have hd_T : circlePinchDelta T =
      -circlePinchChiMass + 4 * circlePinchChiMass * (∫ s in (3 / 8 : ℝ)..T, Real.smoothTransition (8 * s - 3)) := by
    unfold circlePinchDelta circlePinchDeltaDeriv
    have hchi_int : IntervalIntegrable (fun s => -(1 - circlePinchChi s)) MeasureTheory.volume 0 T :=
      (continuous_const.sub contDiff_circlePinchChi.continuous).neg.intervalIntegrable _ _
    have hbmp_int : IntervalIntegrable (fun s => (circlePinchChiMass / circlePinchBumpMass) *
        (circlePinchBump s + circlePinchBump (-s))) MeasureTheory.volume 0 T :=
      ((contDiff_circlePinchBump.continuous.add
        (contDiff_circlePinchBump.continuous.comp continuous_neg)).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hchi_int hbmp_int, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul]
    have hC : ∫ s in (0 : ℝ)..T, (1 - circlePinchChi s) = circlePinchChiMass := by
      unfold circlePinchChiMass
      have hi1 : IntervalIntegrable (fun s => 1 - circlePinchChi s) MeasureTheory.volume 0 T :=
        (continuous_const.sub contDiff_circlePinchChi.continuous).intervalIntegrable 0 T
      have hi2 : IntervalIntegrable (fun s => 1 - circlePinchChi s) MeasureTheory.volume T 1 :=
        (continuous_const.sub contDiff_circlePinchChi.continuous).intervalIntegrable T 1
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hz : ∫ s in T..(1 : ℝ), (1 - circlePinchChi s) = 0 :=
        r2b_integral_eq_zero_on fun s hs => by
          rw [Set.uIcc_of_le (by dsimp only [T]; norm_num)] at hs
          rw [circlePinchChi_one (by rw [abs_of_nonneg (by dsimp only [T] at hs; linarith [hs.1])]; dsimp only [T] at hs; linarith [hs.1]), sub_self]
      rw [hz, add_zero]
    have hB : ∫ s in (0 : ℝ)..T, (circlePinchBump s + circlePinchBump (-s)) =
        ∫ s in (3 / 8 : ℝ)..T, Real.smoothTransition (8 * s - 3) := by
      have hc1 : ∫ s in (0 : ℝ)..T, (circlePinchBump s + circlePinchBump (-s)) =
          ∫ s in (0 : ℝ)..T, circlePinchBump s :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le (by dsimp only [T]; norm_num)] at hs
          have hneg : circlePinchBump (-s) = 0 := circlePinchBump_zero_of_le (by linarith [hs.1])
          rw [hneg, add_zero]
      rw [hc1]
      have hi : ∀ a b : ℝ, IntervalIntegrable circlePinchBump MeasureTheory.volume a b :=
        fun a b => contDiff_circlePinchBump.continuous.intervalIntegrable a b
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 / 8)) (hi (3 / 8) T)]
      have hz : ∫ s in (0 : ℝ)..(3 / 8 : ℝ), circlePinchBump s = 0 :=
        r2b_integral_eq_zero_on fun s hs => by
          rw [Set.uIcc_of_le (by norm_num)] at hs; exact circlePinchBump_zero_of_le hs.2
      rw [hz, zero_add]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by dsimp only [T]; norm_num)] at hs
      unfold circlePinchBump
      have h0 : 8 * (s - 5 / 8) ≤ 0 := by dsimp only [T] at hs; linarith [hs.2]
      rw [Real.smoothTransition.zero_of_nonpos h0, sub_zero, mul_one]
      congr 1; ring
    rw [hC, hB, r2b_circlePinchBumpMass_eq]; ring
  -- Bound `∫_{3/8}^T st(8s - 3) ds = (1/8) * ∫_0^{5296/10000} st(u) du ≤ (1/8) * ∫_0^{53/100} st(u) du`:
  have hcomp : ∫ s in (3 / 8 : ℝ)..T, Real.smoothTransition (8 * s - 3) =
      (8 : ℝ)⁻¹ • ∫ u in (8 * (3 / 8) - 3 : ℝ)..(8 * T - 3), Real.smoothTransition u :=
    intervalIntegral.integral_comp_mul_sub Real.smoothTransition (by norm_num : (8 : ℝ) ≠ 0) (3 : ℝ)
  have hU_eq : 8 * T - 3 = 5296 / 10000 := by dsimp only [T]; norm_num
  have hL_eq : (8 : ℝ) * (3 / 8) - 3 = 0 := by norm_num
  rw [hU_eq, hL_eq, smul_eq_mul] at hcomp
  have hist : ∀ a b : ℝ, IntervalIntegrable Real.smoothTransition MeasureTheory.volume a b :=
    fun a b => Real.smoothTransition.continuous.intervalIntegrable a b
  have hle_53 : ∫ u in (0 : ℝ)..(5296 / 10000 : ℝ), Real.smoothTransition u ≤
      ∫ u in (0 : ℝ)..(53 / 100 : ℝ), Real.smoothTransition u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hist 0 (5296 / 10000)) (hist (5296 / 10000) (53 / 100))]
    have hnn : 0 ≤ ∫ u in (5296 / 10000 : ℝ)..(53 / 100 : ℝ), Real.smoothTransition u :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ => Real.smoothTransition.nonneg u
    linarith
  have hst_14 : Real.smoothTransition (1 / 4) ≤ 9 / 100 := by
    have he := r2b_exp_ge_cubic (y := (1 / 4 : ℝ)⁻¹ - (1 - 1 / 4)⁻¹) (by norm_num)
    exact (r2b_st_le_of_exp_ge (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 100 / 9) (by norm_num at he ⊢; linarith)).trans_eq (by norm_num)
  have hst_38 : Real.smoothTransition (3 / 8) ≤ 27 / 100 := by
    have he := r2b_exp_ge_cubic (y := (3 / 8 : ℝ)⁻¹ - (1 - 3 / 8)⁻¹) (by norm_num)
    exact (r2b_st_le_of_exp_ge (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 100 / 27) (by norm_num at he ⊢; linarith)).trans_eq (by norm_num)
  have hst_716 : Real.smoothTransition (7 / 16) ≤ 38 / 100 := by
    have he := r2b_exp_ge_cubic (y := (7 / 16 : ℝ)⁻¹ - (1 - 7 / 16)⁻¹) (by norm_num)
    exact (r2b_st_le_of_exp_ge (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 100 / 38) (by norm_num at he ⊢; linarith)).trans_eq (by norm_num)
  have hst_53 : Real.smoothTransition (53 / 100) ≤ 58 / 100 := by
    have he := Real.add_one_le_exp ((53 / 100 : ℝ)⁻¹ - (1 - 53 / 100)⁻¹)
    exact (r2b_st_le_of_exp_ge (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 100 / 58) (by norm_num at he ⊢; linarith)).trans_eq (by norm_num)
  have hseg : ∀ {a b c : ℝ}, a ≤ b → Real.smoothTransition b ≤ c →
      ∫ u in a..b, Real.smoothTransition u ≤ (b - a) * c := fun {a b c} hab hbc => by
    have h := intervalIntegral.integral_mono_on hab (hist a b) intervalIntegrable_const
      fun u hu => (Real.smoothTransition.monotone hu.2).trans hbc
    rw [intervalIntegral.integral_const, smul_eq_mul] at h; exact h
  have h53_le : ∫ u in (0 : ℝ)..(53 / 100 : ℝ), Real.smoothTransition u ≤ 13 / 100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hist 0 (1 / 4)) (hist (1 / 4) (53 / 100)),
      ← intervalIntegral.integral_add_adjacent_intervals (hist (1 / 4) (3 / 8)) (hist (3 / 8) (53 / 100)),
      ← intervalIntegral.integral_add_adjacent_intervals (hist (3 / 8) (7 / 16)) (hist (7 / 16) (53 / 100)),
      ← intervalIntegral.integral_add_adjacent_intervals (hist (7 / 16) (1 / 2)) (hist (1 / 2) (53 / 100))]
    have s1 := hseg (by norm_num : (0 : ℝ) ≤ 1 / 4) hst_14
    have s2 := hseg (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8) hst_38
    have s3 := hseg (by norm_num : (3 / 8 : ℝ) ≤ 7 / 16) hst_716
    have s4 := hseg (by norm_num : (7 / 16 : ℝ) ≤ 1 / 2) r2b_smoothTransition_half.le
    have s5 := hseg (by norm_num : (1 / 2 : ℝ) ≤ 53 / 100) hst_53
    linarith
  have hI_le : ∫ s in (3 / 8 : ℝ)..T, Real.smoothTransition (8 * s - 3) ≤ 13 / 800 := by
    rw [hcomp]; linarith
  have hcm := r2b_circlePinchChiMass_bounds
  unfold circlePinchAngle; rw [hd_T]
  dsimp only [T] at hI_le ⊢
  nlinarith

/-- Iterated upper bound on `swarmStepAngleC 1`: every step adds at most `swarmStepT`. -/
lemma r2b_swarmStepAngleC_iter_bounds (k : ℕ) (θ : ℝ) :
    θ ≤ (swarmStepAngleC 1)^[k] θ ∧ (swarmStepAngleC 1)^[k] θ ≤ θ + (k : ℝ) * swarmStepT := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold swarmStepAngleC
    have hb := swarmStepBump_bounds (Real.cos ((swarmStepAngleC 1)^[k] θ))
    have ht := swarmStepT_pos.le
    change θ ≤ (swarmStepAngleC 1)^[k] θ + swarmStepT * 1 * swarmStepBump (Real.cos ((swarmStepAngleC 1)^[k] θ)) ∧
      (swarmStepAngleC 1)^[k] θ + swarmStepT * 1 * swarmStepBump (Real.cos ((swarmStepAngleC 1)^[k] θ)) ≤
        θ + ((k + 1 : ℕ) : ℝ) * swarmStepT
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, mul_one]
    constructor <;> nlinarith [ih.1, ih.2, hb.1, hb.2, ht]

/-- Polar action of `swarmStepDiskDiffeo2D^[k]` on `S¹`. -/
lemma r2b_swarmStepDisk2D_iter_sphere (k : ℕ) (θ : ℝ) :
    swarmStepDiskDiffeo2D.toEquiv^[k] (rotAngle2D θ torusBaseE0) =
      rotAngle2D ((swarmStepAngleC 1)^[k] θ) torusBaseE0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change swarmStepDisk2D (rotAngle2D _ torusBaseE0) = _
    have h := swarmStepDisk2D_polar zero_lt_one ((swarmStepAngleC 1)^[k] θ)
    rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at h
    exact h

/-- Polar action of `swarmPuncDiskDiffeo2D` on `rotAngle2D t torusBaseE0` for `|t| ≤ 1 / 2`. -/
lemma r2b_swarmPuncDiskDiffeo2D_polar_small {t : ℝ} (ht : |t| ≤ 1 / 2) :
    swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusBaseE0) =
      rotAngle2D ((swarmStepAngleC 1)^[swarmStepCount] (circlePinchAngle (1 / 64) t)) torusBaseE0 := by
  change (swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv
    (swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0)) = _
  rw [SmoothEucDiffeo.iterate_apply]
  have hpi := Real.two_le_pi
  have hpinch : swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0) =
      rotAngle2D (circlePinchAngle (1 / 64) t) torusBaseE0 := by
    have h := swarmPinchAtE0Disk2D_polar zero_lt_one t
    dsimp only at h
    rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at h
    rw [h, show (1 : ℝ) - 63 / 64 * 1 = 1 / 64 by norm_num]
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    have hsin_lt : |Real.sin t| < 7 / 8 := Real.abs_sin_le_abs.trans_lt (by linarith)
    have hcond : (rotAngle2D t torusAntiE0) 0 < 0 ∧
        |(rotAngle2D t torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D t torusAntiE0‖ := by
      rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
      exact ⟨by linarith, hsin_lt⟩
    have hcp : circlePinchMap (1 / 64) (rotAngle2D t torusAntiE0) =
        rotAngle2D (circlePinchAngle (1 / 64) t) torusAntiE0 := by
      unfold circlePinchMap; rw [ite_eq_left hcond]; dsimp only
      rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
      have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
      rw [h1, neg_neg, Real.arcsin_sin (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2]),
        rotAngle2D_torusAntiE0]
    rw [hcp]; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
  rw [hpinch, r2b_swarmStepDisk2D_iter_sphere]

/-- Helper: `rotAngle2D a torusBaseE0 = rotAngle2D b torusBaseE0` with `|a - b| < 2π` forces `a = b`. -/
lemma r2b_rotAngle2D_base_eq_of_abs_sub_lt {a b : ℝ} (h : |a - b| < 2 * Real.pi)
    (heq : rotAngle2D a torusBaseE0 = rotAngle2D b torusBaseE0) : a = b := by
  have hcos : Real.cos (a - b) = 1 := by
    have hc : Real.cos a = Real.cos b := by
      have := congrArg (fun v : Euc 2 => v 0) heq; simpa [rotAngle2D_torusBaseE0] using this
    have hs : Real.sin a = Real.sin b := by
      have := congrArg (fun v : Euc 2 => v 1) heq; simpa [rotAngle2D_torusBaseE0] using this
    rw [Real.cos_sub, hc, hs, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq b
  rw [Real.cos_eq_one_iff] at hcos
  rcases hcos with ⟨k, hk⟩
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have habs : |(k : ℝ) * (2 * Real.pi)| = |a - b| := by rw [hk]
    rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hpi)] at habs
    nlinarith [habs, h1, hpi]
  subst hk0; simp at hk; linarith

/-- Polar formula for `swarmNarrowPinchMap lam (rotAngle2D (π + α) torusBaseE0)` when `|α| ≤ 1`. -/
lemma r2b_swarmNarrowPinchMap_rotAnti {lam α : ℝ} (hα : |α| ≤ 1) :
    swarmNarrowPinchMap lam (rotAngle2D (Real.pi + α) torusBaseE0) =
      rotAngle2D (swarmNarrowPinchAngle lam α) torusAntiE0 := by
  have heq : rotAngle2D (Real.pi + α) torusBaseE0 = rotAngle2D α torusAntiE0 := by
    rw [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0]
    ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
  rw [heq]
  have hpi := Real.pi_gt_three
  by_cases hlt : |α| < 3 / 8
  · have hcos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    have hsin : |Real.sin α| < 7 / 8 := Real.abs_sin_le_abs.trans_lt (by linarith)
    have hcond : (rotAngle2D α torusAntiE0) 0 < 0 ∧
        |(rotAngle2D α torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D α torusAntiE0‖ := by
      rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
      exact ⟨by linarith, hsin⟩
    unfold swarmNarrowPinchMap; rw [ite_eq_left hcond]; dsimp only
    rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
    have h1 : (WithLp.toLp 2 ![-Real.cos α, -Real.sin α] : Euc 2) 1 = -Real.sin α := by simp
    rw [h1, neg_neg, Real.arcsin_sin (by linarith [(abs_lt.mp hlt).1]) (by linarith [(abs_lt.mp hlt).2]),
      rotAngle2D_torusAntiE0]
  · push Not at hlt
    rw [swarmNarrowPinchAngle_eq_self hlt]
    by_cases hcond : (rotAngle2D α torusAntiE0) 0 < 0 ∧
        |(rotAngle2D α torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D α torusAntiE0‖
    · unfold swarmNarrowPinchMap; rw [ite_eq_left hcond]; dsimp only
      rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
      have h1 : (WithLp.toLp 2 ![-Real.cos α, -Real.sin α] : Euc 2) 1 = -Real.sin α := by simp
      rw [h1, neg_neg, Real.arcsin_sin (by linarith [(abs_le.mp hα).1]) (by linarith [(abs_le.mp hα).2]),
        swarmNarrowPinchAngle_eq_self hlt]
    · unfold swarmNarrowPinchMap; rw [ite_eq_right hcond]

/-- If `θ' = rotAngle2D γ torusBaseE0` with `γ ∈ [-π + 3/8, π - 1/4]`, then for EVERY `lam ∈ (0, 1]`,
`swarmNarrowPinchMap lam θ'` avoids `{rotAngle2D s torusAntiE0 | |s| ≤ 1258 / 10000}`! -/
lemma r2b_swarmNarrowPinchMap_not_wall_of_angle {lam γ s : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hγ_lo : -Real.pi + 3 / 8 ≤ γ) (hγ_hi : γ ≤ Real.pi - 1 / 4)
    (hs : |s| ≤ 1258 / 10000) :
    swarmNarrowPinchMap lam (rotAngle2D γ torusBaseE0) ≠ rotAngle2D s torusAntiE0 := by
  intro hEq
  have hpi := Real.pi_gt_three
  have hAnti_eq : ∀ x : ℝ, rotAngle2D x torusAntiE0 = rotAngle2D (Real.pi + x) torusBaseE0 := fun x => by
    rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
  by_cases hhi : Real.pi - 1 ≤ γ
  · set α := γ - Real.pi
    have hα_abs : |α| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hα_le : α ≤ -(1 / 4 : ℝ) := by dsimp only [α]; linarith
    have hγe : γ = Real.pi + α := by dsimp only [α]; ring
    rw [hγe, r2b_swarmNarrowPinchMap_rotAnti hα_abs, hAnti_eq, hAnti_eq] at hEq
    have hsn_lo : -1 ≤ swarmNarrowPinchAngle lam α := by
      have := (swarmNarrowPinchAngle_strictMono hlam0 hlam1).monotone (abs_le.mp hα_abs).1
      rwa [swarmNarrowPinchAngle_eq_self (by norm_num : (3 / 8 : ℝ) ≤ |-1|)] at this
    have hsn_hi : swarmNarrowPinchAngle lam α < -(1258 / 10000 : ℝ) := by
      have h1 := (swarmNarrowPinchAngle_strictMono hlam0 hlam1).monotone hα_le
      rw [r2b_swarmNarrowPinchAngle_neg] at h1
      linarith [r2b_swarmNarrowPinchAngle_quarter_gt hlam0.le hlam1]
    have he := r2b_rotAngle2D_base_eq_of_abs_sub_lt (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]) hEq
    linarith [(abs_le.mp hs).1]
  · push Not at hhi
    -- Outside `|γ - π| < 1`, `swarmNarrowPinchMap lam` is the identity!
    have hid : swarmNarrowPinchMap lam (rotAngle2D γ torusBaseE0) = rotAngle2D γ torusBaseE0 := by
      by_cases hc : 0 ≤ (rotAngle2D γ torusBaseE0) 0
      · exact swarmNarrowPinchMap_eq_id_of_nonneg hc
      · push Not at hc
        refine swarmNarrowPinchMap_eq_id_of_abs_ge (by rw [norm_rotAngle2D, norm_torusBaseE0]; exact zero_lt_one) ?_
        rw [norm_rotAngle2D, norm_torusBaseE0, mul_one, rotAngle2D_torusBaseE0]
        simp only [Fin.isValue, Matrix.cons_val_one]
        by_cases hg0 : 0 ≤ γ
        · have hcos_neg : Real.cos γ < 0 := by simpa [rotAngle2D_torusBaseE0] using hc
          have hge_half : Real.pi / 2 < γ := by
            by_contra hle; push Not at hle
            linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩]
          have h1 : Real.sin 1 ≤ Real.sin γ := by
            rw [← Real.sin_pi_sub γ]
            exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
          have h2 : (3 / 8 : ℝ) ≤ Real.sin 1 := by
            have := r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1); linarith
          simp only [Matrix.cons_val_zero]
          rw [abs_of_nonneg (by linarith [h1, h2])]; linarith
        · push Not at hg0
          exfalso
          have hcos_neg : Real.cos γ < 0 := by simpa [rotAngle2D_torusBaseE0] using hc
          have hlt_half : γ < -(Real.pi / 2) := by
            by_contra hge; push Not at hge
            linarith [Real.cos_nonneg_of_mem_Icc ⟨hge, by linarith⟩]
          have hβ : (3 / 8 : ℝ) ≤ γ + Real.pi := by linarith
          have h1 : Real.sin (γ + Real.pi) = -Real.sin γ := by rw [Real.sin_add_pi]
          have : (rotAngle2D γ torusBaseE0) = rotAngle2D (Real.pi + (γ + Real.pi)) torusBaseE0 := by
            rw [show Real.pi + (γ + Real.pi) = γ + 2 * Real.pi by ring, rotAngle2D_torusBaseE0,
              rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
          by_cases hsmall : γ + Real.pi ≤ 1
          · rw [this, r2b_swarmNarrowPinchMap_rotAnti (by rw [abs_of_nonneg (by linarith)]; exact hsmall),
              swarmNarrowPinchAngle_eq_self (by rw [abs_of_nonneg (by linarith)]; exact hβ),
              hAnti_eq, hAnti_eq] at hEq
            have he := r2b_rotAngle2D_base_eq_of_abs_sub_lt
              (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]) hEq
            linarith [(abs_le.mp hs).2]
          · push Not at hsmall
            have hs1 : Real.sin 1 ≤ -Real.sin γ := by
              rw [← h1]
              exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
            have hs1' : (3 / 8 : ℝ) ≤ Real.sin 1 := by
              have := r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1); linarith
            have hid2 : swarmNarrowPinchMap lam (rotAngle2D γ torusBaseE0) = rotAngle2D γ torusBaseE0 :=
              swarmNarrowPinchMap_eq_id_of_abs_ge (by rw [norm_rotAngle2D, norm_torusBaseE0]; exact zero_lt_one)
                (by rw [norm_rotAngle2D, norm_torusBaseE0, mul_one, rotAngle2D_torusBaseE0]
                    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
                    rw [abs_of_neg (by linarith [hs1, hs1'])]; linarith)
            rw [hid2, hAnti_eq] at hEq
            have hEq2 : rotAngle2D (γ + 2 * Real.pi) torusBaseE0 = rotAngle2D (Real.pi + s) torusBaseE0 := by
              rw [← hEq, rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
              ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
            have he := r2b_rotAngle2D_base_eq_of_abs_sub_lt
              (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]) hEq2
            linarith [(abs_le.mp hs).2]
    rw [hid, hAnti_eq] at hEq
    by_cases hsgn : 0 ≤ γ
    · have he := r2b_rotAngle2D_base_eq_of_abs_sub_lt
        (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]) hEq
      linarith [(abs_le.mp hs).1]
    · push Not at hsgn
      have hEq2 : rotAngle2D (γ + 2 * Real.pi) torusBaseE0 = rotAngle2D (Real.pi + s) torusBaseE0 := by
        rw [← hEq, rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
        ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
      have he := r2b_rotAngle2D_base_eq_of_abs_sub_lt
        (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]) hEq2
      linarith [(abs_le.mp hs).2]

/-- **Lower-Right Quadrant Wall Avoidance (`r2b_parTorus_theta_not_in_wall_of_neg_quad`)**:
For EVERY `t ∈ [-π/2, 0]` and EVERY `lam ∈ (0, 1]`, `rotAngle2D t torusBaseE0` never lands in the
`b_B` / `b_A` attaching strip `{|s| ≤ 1258 / 10000}`! -/
theorem r2b_parTorus_theta_not_in_wall_of_neg_quad {lam t s : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (ht_lo : -Real.pi / 2 ≤ t) (ht_hi : t ≤ 0) (hs : |s| ≤ 1258 / 10000) :
    swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusBaseE0)) ≠
      rotAngle2D s torusAntiE0 := by
  have hpi := Real.pi_gt_three
  have hpinch : ∃ s₀ : ℝ, -(Real.pi / 2) ≤ s₀ ∧ s₀ ≤ 0 ∧
      swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0) = rotAngle2D s₀ torusBaseE0 := by
    by_cases hsm : -(1 / 2 : ℝ) ≤ t
    · have h0 : circlePinchAngle (1 / 64) 0 = 0 := by
        rw [circlePinchAngle_eq_mul (by norm_num)]; norm_num
      have hle0 : circlePinchAngle (1 / 64) t ≤ 0 :=
        ((circlePinchAngle_strictMono (by norm_num) (by norm_num)).monotone ht_hi).trans_eq h0
      have hge : -(1 : ℝ) ≤ circlePinchAngle (1 / 64) t := by
        have := (circlePinchAngle_strictMono (lam := 1 / 64) (by norm_num) (by norm_num)).monotone (by linarith : (-1 : ℝ) ≤ t)
        rwa [circlePinchAngle_eq_self (by norm_num : (3 / 4 : ℝ) ≤ |-1|)] at this
      have h := swarmPinchAtE0Disk2D_polar zero_lt_one t
      dsimp only at h
      rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at h
      have hcos_pos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hsin_lt : |Real.sin t| < 7 / 8 := Real.abs_sin_le_abs.trans_lt (by rw [abs_of_nonpos ht_hi]; linarith)
      have hcond : (rotAngle2D t torusAntiE0) 0 < 0 ∧
          |(rotAngle2D t torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D t torusAntiE0‖ := by
        rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
        exact ⟨by linarith, hsin_lt⟩
      refine ⟨circlePinchAngle (1 / 64) t, by linarith, hle0, ?_⟩
      rw [h, show (1 : ℝ) - 63 / 64 * 1 = 1 / 64 by norm_num]
      unfold circlePinchMap; rw [ite_eq_left hcond]; dsimp only
      rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
      have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
      rw [h1, neg_neg, Real.arcsin_sin (by linarith) (by linarith)]
      ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0]
    · push Not at hsm
      by_cases h34 : -(3 / 4 : ℝ) ≤ t
      · have h0 : circlePinchAngle (1 / 64) 0 = 0 := by
          rw [circlePinchAngle_eq_mul (by norm_num)]; norm_num
        have hle0 : circlePinchAngle (1 / 64) t ≤ 0 :=
          ((circlePinchAngle_strictMono (by norm_num) (by norm_num)).monotone ht_hi).trans_eq h0
        have hge : -(3 / 4 : ℝ) ≤ circlePinchAngle (1 / 64) t := by
          have := (circlePinchAngle_strictMono (lam := 1 / 64) (by norm_num) (by norm_num)).monotone h34
          rwa [circlePinchAngle_eq_self (by norm_num : (3 / 4 : ℝ) ≤ |-(3 / 4)|)] at this
        have h := swarmPinchAtE0Disk2D_polar zero_lt_one t
        dsimp only at h
        rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at h
        have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have hsin_lt : |Real.sin t| < 7 / 8 := Real.abs_sin_le_abs.trans_lt (by rw [abs_of_nonpos ht_hi]; linarith)
        have hcond : (rotAngle2D t torusAntiE0) 0 < 0 ∧
            |(rotAngle2D t torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D t torusAntiE0‖ := by
          rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
          exact ⟨by linarith, hsin_lt⟩
        refine ⟨circlePinchAngle (1 / 64) t, by linarith, hle0, ?_⟩
        rw [h, show (1 : ℝ) - 63 / 64 * 1 = 1 / 64 by norm_num]
        unfold circlePinchMap; rw [ite_eq_left hcond]; dsimp only
        rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
        have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
        rw [h1, neg_neg, Real.arcsin_sin (by linarith) (by linarith)]
        ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0]
      · push Not at h34
        refine ⟨t, by linarith, ht_hi, ?_⟩
        have h := swarmPinchAtE0Disk2D_polar zero_lt_one t
        dsimp only at h
        rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at h
        rw [h, show (1 : ℝ) - 63 / 64 * 1 = 1 / 64 by norm_num]
        unfold circlePinchMap
        split_ifs with hcond
        · dsimp only
          rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
          have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
          rw [h1, neg_neg, Real.arcsin_sin (by linarith) (by linarith),
            circlePinchAngle_eq_self (by rw [abs_of_nonpos ht_hi]; linarith)]
          ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0]
        · ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
  obtain ⟨s₀, hs₀_lo, hs₀_hi, hpe⟩ := hpinch
  have heq_punc : swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusBaseE0) =
      rotAngle2D ((swarmStepAngleC 1)^[swarmStepCount] s₀) torusBaseE0 := by
    change (swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv
      (swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0)) = _
    rw [SmoothEucDiffeo.iterate_apply, hpe, r2b_swarmStepDisk2D_iter_sphere]
  rw [heq_punc]
  have hb := r2b_swarmStepAngleC_iter_bounds swarmStepCount s₀
  have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
    unfold swarmStepT
    have hpos : (0 : ℝ) < swarmStepCount := Nat.cast_pos.mpr swarmStepCount_pos
    field_simp [hpos.ne']
  rw [hNT] at hb
  exact r2b_swarmNarrowPinchMap_not_wall_of_angle hlam0 hlam1
    (by linarith) (by linarith [swarmParBeta_bounds.2]) hs

/-- **Near-Puncture (`‖θ - e₀‖ ≤ 7 / 16`) Wall Avoidance (`r2b_parTorus_theta_not_in_wall_of_near_e0`)**:
For EVERY `θ : BoundaryS1` with `‖θ.1 - torusBaseE0‖ ≤ 7 / 16` and EVERY `lam ∈ (0, 1]`,
`swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D θ)` avoids `{rotAngle2D s torusAntiE0 | |s| ≤ 1258 / 10000}`! -/
theorem r2b_parTorus_theta_not_in_wall_of_near_e0 {lam s : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {θ : BoundaryS1} (hθ : ‖(θ : Euc 2) - torusBaseE0‖ ≤ 7 / 16)
    (hs : |s| ≤ 1258 / 10000) :
    swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv θ.1) ≠ rotAngle2D s torusAntiE0 := by
  have hθn : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hsq : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (θ : Euc 2); rw [Fin.sum_univ_two, hθn] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hd2 : (θ.1 0 - 1) ^ 2 + (θ.1 1) ^ 2 ≤ (7 / 16 : ℝ) ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq ((θ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two] at h
    have h0 : ((θ : Euc 2) - torusBaseE0) 0 = θ.1 0 - 1 := by simp [torusBaseE0]
    have h1 : ((θ : Euc 2) - torusBaseE0) 1 = θ.1 1 := by simp [torusBaseE0]
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
    nlinarith [h, hθ, norm_nonneg ((θ : Euc 2) - torusBaseE0)]
  have hθ0_pos : (0 : ℝ) < θ.1 0 := by nlinarith
  have hθ1_le : |θ.1 1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (θ.1 0)]
  set t : ℝ := Real.arcsin (θ.1 1)
  have hsin_t : Real.sin t = θ.1 1 := Real.sin_arcsin (abs_le.mp hθ1_le).1 (abs_le.mp hθ1_le).2
  have hcos_t : Real.cos t = θ.1 0 := by
    have hnn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hcs := Real.cos_sq_add_sin_sq t; rw [hsin_t] at hcs; nlinarith
  have hθ_eq : (θ : Euc 2) = rotAngle2D t torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, hcos_t, hsin_t]
  have ht_abs : |t| ≤ 4412 / 10000 := by
    have h2sin : 2 * |Real.sin (t / 2)| ≤ 7 / 16 := by
      have hsq_half : (2 * Real.sin (t / 2)) ^ 2 = 2 - 2 * Real.cos t := by
        have h := Real.cos_two_mul' (t / 2)
        have hcs := Real.cos_sq_add_sin_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h; nlinarith
      have : 2 - 2 * Real.cos t ≤ (7 / 16 : ℝ) ^ 2 := by rw [hcos_t]; nlinarith
      have hab : (2 * |Real.sin (t / 2)|) ^ 2 ≤ (7 / 16 : ℝ) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_pow]; linarith
      nlinarith [abs_nonneg (Real.sin (t / 2))]
    have hpi := Real.pi_gt_three
    have ht_half_le : |t / 2| ≤ Real.pi / 4 := by
      have h1 := Real.neg_pi_div_two_le_arcsin (θ.1 1)
      have h2 := Real.arcsin_le_pi_div_two (θ.1 1)
      rw [abs_le]; constructor <;> linarith
    by_contra hgt; push Not at hgt
    have hsin_lb : Real.sin (2206 / 10000) ≤ |Real.sin (t / 2)| := by
      have habs_eq : |Real.sin (t / 2)| = Real.sin |t / 2| := by
        rcases le_or_gt 0 (t / 2) with hnn | hneg
        · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [(abs_le.mp ht_half_le).2]))]
        · rw [abs_of_neg hneg, Real.sin_neg, abs_of_nonpos (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(t / 2)) (by linarith [(abs_le.mp ht_half_le).1]), Real.sin_neg (t / 2)])]
      rw [habs_eq]
      have hgt2 : (2206 / 10000 : ℝ) ≤ |t / 2| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [abs_nonneg (t / 2)], by linarith⟩ hgt2
    have hcube := r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 2206 / 10000)
    linarith
  rw [hθ_eq, r2b_swarmPuncDiskDiffeo2D_polar_small (ht_abs.trans (by norm_num))]
  have hpi := Real.pi_gt_three
  have hb := r2b_swarmStepAngleC_iter_bounds swarmStepCount (circlePinchAngle (1 / 64) t)
  have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
    unfold swarmStepT
    have hpos : (0 : ℝ) < swarmStepCount := Nat.cast_pos.mpr swarmStepCount_pos
    field_simp [hpos.ne']
  rw [hNT] at hb
  have hs0_hi : circlePinchAngle (1 / 64) t < 165 / 1000 :=
    r2b_circlePinchAngle_near_7_16_lt (abs_le.mp ht_abs).2
  have hs0_lo : -(1 : ℝ) ≤ circlePinchAngle (1 / 64) t := by
    have := (circlePinchAngle_strictMono (lam := 1 / 64) (by norm_num) (by norm_num)).monotone
      (show (-1 : ℝ) ≤ t by linarith [(abs_le.mp ht_abs).1])
    rwa [circlePinchAngle_eq_self (by norm_num : (3 / 4 : ℝ) ≤ |-1|)] at this
  have hphi := r2b_swarmParZeroAngle_lt
  exact r2b_swarmNarrowPinchMap_not_wall_of_angle hlam0 hlam1
    (by linarith) (by unfold swarmParBeta at hb; linarith) hs

end SmoothTransitionAndPinchBounds

section ExactWallAndWideCorridor

/-- Exact open-collar formula for `swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)` on
`|v 0| < 5/4 ∧ |v 1| < 5/4`. -/
lemma r2b_swarmParTorusMap_apply_open (sgnV1 : Bool) {α ρ : ℝ}
    (_hα : |α| ≤ 1 / 16) (_hρ0 : 0 < ρ) (_hρ : ρ ≤ 1 / 32)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1)
    (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    let vf := swarmParFlipV1 sgnV1 v
    let vn := normalStripMap α ρ vf
    let θ'' := swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ)
    let φ'' := swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ)
    swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v) =
      euc2ProdToEuc4
        ((1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ''),
         (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ'')) ∧
    0 < 1 + (vn 0 + vn 1) / 64 ∧ 0 < 1 + (vn 0 - vn 1) / 64 ∧
    ‖θ''‖ = 1 ∧ ‖φ''‖ = 1 := by
  intro vf vn θ'' φ''
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ
    (hv0.trans (by norm_num)) (hv1.trans (by norm_num))
  have hθ' : ‖swarmPuncDiskDiffeo2D.toEquiv θ‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖swarmPuncDiskDiffeo2D.toEquiv φ‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D, hφ]
  have hvf0 : |vf 0| < 5 / 4 := by dsimp only [vf]; rwa [swarmParFlipV1_apply0]
  have hvf1 : |vf 1| < 5 / 4 := by
    dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv1]
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open hθ' hφ'
    (hvf0.trans (by norm_num)) (hvf1.trans (by norm_num))
  have hstrip : swarmParStrip4D sgnV1 α ρ (torusThickMap θ φ v) = torusThickMap θ'' φ'' vn := by
    unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap
    rw [h1, h2, h3, k1, k2, k3]
  have hθ''n : ‖θ''‖ = 1 := by dsimp only [θ'']; rw [norm_swarmNarrowPinchMap, hθ']
  have hφ''n : ‖φ''‖ = 1 := by dsimp only [φ'']; rw [norm_swarmNarrowPinchMap, hφ']
  have hsd := stripDeriv_bounds (vf 1)
  have hsq2 : Real.sqrt 2 < 3 / 2 := by
    have : (2 : ℝ) < (3 / 2) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hvn0 : |vn 0| < 2 := by
    change |vf 0 * Real.cos (α + ρ * stripAngle (vf 1)) * stripDeriv (vf 1)| < 2
    have hsd_pos : 0 < stripDeriv (vf 1) := lt_of_lt_of_le zero_lt_one hsd.1
    rw [abs_mul, abs_mul, abs_of_pos hsd_pos]
    have hc := Real.abs_cos_le_one (α + ρ * stripAngle (vf 1))
    have h1 : |vf 0| * |Real.cos (α + ρ * stripAngle (vf 1))| ≤ |vf 0| :=
      mul_le_of_le_one_right (abs_nonneg _) hc
    nlinarith [hsd.2, hsq2, hvf0, abs_nonneg (vf 0), hsd_pos]
  have hvn1 : |vn 1| ≤ 1 := by
    change |Real.sin (α + ρ * stripAngle (vf 1))| ≤ 1; exact Real.abs_sin_le_one _
  have hp1 : 0 < 1 + (vn 0 + vn 1) / 64 := by linarith [(abs_lt.mp hvn0).1, (abs_le.mp hvn1).1]
  have hp2 : 0 < 1 + (vn 0 - vn 1) / 64 := by linarith [(abs_lt.mp hvn0).1, (abs_le.mp hvn1).2]
  have htwist : a4CliffordTwist (torusThickMap θ'' φ'' vn) =
      euc2ProdToEuc4 ((1 + (vn 0 + vn 1) / 64) • (-θ''), (1 + (vn 0 - vn 1) / 64) • (-φ'')) :=
    a4CliffordTwist_torusThickMap hθ''n hφ''n (by linarith [(abs_lt.mp hvn0).1]) (by linarith [(abs_le.mp hvn1).1])
  refine ⟨?_, hp1, hp2, hθ''n, hφ''n⟩
  unfold swarmParTorusMap; rw [hstrip, htwist]
  unfold swarmPsiShift
  have hf : euc4FstCLM (euc2ProdToEuc4 ((1 + (vn 0 + vn 1) / 64) • (-θ''), (1 + (vn 0 - vn 1) / 64) • (-φ''))) =
      (1 + (vn 0 + vn 1) / 64) • (-θ'') := by simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hs : euc4SndCLM (euc2ProdToEuc4 ((1 + (vn 0 + vn 1) / 64) • (-θ''), (1 + (vn 0 - vn 1) / 64) • (-φ''))) =
      (1 + (vn 0 - vn 1) / 64) • (-φ'') := by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hf, hs, swarmAngleShift2D_smul_pos hp1, swarmAngleShift2D_smul_pos hp2]

/-- Injectivity of `swarmAngleShift2D` on unit vectors. -/
lemma r2b_swarmAngleShift2D_injOn_sphere {u₁ u₂ : Euc 2} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1)
    (heq : swarmAngleShift2D u₁ = swarmAngleShift2D u₂) : u₁ = u₂ := by
  obtain ⟨a, ha⟩ := euc2_polar_repr (norm_ne_zero_iff.mp (h1.symm ▸ one_ne_zero))
  obtain ⟨b, hb⟩ := euc2_polar_repr (norm_ne_zero_iff.mp (h2.symm ▸ one_ne_zero))
  rw [h1, one_smul] at ha; rw [h2, one_smul] at hb
  rw [ha, hb, swarmAngleShift2D_rotBase, swarmAngleShift2D_rotBase] at heq
  have hcos : Real.cos (swarmShiftAngle a - swarmShiftAngle b) = 1 := by
    have hc : Real.cos (swarmShiftAngle a) = Real.cos (swarmShiftAngle b) := by
      have := congrArg (fun v : Euc 2 => v 0) heq; simpa [rotAngle2D_torusBaseE0] using this
    have hs : Real.sin (swarmShiftAngle a) = Real.sin (swarmShiftAngle b) := by
      have := congrArg (fun v : Euc 2 => v 1) heq; simpa [rotAngle2D_torusBaseE0] using this
    rw [Real.cos_sub, hc, hs]; simpa [sq] using Real.cos_sq_add_sin_sq (swarmShiftAngle b)
  rw [Real.cos_eq_one_iff] at hcos
  rcases hcos with ⟨k, hk⟩
  have hsh : swarmShiftAngle a = swarmShiftAngle (b + k * (2 * Real.pi)) := by
    rw [swarmShiftAngle_add_int_mul_two_pi]; linarith
  have hab : a = b + k * (2 * Real.pi) := strictMono_swarmShiftAngle.injective hsh
  rw [ha, hb, hab, rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
  ext i; fin_cases i <;> simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Helper: evenness of `stripDeriv`. -/
lemma r2b_stripDeriv_neg (s : ℝ) : stripDeriv (-s) = stripDeriv s := by
  unfold stripDeriv; simp

/-- Helper: `thetaPinchScale ρ v = ρ` when `v 0 ≤ -1 / 2`. -/
lemma r2b_thetaPinchScale_eq_rho {ρ : ℝ} {v : Euc 2} (hv : v 0 ≤ -(1 / 2 : ℝ)) :
    thetaPinchScale ρ v = ρ := by
  unfold thetaPinchScale
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

set_option maxHeartbeats 600000 in
/-- **Exact `b_B` Wall IFF (`r2b_swarmParTorusMap_mem_meridianB_iff`)**:
For `0 < α ≤ 1/200`, `0 < ρ ≤ α/8`, `θ φ : BoundaryS1`, `|v 0| < 5/4`, `|v 1| < 5/4`,
`swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)` belongs to `swarmModelMeridianB.framing '' attachingRegion`
IF AND ONLY IF `∃ s, s^2 + β^2 ≤ (1/8)^2 ∧ swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D θ) = rotAngle2D s torusAntiE0 ∧ v 0 = -(stripDeriv (v 1))⁻¹`! -/
theorem r2b_swarmParTorusMap_mem_meridianB_iff (sgnV1 : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    (∃ p : attachingRegion,
        swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v) = swarmModelMeridianB.framing p.1) ↔
      ∃ s : ℝ,
        s ^ 2 + (α + ρ * stripAngle ((swarmParFlipV1 sgnV1 v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 ∧
        swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv θ.1) = rotAngle2D s torusAntiE0 ∧
        v 0 = -(stripDeriv (v 1))⁻¹ := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hθn : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hφn : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
  obtain ⟨happ, hp1, hp2, hθ''n, hφ''n⟩ :=
    r2b_swarmParTorusMap_apply_open sgnV1 hα16 hρ0 hρ32 hθn hφn hv0 hv1
  set vf := swarmParFlipV1 sgnV1 v
  set β := α + ρ * stripAngle (vf 1)
  have hvf0 : vf 0 = v 0 := swarmParFlipV1_apply0 sgnV1 v
  have hvf1_abs : |vf 1| < 5 / 4 := by
    dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv1]
  have hβ_abs : |β| < 1 / 4 := normalStripMap_angle_bound hα16 hρ0 hρ32 (by linarith)
  have hsd_eq : stripDeriv (vf 1) = stripDeriv (v 1) := by
    dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs
    · exact r2b_stripDeriv_neg (v 1)
    · rfl
  have hsd_b := stripDeriv_bounds (v 1)
  have hcos_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hβ_abs).1, Real.pi_gt_three],
      by linarith [(abs_lt.mp hβ_abs).2, Real.pi_gt_three]⟩
  have hneg_anti : ∀ s : ℝ, -(rotAngle2D s torusAntiE0) = rotAngle2D s torusBaseE0 := fun s => by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
  constructor
  · rintro ⟨p, hp⟩
    rw [happ] at hp
    set s := (p.1.2 : Euc 2) 0 / 8
    set t := (p.1.2 : Euc 2) 1 / 8
    have hst_sq : s ^ 2 + t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      have hw := mem_closedBall_zero_iff.mp p.1.2.2
      have hsq := EuclideanSpace.norm_sq_eq (p.1.2 : Euc 2)
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      dsimp only [s, t]; nlinarith [norm_nonneg (p.1.2 : Euc 2)]
    have ht_abs : |t| ≤ 1 / 8 := by
      have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg s]
      exact abs_le_of_sq_le_sq ht2 (by norm_num)
    have hq1_pos : 0 < 1 - (Real.cos t + Real.sin t) / 64 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one t)).2, (abs_le.mp (Real.abs_sin_le_one t)).2]
    have hq2_pos : 0 < 1 - (Real.cos t - Real.sin t) / 64 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one t)).2, (abs_le.mp (Real.abs_sin_le_one t)).1]
    have hmf : euc4FstCLM (swarmModelMeridianB.framing p.1) =
        (1 - (Real.cos t + Real.sin t) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0 := by
      change euc4FstCLM (swarmMeridianBExt (handleToEuc4 p.1)) = _
      unfold swarmMeridianBExt
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, s, t]
    have hms : euc4SndCLM (swarmModelMeridianB.framing p.1) =
        (1 - (Real.cos t - Real.sin t) / 64) • swarmDiskShift2D (-p.1.1.1) := by
      change euc4SndCLM (swarmMeridianBExt (handleToEuc4 p.1)) = _
      unfold swarmMeridianBExt
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, t]
    have hfst : (1 + ((normalStripMap α ρ vf) 0 + (normalStripMap α ρ vf) 1) / 64) •
        swarmAngleShift2D (-swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ.1)) =
        (1 - (Real.cos t + Real.sin t) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0 := by
      have h0 := congrArg euc4FstCLM hp
      rw [hmf] at h0
      simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
    have hsnd : (1 + ((normalStripMap α ρ vf) 0 - (normalStripMap α ρ vf) 1) / 64) •
        swarmAngleShift2D (-swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ.1)) =
        (1 - (Real.cos t - Real.sin t) / 64) • swarmDiskShift2D (-p.1.1.1) := by
      have h0 := congrArg euc4SndCLM hp
      rw [hms] at h0
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
    have hnf : 1 + ((normalStripMap α ρ vf) 0 + (normalStripMap α ρ vf) 1) / 64 =
        1 - (Real.cos t + Real.sin t) / 64 := by
      have hn := congrArg norm hfst
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp1.le, Real.norm_of_nonneg hq1_pos.le,
        norm_swarmAngleShift2D, norm_neg, hθ''n, norm_rotAngle2D, norm_torusBaseE0, mul_one, mul_one] at hn
      exact hn
    have hns : 1 + ((normalStripMap α ρ vf) 0 - (normalStripMap α ρ vf) 1) / 64 =
        1 - (Real.cos t - Real.sin t) / 64 := by
      have hn := congrArg norm hsnd
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp2.le, Real.norm_of_nonneg hq2_pos.le,
        norm_swarmAngleShift2D, norm_neg, hφ''n, norm_swarmDiskShift2D, norm_neg,
        mem_sphere_zero_iff_norm.mp p.2, mul_one, mul_one] at hn
      exact hn
    have hvn0_eq : (normalStripMap α ρ vf) 0 = -Real.cos t := by linarith
    have hvn1_eq : (normalStripMap α ρ vf) 1 = -Real.sin t := by linarith
    have ht_eq : t = -β := by
      have hsin_eq : Real.sin β = Real.sin (-t) := by rw [Real.sin_neg]; exact hvn1_eq
      have hpi := Real.pi_gt_three
      have hinj := Real.strictMonoOn_sin.injOn
        ⟨by linarith [(abs_lt.mp hβ_abs).1], by linarith [(abs_lt.mp hβ_abs).2]⟩
        ⟨by linarith [(abs_le.mp ht_abs).2], by linarith [(abs_le.mp ht_abs).1]⟩ hsin_eq
      linarith
    have hv0_eq : v 0 = -(stripDeriv (v 1))⁻¹ := by
      change vf 0 * Real.cos β * stripDeriv (vf 1) = -Real.cos t at hvn0_eq
      rw [hvf0, hsd_eq, ht_eq, Real.cos_neg] at hvn0_eq
      have hmul : v 0 * stripDeriv (v 1) = -1 := by nlinarith
      rw [eq_neg_iff_add_eq_zero]
      have hne : stripDeriv (v 1) ≠ 0 := by linarith [hsd_b.1]
      field_simp [hne]; linarith
    have hvf0_le : vf 0 ≤ -(1 / 2 : ℝ) := by
      rw [hvf0, hv0_eq]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hle2 : stripDeriv (v 1) ≤ 2 := hsd_b.2.trans hsq2
      have h12 : (1 / 2 : ℝ) ≤ (stripDeriv (v 1))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hsd_b.1) hle2
      linarith
    have hdir : swarmAngleShift2D (-swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ.1)) =
        swarmAngleShift2D (rotAngle2D s torusBaseE0) := by
      rw [swarmAngleShift2D_rotBase]
      have hfst' : (1 - (Real.cos t + Real.sin t) / 64) •
          swarmAngleShift2D (-swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ.1)) =
          (1 - (Real.cos t + Real.sin t) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0 := by
        rw [hnf] at hfst; exact hfst
      exact smul_right_injective (Euc 2) hq1_pos.ne' hfst'
    have hdir' := r2b_swarmAngleShift2D_injOn_sphere (by rw [norm_neg]; exact hθ''n)
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) hdir
    rw [r2b_thetaPinchScale_eq_rho hvf0_le] at hdir'
    refine ⟨s, by rw [ht_eq, neg_sq] at hst_sq; exact hst_sq, ?_, hv0_eq⟩
    have := congrArg Neg.neg hdir'
    rw [neg_neg] at this; rw [this]
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
  · rintro ⟨s, hsb, hθs, hv0_eq⟩
    have hvf0_le : vf 0 ≤ -(1 / 2 : ℝ) := by
      rw [hvf0, hv0_eq]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h12 : (1 / 2 : ℝ) ≤ (stripDeriv (v 1))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hsd_b.1) (hsd_b.2.trans hsq2)
      linarith
    set φ'' := swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ.1)
    let wB : Euc 2 := WithLp.toLp 2 ![8 * s, -(8 * β)]
    have hwB_mem : wB ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖wB‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : wB 0 = 8 * s := rfl
        have h1 : wB 1 = -(8 * β) := rfl
        rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have hsb' : s ^ 2 + β ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := hsb
        nlinarith [hsb']
      nlinarith [hsq, norm_nonneg wB]
    let p : attachingRegion :=
      ⟨(⟨φ'', mem_closedBall_zero_iff.mpr hφ''n.le⟩, ⟨wB, hwB_mem⟩), mem_sphere_zero_iff_norm.mpr hφ''n⟩
    refine ⟨p, ?_⟩
    rw [happ]
    have hvn0 : (normalStripMap α ρ vf) 0 = -Real.cos (-β) := by
      change vf 0 * Real.cos β * stripDeriv (vf 1) = -Real.cos (-β)
      rw [hvf0, hv0_eq, hsd_eq, Real.cos_neg]
      have hne : stripDeriv (v 1) ≠ 0 := by linarith [hsd_b.1]
      field_simp [hne]
    have hvn1 : (normalStripMap α ρ vf) 1 = -Real.sin (-β) := by
      change Real.sin β = -Real.sin (-β); rw [Real.sin_neg, neg_neg]
    have hmf : swarmModelMeridianB.framing p.1 =
        euc2ProdToEuc4
          ((1 - (Real.cos (-β) + Real.sin (-β)) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0,
           (1 - (Real.cos (-β) - Real.sin (-β)) / 64) • swarmAngleShift2D (-φ'')) := by
      change swarmMeridianBExt (handleToEuc4 p.1) = _
      unfold swarmMeridianBExt
      have hw0 : (euc4SndCLM (handleToEuc4 p.1)) 0 / 8 = s := by
        simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p, wB]
      have hw1 : (euc4SndCLM (handleToEuc4 p.1)) 1 / 8 = -β := by
        simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p, wB]; ring
      have hu : euc4FstCLM (handleToEuc4 p.1) = φ'' := by
        simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p]
      dsimp only; rw [hw0, hw1, hu, swarmDiskShift2D_on_sphere (by rw [norm_neg]; exact hφ''n)]
    rw [hmf, r2b_thetaPinchScale_eq_rho hvf0_le, hθs, hneg_anti, swarmAngleShift2D_rotBase, hvn0, hvn1]
    refine congrArg euc2ProdToEuc4 (Prod.ext ?_ ?_)
    · congr 1; ring
    · congr 1; ring

/-- Forward implication for `swarmModelMeridianA` attaching region: hitting `b_A_model` forces
`φ'' = rotAngle2D s torusAntiE0` with `|s| ≤ 1 / 8`. -/
lemma r2b_swarmParTorusMap_mem_meridianA_imp (sgnV1 : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4)
    {p : attachingRegion}
    (hp : swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v) = swarmModelMeridianA.framing p.1) :
    ∃ s : ℝ, |s| ≤ 1 / 8 ∧
      swarmNarrowPinchMap (phiPinchScale ρ (swarmParFlipV1 sgnV1 v))
        (swarmPuncDiskDiffeo2D.toEquiv φ.1) = rotAngle2D s torusAntiE0 := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  obtain ⟨happ, _, hp2, _, hφ''n⟩ :=
    r2b_swarmParTorusMap_apply_open sgnV1 hα16 hρ0 hρ32
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  rw [happ] at hp
  set s := (p.1.2 : Euc 2) 0 / 8
  set t := (p.1.2 : Euc 2) 1 / 8
  have hs_abs : |s| ≤ 1 / 8 := by
    have hw := mem_closedBall_zero_iff.mp p.1.2.2
    have h0 : |(p.1.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans hw
    dsimp only [s]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hq2_pos : 0 < 1 + (Real.cos t - Real.sin t) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one t)).1, (abs_le.mp (Real.abs_sin_le_one t)).2]
  have hms : euc4SndCLM (swarmModelMeridianA.framing p.1) =
      (1 + (Real.cos t - Real.sin t) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0 := by
    change euc4SndCLM (swarmMeridianAExt (handleToEuc4 p.1)) = _
    unfold swarmMeridianAExt
    simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, s, t]
  have hsnd : (1 + ((normalStripMap α ρ (swarmParFlipV1 sgnV1 v)) 0 -
        (normalStripMap α ρ (swarmParFlipV1 sgnV1 v)) 1) / 64) •
      swarmAngleShift2D (-swarmNarrowPinchMap (phiPinchScale ρ (swarmParFlipV1 sgnV1 v))
        (swarmPuncDiskDiffeo2D.toEquiv φ.1)) =
      (1 + (Real.cos t - Real.sin t) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0 := by
    have h0 := congrArg euc4SndCLM hp
    rw [hms] at h0
    simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
  have hns : 1 + ((normalStripMap α ρ (swarmParFlipV1 sgnV1 v)) 0 -
      (normalStripMap α ρ (swarmParFlipV1 sgnV1 v)) 1) / 64 = 1 + (Real.cos t - Real.sin t) / 64 := by
    have hn := congrArg norm hsnd
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hp2.le, Real.norm_of_nonneg hq2_pos.le,
      norm_swarmAngleShift2D, norm_neg, hφ''n, norm_rotAngle2D, norm_torusBaseE0, mul_one, mul_one] at hn
    exact hn
  have hsnd' : (1 + (Real.cos t - Real.sin t) / 64) •
      swarmAngleShift2D (-swarmNarrowPinchMap (phiPinchScale ρ (swarmParFlipV1 sgnV1 v))
        (swarmPuncDiskDiffeo2D.toEquiv φ.1)) =
      (1 + (Real.cos t - Real.sin t) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0 := by
    rw [hns] at hsnd; exact hsnd
  have hdir := smul_right_injective (Euc 2) hq2_pos.ne' hsnd'
  rw [← swarmAngleShift2D_rotBase] at hdir
  have hdir' := r2b_swarmAngleShift2D_injOn_sphere (by rw [norm_neg]; exact hφ''n)
    (by rw [norm_rotAngle2D, norm_torusBaseE0]) hdir
  refine ⟨s, hs_abs, ?_⟩
  have := congrArg Neg.neg hdir'
  rw [neg_neg] at this; rw [this]
  ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0]

/-- **Uniform Wide Corridor (`δ_x = 2 / 5`, independent of `ε ∈ (0, 1/8]`)**:
For EVERY `0 < ε ≤ 1 / 8`, `|α| ≤ 1 / 16`, `0 < ρ ≤ 1 / 32`, `θ φ : BoundaryS1`, and EVERY
`v : Euc 2` with `‖v‖ = 1 + ε` and `|v 1| ≤ 1 / 2`, `cliffR0 ^ 2 < cliffRhoSq (swarmParTorusMap ...)`
and `swarmParTorusMap ... ∈ ball 0 2`! -/
theorem r2b_swarmParTorusMap_wide_corridor_cliffRhoSq_gt (sgnV1 : Bool) {α ρ ε : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hvn : ‖v‖ = 1 + ε) (hv1_half : |v 1| ≤ 1 / 2) :
    cliffR0 ^ 2 < cliffRhoSq (swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v)) ∧
    swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v) ∈ Metric.ball (0 : Euc4) 2 := by
  have hv0_lt : |v 0| < 5 / 4 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_eq hvn).trans_lt (by linarith)
  have hv1_lt : |v 1| < 5 / 4 := hv1_half.trans_lt (by norm_num)
  obtain ⟨hrho, hball⟩ := v0_cliffRhoSq_swarmParTorusMap sgnV1 hα hρ0 hρ
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0_lt hv1_lt
  refine ⟨?_, hball⟩
  rw [hrho]
  set vf := swarmParFlipV1 sgnV1 v
  have hvf0 : vf 0 = v 0 := swarmParFlipV1_apply0 sgnV1 v
  have hvf1_abs : |vf 1| ≤ 1 / 2 := by
    dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs
    · rwa [abs_neg]
    · exact hv1_half
  have hvf1_sq : (vf 1) ^ 2 = (v 1) ^ 2 := by
    dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> simp
  have hvsq : (v 0) ^ 2 + (v 1) ^ 2 = (1 + ε) ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two, hvn] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hden_pos : 0 < 1 - (v 1) ^ 2 := by
    have : (v 1) ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
    linarith
  have hsd_sq : (stripDeriv (vf 1)) ^ 2 = (1 - (v 1) ^ 2)⁻¹ := by
    rw [stripDeriv_eq_arcsin_deriv hvf1_abs, inv_pow, hvf1_sq, Real.sq_sqrt hden_pos.le]
  have hfac_gt : (1 : ℝ) < (v 0) ^ 2 * (stripDeriv (vf 1)) ^ 2 := by
    rw [hsd_sq, lt_mul_inv_iff₀ hden_pos]; nlinarith [sq_nonneg ε]
  have hβ_abs : |α + ρ * stripAngle (vf 1)| < 1 / 4 :=
    normalStripMap_angle_bound hα hρ0 hρ (by linarith)
  have hcos_pos : 0 < Real.cos (α + ρ * stripAngle (vf 1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hβ_abs).1, Real.pi_gt_three],
      by linarith [(abs_lt.mp hβ_abs).2, Real.pi_gt_three]⟩
  have hnsq_gt : (1 : ℝ) < ‖normalStripMap α ρ vf‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [normalStripMap, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, hvf0]
    set c := Real.cos (α + ρ * stripAngle (vf 1))
    set s := Real.sin (α + ρ * stripAngle (vf 1))
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hmul : (v 0 * c * stripDeriv (vf 1)) ^ 2 = ((v 0) ^ 2 * (stripDeriv (vf 1)) ^ 2) * c ^ 2 := by ring
    rw [hmul]; nlinarith [sq_pos_of_pos hcos_pos]
  have hr0_pos : (0 : ℝ) < cliffR0 ^ 2 := by
    unfold cliffR0; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  nlinarith

/-- Corollary at explicit `v = ±(1 + ε) • r2bUnitCircle x` for `|x| ≤ 2 / 5 ∨ x = Real.pi`! -/
theorem r2b_stage2_parTorus_wide_corridor_of_extClear
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (hA hB) (hkind_eq : S1.kind k j = .parallelTorus l sgn α ρ_par hα hρ0 hρ hA hB) :
    ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ ε : ℝ, 0 < ε → ε < min ε_ext (1 / 8) →
        ∀ (θ φ : BoundaryS1),
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
          ∀ (flipSign : Bool) (x : ℝ), (|x| ≤ 2 / 5 ∨ x = Real.pi) →
            (S1.t k).torusMap j (torusThickMap θ.1 φ.1
              ((1 + ε) • (if flipSign then -(r2bUnitCircle x : Euc 2) else (r2bUnitCircle x : Euc 2)))) ∉
              v0AllCapBdy Qv := by
  have hk := hExt k j; rw [hkind_eq] at hk
  obtain ⟨ε_ext, hε0, hEq⟩ := hk
  refine ⟨ε_ext, hε0, fun ε hεpos hεlt θ φ hQ flipSign x hx => ?_⟩
  set v : Euc 2 := (1 + ε) • (if flipSign then -(r2bUnitCircle x : Euc 2) else (r2bUnitCircle x : Euc 2))
  have hvn : ‖v‖ = 1 + ε := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    cases flipSign
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_eq_one_of_boundaryS1, mul_one]
    · simp only [↓reduceIte, norm_neg, norm_eq_one_of_boundaryS1, mul_one]
  have hv_lt : ‖v‖ < 1 + ε_ext := by rw [hvn]; linarith [hεlt.trans_le (min_le_left _ _)]
  have hε8 : ε ≤ 1 / 8 := (hεlt.trans_le (min_le_right _ _)).le
  have hv1_half : |v 1| ≤ 1 / 2 := by
    have h1 : |v 1| = (1 + ε) * |Real.sin x| := by
      dsimp only [v]; cases flipSign
      · simp only [Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
        simp [r2bUnitCircle, rotAngle2D_torusBaseE0]
      · simp only [↓reduceIte, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, mul_neg, abs_neg,
          abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
        simp [r2bUnitCircle, rotAngle2D_torusBaseE0]
    rw [h1]
    rcases hx with hxle | rfl
    · have hs : |Real.sin x| ≤ 2 / 5 := Real.abs_sin_le_abs.trans hxle
      nlinarith
    · simp
  rw [(hEq θ φ v hQ hv_lt).2]
  obtain ⟨hgt, hball⟩ := r2b_swarmParTorusMap_wide_corridor_cliffRhoSq_gt sgn hα hρ0 hρ hεpos hε8 θ φ hvn hv1_half
  rintro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨m, hm⟩
  exact v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne Qv hLift hCorner_pw l hball hgt.ne' m hm

/-- **Manifold-Level Lower-Quadrant `b_B` Avoidance**:
For any `.parallelTorus l` chart satisfying `hExt`, on `θ = rotAngle2D t torusBaseE0` (`t ∈ [-π/2, 0]`)
with `Q(θ, φ) > (7/16)^2` and `|v 0|, |v 1| < 5/4`, `torusMap (torusThickMap θ φ v) ∉ v6StepDKbB Qv`! -/
theorem r2b_parTorus_neg_quad_disj_v6KbB
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    {t : ℝ} (ht_lo : -Real.pi / 2 ≤ t) (ht_hi : t ≤ 0)
    (φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    (Qv.Q.cornerChart l).chart.scaledEmbed
      (swarmParTorusMap sgn α ρ (torusThickMap (rotAngle2D t torusBaseE0) φ.1 v)) ∉ v6StepDKbB Qv := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  let θ : BoundaryS1 := ⟨rotAngle2D t torusBaseE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
  have hball := (v0_cliffRhoSq_swarmParTorusMap sgn hα16 hρ0 hρ32
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1).2
  have hz4 : swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
  rintro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨m, p, hp⟩
  have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map p =
      (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
    rw [hLift.basisB_map_eq m p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
  have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
  by_cases hml : m = l
  · subst hml
    have hEq := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      hz4 hp4 (hp.symm.trans hp_eq)
    obtain ⟨s, hsb, hθs, _⟩ :=
      (r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα200 hρ0 hρ8 θ φ hv0 hv1).mp ⟨p, hEq⟩
    have hs_le : |s| ≤ 1258 / 10000 := by
      have : s ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (α + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]
      have h1 : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq this (by norm_num)
      linarith
    exact r2b_parTorus_theta_not_in_wall_of_neg_quad hρ0 (by linarith) ht_lo ht_hi hs_le hθs
  · have h1 := (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hz4, rfl⟩
    have h2 : (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)) ∈
        (Qv.Q.cornerChart m).chart.imgBall := by
      rw [← hp, hp_eq]
      exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hp4, rfl⟩
    exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hml)) h1 h2

/-- **9-Line Injectivity Miracle (`r2b_parTorus_innerQ_disj_all_capBdy`)**:
Under `SwarmOblig2BStage1KindClear S1`, `V0Stage1ExtClear S1`, and `hCorner_pw` (ZERO extra interface
fields!), for EVERY `.parallelTorus` Stage-1 torus `(S1.t k).torusMap j`, the entire compact inner
region `Q(θ, φ) ≤ (7 / 16)^2` (`U_neck ∪ U_mid`) is **100% disjoint from `v0AllCapBdy Qv`**
(`⋃ m, b_A m ∪ b_B m`)! -/
theorem r2b_parTorus_innerQ_disj_all_capBdy
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    Disjoint
      ((S1.t k).torusMap j ''
        ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
          ({q : BoundaryS1 × BoundaryS1 |
              q ∈ torusPunctured2D ∧
              ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2} ×ˢ
            Set.univ)))
      (v0AllCapBdy Qv) := by
  have hk_kind := hKind k j
  have hk_ext := hExt k j
  cases hk : S1.kind k j with
  | localFill =>
    rw [hk] at hk_kind
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, _⟩, _⟩, rfl⟩, rfl⟩ hmem
    have hy : (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
        (S1.t k).torusMap j '' modelPuncturedTorus4D :=
      ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩
    rcases Set.mem_iUnion.mp hmem with ⟨m, ⟨p, hp⟩ | ⟨p, hp⟩⟩
    · exact Set.disjoint_left.mp hk_kind.2 hy
        (Or.inr (Set.mem_iUnion₂.mpr ⟨m, extra05_capAIdx Qv m, p.1,
          (Qv.capSmooth m (extra05_capAIdx Qv m)).disc.agrees_boundary p ▸ hp⟩))
    · exact Set.disjoint_left.mp hk_kind.2 hy
        (Or.inr (Set.mem_iUnion₂.mpr ⟨m, extra05_capBIdx Qv m, p.1,
          (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary p ▸ hp⟩))
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hk_kind hk_ext
    obtain ⟨hα0, hα200, hρ8, ⟨K_n, _, hsub, hKn_disj⟩, _⟩ := hk_kind
    obtain ⟨ε_ext, hε0, hExt_eq⟩ := hk_ext
    rw [Set.disjoint_left]
    rintro y ⟨z, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hQle⟩, _⟩, rfl⟩, rfl⟩ hmem
    have hz_mod : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩
    have hy_in := hsub ⟨_, hz_mod, rfl⟩
    rcases hy_in with hKn | ⟨w, ⟨θw, φw, vw, hθw, hφw, hvw, rfl⟩, hw_eq⟩
    · rcases Set.mem_iUnion.mp hmem with ⟨m, ⟨p, hp⟩ | ⟨p, hp⟩⟩
      · exact Set.disjoint_left.mp hKn_disj hKn
          (Or.inr (Set.mem_iUnion₂.mpr ⟨m, extra05_capAIdx Qv m, p.1,
            (Qv.capSmooth m (extra05_capAIdx Qv m)).disc.agrees_boundary p ▸ hp⟩))
      · exact Set.disjoint_left.mp hKn_disj hKn
          (Or.inr (Set.mem_iUnion₂.mpr ⟨m, extra05_capBIdx Qv m, p.1,
            (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary p ▸ hp⟩))
    · let θw' : BoundaryS1 := ⟨θw, mem_sphere_zero_iff_norm.mpr hθw⟩
      let φw' : BoundaryS1 := ⟨φw, mem_sphere_zero_iff_norm.mpr hφw⟩
      have hvw0 : |vw 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vw 0).trans hvw).trans_lt (by norm_num)
      have hvw1 : |vw 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vw 1).trans hvw).trans_lt (by norm_num)
      have hball := (v0_cliffRhoSq_swarmParTorusMap sgn hα hρ0 hρ hθw hφw hvw0 hvw1).2
      have hw4 : swarmParTorusMap sgn α ρ (torusThickMap θw φw vw) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
      have hQw_gt : (7 / 16 : ℝ) ^ 2 < ‖θw - torusBaseE0‖ ^ 2 + ‖φw - torusBaseE0‖ ^ 2 := by
        rw [← hw_eq] at hmem
        rcases Set.mem_iUnion.mp hmem with ⟨m, ⟨p, hp⟩ | ⟨p, hp⟩⟩
        · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map p =
              (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianA.framing p.1) := by
            rw [hLift.basisA_map_eq m p]; exact congrArg _ (swarmModelMeridianA.agrees_boundary p).symm
          have hp4 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩))
          by_cases hml : m = l
          · subst hml
            have hEq := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
              hw4 hp4 (hp.symm.trans hp_eq)
            obtain ⟨s, hs, hφs⟩ :=
              r2b_swarmParTorusMap_mem_meridianA_imp sgn hα0 hα200 hρ0 hρ8 θw' φw' hvw0 hvw1 hEq
            have hlam := phiPinchScale_bounds hρ0 (by linarith) (swarmParFlipV1 sgn vw)
            have hφ_gt : (7 / 16 : ℝ) < ‖φw - torusBaseE0‖ := by
              by_contra hle; push Not at hle
              exact r2b_parTorus_theta_not_in_wall_of_near_e0 (lt_of_lt_of_le hρ0 hlam.1) hlam.2
                (θ := φw') hle (hs.trans (by norm_num)) hφs
            nlinarith [sq_nonneg ‖θw - torusBaseE0‖, norm_nonneg (φw - torusBaseE0)]
          · exfalso
            have h1 := (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hw4, rfl⟩
            have h2 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hp4, rfl⟩
            rw [← hp_eq, hp] at h2
            exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hml)) h1 h2
        · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map p =
              (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
            rw [hLift.basisB_map_eq m p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
          have hp4 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
          by_cases hml : m = l
          · subst hml
            have hEq := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
              hw4 hp4 (hp.symm.trans hp_eq)
            obtain ⟨s, hsb, hθs, _⟩ :=
              (r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα200 hρ0 hρ8 θw' φw' hvw0 hvw1).mp ⟨p, hEq⟩
            have hs : |s| ≤ 1 / 8 :=
              abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (α + ρ * stripAngle ((swarmParFlipV1 sgn vw) 1))]) (by norm_num)
            have hθ_gt : (7 / 16 : ℝ) < ‖θw - torusBaseE0‖ := by
              by_contra hle; push Not at hle
              exact r2b_parTorus_theta_not_in_wall_of_near_e0 hρ0 (by linarith)
                (θ := θw') hle (hs.trans (by norm_num)) hθs
            nlinarith [sq_nonneg ‖φw - torusBaseE0‖, norm_nonneg (θw - torusBaseE0)]
          · exfalso
            have h1 := (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hw4, rfl⟩
            have h2 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hp4, rfl⟩
            rw [← hp_eq, hp] at h2
            exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hml)) h1 h2
      have hw_mod : torusThickMap θw φw vw ∈ modelPuncturedTorus4D :=
        ⟨((θw', φw'), ⟨vw, mem_closedBall_zero_iff.mpr hvw⟩),
          ⟨show (1 / 16 : ℝ) ≤ _ by linarith, trivial⟩, rfl⟩
      have hw_tor := (hExt_eq θw' φw' vw hQw_gt (by linarith)).2
      have hzw := (S1.t k).htor_inj j hw_mod hz_mod (hw_tor.trans hw_eq)
      have hv_lt2 : |v.1 0| < 2 ∧ |v.1 1| < 2 :=
        ⟨((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (mem_closedBall_zero_iff.mp v.2)).trans_lt (by norm_num),
         ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)).trans_lt (by norm_num)⟩
      obtain ⟨a1, a2, _, _⟩ := torusThickInv_leftInverse_open hθw hφw
        (hvw0.trans (by norm_num)) (hvw1.trans (by norm_num))
      obtain ⟨b1, b2, _, _⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv_lt2.1 hv_lt2.2
      have hθeq : θw = θ.1 := by rw [← a1, hzw, b1]
      have hφeq : φw = φ.1 := by rw [← a2, hzw, b2]
      rw [hθeq, hφeq] at hQw_gt; linarith

end ExactWallAndWideCorridor

#print axioms r2b_circlePinchBumpMass_eq
#print axioms r2b_circlePinchChiMass_bounds
#print axioms r2b_swarmNarrowPinchAngle_quarter_gt
#print axioms r2b_parTorus_theta_not_in_wall_of_neg_quad
#print axioms r2b_parTorus_theta_not_in_wall_of_near_e0
#print axioms r2b_swarmParTorusMap_mem_meridianB_iff
#print axioms r2b_swarmParTorusMap_wide_corridor_cliffRhoSq_gt
#print axioms r2b_stage2_parTorus_wide_corridor_of_extClear
#print axioms r2b_parTorus_neg_quad_disj_v6KbB
#print axioms r2b_parTorus_innerQ_disj_all_capBdy

end Poincare4DModern.Core
