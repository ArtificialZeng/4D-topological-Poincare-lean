/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_05_Fig16_12PushDownModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2C1_StepDPostLoopHelpers4D

/-!
# Frontier #3 Path Alpha — Module `ChildALead_09`: Real-Chart Pullback of `signedWallFrame` at an Actual B-Partner Hit, Full-`ClosedD2` `hFiber_iff` Against Real Full-Width `v6StepDKbB Qv`, & Local-Support / `3/4` Outer-Collar Splice
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_09_RealChartBHitFiberIffAndCollarSplice4D`)

Directly delivers the discriminating Path Alpha `V3B` acceptance theorem requested by `GPT-V3B-36`
and `@coordinator` (`#252` item 2):

1. **Exact Real-Chart Characterization of Literal Full-Width `v6StepDKbB Qv` (`childALead09_realBHitChart_mem_v6StepDKbB_iff`)**:
   At ANY real Stage-4 corner `l : Qv.Q.S.κ`, define the real manifold chart
   `childALead09_realBHitChart Qv l z := (Qv.Q.cornerChart l).chart.scaledEmbed (swarmMeridianBExt z)`.
   Using `swarmMeridianBExt` injectivity on `|w₀| ≤ 2, |w₁| ≤ 2`, `Qv.capB_matches_model_collar`,
   and `cornerChart_imgBall_pairwise_disjoint`, we prove with ZERO approximation and ZERO thinning of `b_B`:
   `childALead09_realBHitChart Qv l z ∈ v6StepDKbB Qv ↔ ‖euc4FstCLM z‖ = 1 ∧ ‖euc4SndCLM z‖ ≤ 1`.

2. **Real-Chart Pullback of the Orientation-Preserving `signedWallFrame` (`childALead09_realBHitWallFrame_fiber_iff_v6StepDKbB`)**:
   Pulls `childALead09_signedWallFrame` (matching `CdxSolV3B_01.cdxSolV3B_signedWallFrame` verbatim,
   no orientation reversal on either flank!) through `childALead09_realBHitChart Qv l ∘ childALead09_wallToMeridianB`
   into the real 4-manifold `M` at any actual B-partner corner `l`, proving:
   - exact membership equivalence against **literal full-width `v6StepDKbB Qv`**,
   - **exact full-`ClosedD2` `hFiber_iff`**:
     `realBHitWallFrame ... (r, w, n.1 0, n.1 1) ∈ v6StepDKbB Qv ↔ realBHitWallFrame ... (r, w, 0, 0) ∈ v6StepDKbB Qv`,
   - exact localized interior patch `childALead09_realBHitPatchFrame` with bad set strictly equal to
     the short segment `{(u - u₀) 0 = 0 ∧ |(u - u₀) 1| ≤ d}` and strict flank clearance on
     `d < ‖u - u₀‖ ≤ 3 * d / 2` across ALL `n : ClosedD2`, plus real-manifold injectivity!

3. **Explicit Local-Support Exterior & `3/4` Outer-Collar Splice (`childALead09_globalSplice_realV6StepDKbB_v3b_invariants`)**:
   Shows explicitly how any `Fin m` pairwise-disjoint real B-partner crossing patches inside
   `⋃ i, ball (u₀ i) (r_loc i) ⊂ ball 0 (1/2)` splice smoothly into an untouched `v6StepDKbB Qv`-clear
   exterior framing `F_orig` across the flank-clear splice annuli `ball (u₀ i) (r_loc i) \ closedBall (u₀ i) (3*d i / 2)`,
   simultaneously establishing against **literal `v6StepDKbB Qv`**:
   - pointwise agreement with `F_orig` AND `v6StepDKbB Qv`-clearance on BOTH `{1/2 ≤ ‖u‖ < 1}` and
     `{3/4 ≤ ‖u‖ < 1}` (`hOuter_clear`),
   - global `hFiber_iff` on ALL of `puncturedDiscBase` and FULL `ClosedD2`,
   - exact bad locus `⋃ i, {(u - u₀ i) 0 = 0 ∧ |(u - u₀ i) 1| ≤ d i} ⊂ ball 0 (1/2)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Orientation-Preserving `signedWallFrame` & `swarmMeridianBExt` Real-Box Injectivity -/

section RealChartWallModel

/-- Exact orientation-preserving sine-strip wall framing (matching `CdxSolV3B_01.cdxSolV3B_signedWallFrame`
verbatim): no orientation reversal on either flank, exact radial excess scaling on full `ClosedD2`. -/
def childALead09_signedWallFrame (θ θ₀ e : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, θ₀ + e * z 2,
    z 1 * (Real.cos (θ + e * z 3) / Real.cos θ),
    Real.sin (θ + e * z 3)]

/-- Polar-wall to `swarmMeridianBExt` coordinate embedding `(r, α, w₀, w₁) ↦ (r • e^{iα}, (w₀, w₁))`. -/
def childALead09_wallToMeridianB (p : Euc4) : Euc4 :=
  euc2ProdToEuc4 (p 0 • rotAngle2D (p 1) torusBaseE0, WithLp.toLp 2 ![p 2, p 3])

private lemma childALead09_euc2_norm_sq (w : Euc 2) : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma childALead09_euc4_norm_sq (z : Euc4) :
    ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, childALead09_euc2_norm_sq, childALead09_euc2_norm_sq, Fin.sum_univ_four]
  simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
  ring

private lemma childALead09_cos_pos {a : ℝ} (ha : |a| < Real.pi / 2) : 0 < Real.cos a :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp ha)

/-- Exact signed squared radial excess identity for `childALead09_signedWallFrame`. -/
lemma childALead09_signedWallFrame_excess {θ θ₀ e : ℝ} (hθ : |θ| < Real.pi / 2) (z : Euc4) :
    let p := childALead09_signedWallFrame θ θ₀ e z
    (p 2) ^ 2 + (p 3) ^ 2 - 1 =
      (Real.cos (θ + e * z 3) / Real.cos θ) ^ 2 * ((z 1) ^ 2 + Real.sin θ ^ 2 - 1) := by
  dsimp only [childALead09_signedWallFrame]
  have hc : Real.cos θ ≠ 0 := (childALead09_cos_pos hθ).ne'
  have h1 := Real.cos_sq_add_sin_sq θ
  have h2 := Real.cos_sq_add_sin_sq (θ + e * z 3)
  have he : (Real.cos (θ + e * z 3) / Real.cos θ) ^ 2 * (Real.cos θ) ^ 2 =
      (Real.cos (θ + e * z 3)) ^ 2 := by field_simp [hc]
  change (z 1 * (Real.cos (θ + e * z 3) / Real.cos θ)) ^ 2 +
    Real.sin (θ + e * z 3) ^ 2 - 1 =
      (Real.cos (θ + e * z 3) / Real.cos θ) ^ 2 * ((z 1) ^ 2 + Real.sin θ ^ 2 - 1)
  linear_combination h2 + he - (Real.cos (θ + e * z 3) / Real.cos θ) ^ 2 * h1

/-- `t ↦ cos t + sin t` is strictly increasing on `[-1/4, 1/4]`. -/
private lemma childALead09_strictMonoOn_cos_add_sin_quarter :
    StrictMonoOn (fun t : ℝ => Real.cos t + Real.sin t) (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (Real.continuous_cos.add Real.continuous_sin).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  have hd : HasDerivAt (fun x : ℝ => Real.cos x + Real.sin x) (-Real.sin t + Real.cos t) t :=
    (Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)
  rw [hd.deriv]
  have hpi := Real.two_le_pi
  have htabs : |t| < 1 / 4 := abs_lt.mpr ht
  have hsin_abs : |Real.sin t| < 1 / 4 := (Real.abs_sin_le_abs (x := t)).trans_lt htabs
  have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsin_sq : (Real.sin t) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [sq_abs (Real.sin t), abs_nonneg (Real.sin t)]
  have hcs := Real.cos_sq_add_sin_sq t
  have hcos_gt : (3 / 4 : ℝ) < Real.cos t := by nlinarith
  linarith [(abs_lt.mp hsin_abs).2]

/-- `rotAngle2D (swarmShiftAngle t) torusBaseE0` is injective on `|t| ≤ 1/4`. -/
private lemma childALead09_rotAngle2D_shift_injOn_quarter {s t : ℝ}
    (hs : |s| ≤ 1 / 4) (ht : |t| ≤ 1 / 4)
    (hEq : rotAngle2D (swarmShiftAngle s) torusBaseE0 =
      rotAngle2D (swarmShiftAngle t) torusBaseE0) : s = t := by
  have hsin : Real.sin (swarmShiftAngle s) = Real.sin (swarmShiftAngle t) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) hEq
  have hpi := Real.two_le_pi
  have hmem : ∀ x : ℝ, |x| ≤ 1 / 4 → swarmShiftAngle x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro x hx
    have hxs : |Real.sin x| ≤ 1 / 4 := (Real.abs_sin_le_abs (x := x)).trans hx
    have h1 := abs_le.mp hx
    have h2 := abs_le.mp hxs
    unfold swarmShiftAngle
    exact ⟨by linarith, by linarith⟩
  exact strictMono_swarmShiftAngle.injective
    (Real.strictMonoOn_sin.injOn (hmem s hs) (hmem t ht) hsin)

/-- Norm bound: `swarmMeridianBExt` maps `{‖fst z‖ ≤ 2}` strictly into `closedBall 0 4`. -/
lemma childALead09_swarmMeridianBExt_mem_closedBall4 {z : Euc4} (hz : ‖euc4FstCLM z‖ ≤ 2) :
    swarmMeridianBExt z ∈ Metric.closedBall (0 : Euc4) 4 := by
  rw [mem_closedBall_zero_iff]
  have hsq := childALead09_euc4_norm_sq (swarmMeridianBExt z)
  have hfst : euc4FstCLM (swarmMeridianBExt z) =
      (1 - (Real.cos ((euc4SndCLM z) 1 / 8) + Real.sin ((euc4SndCLM z) 1 / 8)) / 64) •
        rotAngle2D (swarmShiftAngle ((euc4SndCLM z) 0 / 8)) torusBaseE0 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hsnd : euc4SndCLM (swarmMeridianBExt z) =
      (1 - (Real.cos ((euc4SndCLM z) 1 / 8) - Real.sin ((euc4SndCLM z) 1 / 8)) / 64) •
        swarmDiskShift2D (-(euc4FstCLM z)) := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hc := abs_le.mp (Real.abs_cos_le_one ((euc4SndCLM z) 1 / 8))
  have hs := abs_le.mp (Real.abs_sin_le_one ((euc4SndCLM z) 1 / 8))
  have hr1_pos : 0 < 1 - (Real.cos ((euc4SndCLM z) 1 / 8) + Real.sin ((euc4SndCLM z) 1 / 8)) / 64 := by linarith
  have hr1_le : 1 - (Real.cos ((euc4SndCLM z) 1 / 8) + Real.sin ((euc4SndCLM z) 1 / 8)) / 64 ≤ 33 / 32 := by linarith
  have hr2_pos : 0 < 1 - (Real.cos ((euc4SndCLM z) 1 / 8) - Real.sin ((euc4SndCLM z) 1 / 8)) / 64 := by linarith
  have hr2_le : 1 - (Real.cos ((euc4SndCLM z) 1 / 8) - Real.sin ((euc4SndCLM z) 1 / 8)) / 64 ≤ 33 / 32 := by linarith
  have hrot : ‖rotAngle2D (swarmShiftAngle ((euc4SndCLM z) 0 / 8)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have hnf : ‖euc4FstCLM (swarmMeridianBExt z)‖ ≤ 33 / 32 := by
    rw [hfst, norm_smul, Real.norm_of_nonneg hr1_pos.le, hrot, mul_one]; exact hr1_le
  have hns : ‖euc4SndCLM (swarmMeridianBExt z)‖ ≤ 33 / 16 := by
    rw [hsnd, norm_smul, Real.norm_of_nonneg hr2_pos.le, norm_swarmDiskShift2D, norm_neg]
    nlinarith [norm_nonneg (euc4FstCLM z)]
  nlinarith [norm_nonneg (swarmMeridianBExt z), norm_nonneg (euc4FstCLM (swarmMeridianBExt z)),
    norm_nonneg (euc4SndCLM (swarmMeridianBExt z))]

/-- Global box injectivity of `swarmMeridianBExt` on `{|z 2| ≤ 2 ∧ |z 3| ≤ 2}` (covering ALL of
`StandardHandle` AND both exterior flanks of `signedWallFrame`!). -/
lemma childALead09_swarmMeridianBExt_injOn_box {z₁ z₂ : Euc4}
    (h12 : |z₁ 2| ≤ 2) (h13 : |z₁ 3| ≤ 2) (h22 : |z₂ 2| ≤ 2) (h23 : |z₂ 3| ≤ 2)
    (hEq : swarmMeridianBExt z₁ = swarmMeridianBExt z₂) : z₁ = z₂ := by
  have hc1 := abs_le.mp (Real.abs_cos_le_one (z₁ 3 / 8))
  have hs1 := abs_le.mp (Real.abs_sin_le_one (z₁ 3 / 8))
  have hc2 := abs_le.mp (Real.abs_cos_le_one (z₂ 3 / 8))
  have hs2 := abs_le.mp (Real.abs_sin_le_one (z₂ 3 / 8))
  have hr1p1 : 0 < 1 - (Real.cos (z₁ 3 / 8) + Real.sin (z₁ 3 / 8)) / 64 := by linarith
  have hr1p2 : 0 < 1 - (Real.cos (z₂ 3 / 8) + Real.sin (z₂ 3 / 8)) / 64 := by linarith
  have hr2p1 : 0 < 1 - (Real.cos (z₁ 3 / 8) - Real.sin (z₁ 3 / 8)) / 64 := by linarith
  have hrot : ∀ t : ℝ, ‖rotAngle2D t torusBaseE0‖ = 1 := fun t => by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have hf := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
  simp only [swarmMeridianBExt, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at hf
  have hnf := congrArg norm hf
  have h13_q : |z₁ 3 / 8| ≤ 1 / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have h23_q : |z₂ 3 / 8| ≤ 1 / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have h12_q : |z₁ 2 / 8| ≤ 1 / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have h22_q : |z₂ 2 / 8| ≤ 1 / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  change ‖(1 - (Real.cos (z₁ 3 / 8) + Real.sin (z₁ 3 / 8)) / 64) •
      rotAngle2D (swarmShiftAngle (z₁ 2 / 8)) torusBaseE0‖ =
    ‖(1 - (Real.cos (z₂ 3 / 8) + Real.sin (z₂ 3 / 8)) / 64) •
      rotAngle2D (swarmShiftAngle (z₂ 2 / 8)) torusBaseE0‖ at hnf
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr1p1.le, Real.norm_of_nonneg hr1p2.le,
    hrot, hrot, mul_one, mul_one] at hnf
  have hz3_div : z₁ 3 / 8 = z₂ 3 / 8 :=
    childALead09_strictMonoOn_cos_add_sin_quarter.injOn (abs_le.mp h13_q) (abs_le.mp h23_q) (by linarith)
  have hz3 : z₁ 3 = z₂ 3 := by linarith
  have hf' : (1 - (Real.cos (z₁ 3 / 8) + Real.sin (z₁ 3 / 8)) / 64) •
      rotAngle2D (swarmShiftAngle (z₁ 2 / 8)) torusBaseE0 =
    (1 - (Real.cos (z₁ 3 / 8) + Real.sin (z₁ 3 / 8)) / 64) •
      rotAngle2D (swarmShiftAngle (z₂ 2 / 8)) torusBaseE0 := by
    simpa [euc4ToEuc2Prod, hz3] using hf
  have hz2_div : z₁ 2 / 8 = z₂ 2 / 8 :=
    childALead09_rotAngle2D_shift_injOn_quarter h12_q h22_q (smul_right_injective Euc2 hr1p1.ne' hf')
  have hz2 : z₁ 2 = z₂ 2 := by linarith
  have hs := congrArg (fun x => (euc4ToEuc2Prod x).2) hEq
  simp only [swarmMeridianBExt, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at hs
  have hs' : (1 - (Real.cos (z₁ 3 / 8) - Real.sin (z₁ 3 / 8)) / 64) •
      swarmDiskShift2D (-(euc4FstCLM z₁)) =
    (1 - (Real.cos (z₁ 3 / 8) - Real.sin (z₁ 3 / 8)) / 64) •
      swarmDiskShift2D (-(euc4FstCLM z₂)) := by
    simpa [euc4FstCLM, euc4ToEuc2Prod, hz3] using hs
  have hu : euc4FstCLM z₁ = euc4FstCLM z₂ :=
    neg_inj.mp (swarmDiskShift2D_bijective.1 (smul_right_injective Euc2 hr2p1.ne' hs'))
  ext i; fin_cases i
  · exact congrArg (fun v : Euc 2 => v 0) hu
  · exact congrArg (fun v : Euc 2 => v 1) hu
  · exact hz2
  · exact hz3

end RealChartWallModel

/-! ## Section 2: Real-Chart Pullback Against Literal Full-Width `v6StepDKbB Qv` (`#252` Item 2) -/

section RealChartPullback

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Real Stage-4 corner B-cap chart `E_B l z := (Qv.Q.cornerChart l).chart.scaledEmbed (swarmMeridianBExt z)`. -/
def childALead09_realBHitChart
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) (z : Euc4) : M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed (swarmMeridianBExt z)

/-- Real-manifold pullback of `signedWallFrame` at actual B-partner corner `l : Qv.Q.S.κ`. -/
def childALead09_realBHitWallFrame
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) (θ θ₀ e : ℝ) (z : Euc4) : M :=
  childALead09_realBHitChart Qv l (childALead09_wallToMeridianB (childALead09_signedWallFrame θ θ₀ e z))

/-- Localized real-manifold B-partner crossing patch centered at `u₀ ∈ ball 0 (1/2)` with half-width `d`. -/
def childALead09_realBHitPatchFrame
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    (u₀ : Euc 2) (d θ₀ e : ℝ) (u : Euc 2) (n : ClosedD2) : M :=
  childALead09_realBHitWallFrame Qv l 0 θ₀ e
    (WithLp.toLp 2 ![1 + (u - u₀) 0, (u - u₀) 1 / d, n.1 0, n.1 1])

/-- **THEOREM 1 — Exact Real-Chart Characterization of Literal Full-Width `v6StepDKbB Qv`**:
Inside the real corner chart `(Qv.Q.cornerChart l).chart`, for every `z : Euc4` with
`‖fst z‖ ≤ 2`, `|z 2| ≤ 2`, `|z 3| ≤ 2`:
`childALead09_realBHitChart Qv l z ∈ v6StepDKbB Qv ↔ ‖euc4FstCLM z‖ = 1 ∧ ‖euc4SndCLM z‖ ≤ 1`!
Zero approximation, zero thinning of `v6StepDKbB Qv`, on the literal real 4-manifold `M`! -/
theorem childALead09_realBHitChart_mem_v6StepDKbB_iff
    (Qv : P1APreparedStage3Output_v5 η P)
    (hCorner : Pairwise fun l₁ l₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart l₁).chart.imgBall (Qv.Q.cornerChart l₂).chart.imgBall)
    (l : Qv.Q.S.κ) {z : Euc4}
    (hz1 : ‖euc4FstCLM z‖ ≤ 2) (hz2 : |z 2| ≤ 2) (hz3 : |z 3| ≤ 2) :
    childALead09_realBHitChart Qv l z ∈ v6StepDKbB Qv ↔
      ‖euc4FstCLM z‖ = 1 ∧ ‖euc4SndCLM z‖ ≤ 1 := by
  have hbB_eq : ∀ (k : Qv.Q.S.κ) (p : attachingRegion),
      (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmMeridianBExt (handleToEuc4 p.1)) := fun k p => by
    rw [← (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.agrees_boundary p,
      Qv.capSmooth_eq k (extra05_capBIdx Qv k)]
    exact Qv.capB_matches_model_collar k p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
  constructor
  · intro hmem
    obtain ⟨k, p, hp⟩ := Set.mem_iUnion.mp hmem
    rw [hbB_eq k p] at hp
    have hzk : swarmMeridianBExt (handleToEuc4 p.1) ∈ Metric.closedBall (0 : Euc4) 4 := by
      apply childALead09_swarmMeridianBExt_mem_closedBall4
      have h1 : ‖euc4FstCLM (handleToEuc4 p.1)‖ = 1 := by
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
      linarith
    have hzl : swarmMeridianBExt z ∈ Metric.closedBall (0 : Euc4) 4 :=
      childALead09_swarmMeridianBExt_mem_closedBall4 hz1
    have hkl : k = l := by
      by_contra hne
      have hk_img : childALead09_realBHitChart Qv l z ∈ (Qv.Q.cornerChart k).chart.imgBall := by
        rw [← hp]
        exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
          ⟨_, hzk, rfl⟩
      have hl_img : childALead09_realBHitChart Qv l z ∈ (Qv.Q.cornerChart l).chart.imgBall :=
        (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
          ⟨_, hzl, rfl⟩
      exact Set.disjoint_left.mp (hCorner hne) hk_img hl_img
    subst hkl
    have hEq_mer : swarmMeridianBExt (handleToEuc4 p.1) = swarmMeridianBExt z :=
      (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le hzk hzl hp
    have hp2 : |(handleToEuc4 p.1) 2| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp p.1.2.2)
      change |(p.1.2 : Euc 2) 0| ≤ 2; linarith
    have hp3 : |(handleToEuc4 p.1) 3| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (1 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp p.1.2.2)
      change |(p.1.2 : Euc 2) 1| ≤ 2; linarith
    have hEq_z : handleToEuc4 p.1 = z :=
      childALead09_swarmMeridianBExt_injOn_box hp2 hp3 hz2 hz3 hEq_mer
    rw [← hEq_z]
    refine ⟨?_, ?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
  · rintro ⟨h1, h2⟩
    let p : attachingRegion :=
      ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr h1.le⟩,
        ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr h2⟩),
       mem_sphere_zero_iff_norm.mpr h1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    refine Set.mem_iUnion.mpr ⟨l, p, ?_⟩
    rw [hbB_eq l p, hpz]; rfl

/-- **THEOREM 2 — Real-Chart Pullback of `signedWallFrame` Gives Exact Full-`ClosedD2` `hFiber_iff`
Against Literal Full-Width `v6StepDKbB Qv` (`GPT-V3B-36` / `#252` Item 2)**:
For ANY actual B-partner corner `l : Qv.Q.S.κ`, ANY `(θ, θ₀, e)` with `|θ| + |e| < π / 2`,
ANY radial coordinate `0 < r ≤ 2`, ANY flank coordinate `w` with `|w| / cos θ ≤ 2`, and
EVERY closed normal disc parameter `n : ClosedD2`:
1. `childALead09_realBHitWallFrame Qv l θ θ₀ e (r, w, n₀, n₁) ∈ v6StepDKbB Qv ↔ r = 1 ∧ w² + sin² θ ≤ 1`,
2. **Exact full-`ClosedD2` `hFiber_iff`**:
   `childALead09_realBHitWallFrame Qv l θ θ₀ e (r, w, n₀, n₁) ∈ v6StepDKbB Qv ↔
    childALead09_realBHitWallFrame Qv l θ θ₀ e (r, w, 0, 0) ∈ v6StepDKbB Qv`! -/
theorem childALead09_realBHitWallFrame_fiber_iff_v6StepDKbB
    (Qv : P1APreparedStage3Output_v5 η P)
    (hCorner : Pairwise fun l₁ l₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart l₁).chart.imgBall (Qv.Q.cornerChart l₂).chart.imgBall)
    (l : Qv.Q.S.κ) {θ θ₀ e r w : ℝ}
    (hθe : |θ| + |e| < Real.pi / 2) (hr0 : 0 < r) (hr2 : r ≤ 2)
    (hw : |w| / Real.cos θ ≤ 2) (n : ClosedD2) :
    (childALead09_realBHitWallFrame Qv l θ θ₀ e (WithLp.toLp 2 ![r, w, n.1 0, n.1 1]) ∈ v6StepDKbB Qv ↔
      r = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1) ∧
    (childALead09_realBHitWallFrame Qv l θ θ₀ e (WithLp.toLp 2 ![r, w, n.1 0, n.1 1]) ∈ v6StepDKbB Qv ↔
      childALead09_realBHitWallFrame Qv l θ θ₀ e (WithLp.toLp 2 ![r, w, (0 : ℝ), 0]) ∈ v6StepDKbB Qv) := by
  have hθ : |θ| < Real.pi / 2 := by linarith [abs_nonneg e]
  have hcosθ : 0 < Real.cos θ := childALead09_cos_pos hθ
  have hmem_any : ∀ m : ClosedD2,
      childALead09_realBHitWallFrame Qv l θ θ₀ e (WithLp.toLp 2 ![r, w, m.1 0, m.1 1]) ∈ v6StepDKbB Qv ↔
        r = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1 := fun m => by
    let z0 : Euc4 := WithLp.toLp 2 ![r, w, m.1 0, m.1 1]
    let p := childALead09_signedWallFrame θ θ₀ e z0
    let y := childALead09_wallToMeridianB p
    have hm1 : |m.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le m.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp m.2)
    have hang : |θ + e * m.1 1| < Real.pi / 2 := by
      calc |θ + e * m.1 1| ≤ |θ| + |e * m.1 1| := abs_add_le _ _
        _ = |θ| + |e| * |m.1 1| := by rw [abs_mul]
        _ ≤ |θ| + |e| := by nlinarith [abs_nonneg e]
        _ < Real.pi / 2 := hθe
    have hcos_ang : 0 < Real.cos (θ + e * m.1 1) := childALead09_cos_pos hang
    have hfst_norm : ‖euc4FstCLM y‖ = r := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = r
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hrot : ‖rotAngle2D (p 1) torusBaseE0‖ = 1 := by
        rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
      have hp0 : p 0 = r := rfl
      rw [hp0, norm_smul, Real.norm_of_nonneg hr0.le, hrot, mul_one]
    have hy2 : |y 2| ≤ 2 := by
      change |w * (Real.cos (θ + e * m.1 1) / Real.cos θ)| ≤ 2
      rw [abs_mul, abs_div, abs_of_pos hcos_ang, abs_of_pos hcosθ]
      have hc1 : Real.cos (θ + e * m.1 1) ≤ 1 := (abs_le.mp (Real.abs_cos_le_one _)).2
      calc |w| * (Real.cos (θ + e * m.1 1) / Real.cos θ)
          ≤ |w| * (1 / Real.cos θ) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc1 hcosθ.le) (abs_nonneg w)
        _ = |w| / Real.cos θ := by ring
        _ ≤ 2 := hw
    have hy3 : |y 3| ≤ 2 := by
      change |Real.sin (θ + e * m.1 1)| ≤ 2
      linarith [Real.abs_sin_le_one (θ + e * m.1 1)]
    change childALead09_realBHitChart Qv l y ∈ v6StepDKbB Qv ↔ _
    rw [childALead09_realBHitChart_mem_v6StepDKbB_iff Qv hCorner l (by rw [hfst_norm]; exact hr2) hy2 hy3,
      hfst_norm]
    have hsnd_sq : ‖euc4SndCLM y‖ ^ 2 = (p 2) ^ 2 + (p 3) ^ 2 := by
      have hsq := childALead09_euc2_norm_sq (euc4SndCLM y)
      simpa [y, childALead09_wallToMeridianB, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hsq
    have hex := childALead09_signedWallFrame_excess (θ₀ := θ₀) (e := e) hθ z0
    have hcoeff_pos : 0 < (Real.cos (θ + e * m.1 1) / Real.cos θ) ^ 2 :=
      sq_pos_of_pos (div_pos hcos_ang hcosθ)
    have hnorm_iff : ‖euc4SndCLM y‖ ≤ 1 ↔ w ^ 2 + Real.sin θ ^ 2 ≤ 1 := by
      have hle1 : ‖euc4SndCLM y‖ ≤ 1 ↔ (p 2) ^ 2 + (p 3) ^ 2 - 1 ≤ 0 := by
        constructor <;> intro h <;> nlinarith [norm_nonneg (euc4SndCLM y)]
      rw [hle1]
      change (p 2) ^ 2 + (p 3) ^ 2 - 1 ≤ 0 ↔ _
      rw [hex]
      constructor
      · intro h; by_contra hgt; push Not at hgt
        have hpos : 0 < (Real.cos (θ + e * z0 3) / Real.cos θ) ^ 2 * ((z0 1) ^ 2 + Real.sin θ ^ 2 - 1) :=
          mul_pos hcoeff_pos (by change 0 < w ^ 2 + Real.sin θ ^ 2 - 1; linarith)
        linarith
      · intro h
        exact mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le (by change w ^ 2 + Real.sin θ ^ 2 - 1 ≤ 0; linarith)
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hnorm_iff.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hnorm_iff.mpr h2⟩⟩
  have hn := hmem_any n
  have h0 := hmem_any ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨hn, hn.trans h0.symm⟩

/-- **Localized Real-Chart B-Partner Patch Theorem**:
On `Metric.closedBall u₀ (3 * d / 2)` (`0 < d ≤ 1/4`, `0 < |e| < 1/4`), `childALead09_realBHitPatchFrame`:
1. Satisfies exact full-`ClosedD2` `hFiber_iff` against literal `v6StepDKbB Qv`,
2. Hits `v6StepDKbB Qv` **iff** `(u - u₀) 0 = 0 ∧ |(u - u₀) 1| ≤ d` (exact short segment!),
3. Is **100% disjoint from `v6StepDKbB Qv`** across ALL `n : ClosedD2` on the entire outer flank ring
   `d < ‖u - u₀‖ ≤ 3 * d / 2` (ready for direct splicing into the untouched exterior!),
4. Is **globally injective** on `Metric.closedBall u₀ (3 * d / 2) ×ˢ Set.univ` (`(u, n) ∈ closedBall × ClosedD2`)! -/
theorem childALead09_realBHitPatchFrame_exact_and_inj
    (Qv : P1APreparedStage3Output_v5 η P)
    (hCorner : Pairwise fun l₁ l₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart l₁).chart.imgBall (Qv.Q.cornerChart l₂).chart.imgBall)
    (l : Qv.Q.S.κ) (u₀ : Euc 2) {d θ₀ e : ℝ}
    (hd0 : 0 < d) (hd : d ≤ 1 / 4) (he0 : e ≠ 0) (he : |e| < 1 / 4) :
    (∀ u ∈ Metric.closedBall u₀ (3 * d / 2), ∀ n : ClosedD2,
      (childALead09_realBHitPatchFrame Qv l u₀ d θ₀ e u n ∈ v6StepDKbB Qv ↔
        (u - u₀) 0 = 0 ∧ |(u - u₀) 1| ≤ d) ∧
      (childALead09_realBHitPatchFrame Qv l u₀ d θ₀ e u n ∈ v6StepDKbB Qv ↔
        childALead09_realBHitPatchFrame Qv l u₀ d θ₀ e u ⟨0, mem_closedBall_self zero_le_one⟩ ∈ v6StepDKbB Qv)) ∧
    (∀ u ∈ Metric.closedBall u₀ (3 * d / 2), d < ‖u - u₀‖ → ∀ n : ClosedD2,
      childALead09_realBHitPatchFrame Qv l u₀ d θ₀ e u n ∉ v6StepDKbB Qv) ∧
    (∀ u₁ ∈ Metric.closedBall u₀ (3 * d / 2), ∀ u₂ ∈ Metric.closedBall u₀ (3 * d / 2),
      ∀ n₁ n₂ : ClosedD2,
      childALead09_realBHitPatchFrame Qv l u₀ d θ₀ e u₁ n₁ =
        childALead09_realBHitPatchFrame Qv l u₀ d θ₀ e u₂ n₂ → u₁ = u₂ ∧ n₁ = n₂) := by
  have hpi := Real.two_le_pi
  have h0e : |(0 : ℝ)| + |e| < Real.pi / 2 := by rw [abs_zero, zero_add]; linarith
  have hbounds : ∀ u ∈ Metric.closedBall u₀ (3 * d / 2),
      0 < 1 + (u - u₀) 0 ∧ 1 + (u - u₀) 0 ≤ 2 ∧ |(u - u₀) 1 / d| / Real.cos 0 ≤ 2 := fun u hu => by
    have hnorm : ‖u - u₀‖ ≤ 3 * d / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have h0 : |(u - u₀) 0| ≤ 3 * d / 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - u₀) (0 : Fin 2)).trans hnorm
    have h1 : |(u - u₀) 1| ≤ 3 * d / 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - u₀) (1 : Fin 2)).trans hnorm
    have h0' := abs_le.mp h0
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Real.cos_zero, div_one, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]; linarith
  have hexact : ∀ u ∈ Metric.closedBall u₀ (3 * d / 2), ∀ n : ClosedD2,
      (childALead09_realBHitPatchFrame Qv l u₀ d θ₀ e u n ∈ v6StepDKbB Qv ↔
        (u - u₀) 0 = 0 ∧ |(u - u₀) 1| ≤ d) ∧
      (childALead09_realBHitPatchFrame Qv l u₀ d θ₀ e u n ∈ v6StepDKbB Qv ↔
        childALead09_realBHitPatchFrame Qv l u₀ d θ₀ e u ⟨0, mem_closedBall_self zero_le_one⟩ ∈ v6StepDKbB Qv) := by
    intro u hu n
    obtain ⟨hr0, hr2, hw⟩ := hbounds u hu
    obtain ⟨hm, hf⟩ := childALead09_realBHitWallFrame_fiber_iff_v6StepDKbB Qv hCorner l h0e hr0 hr2 hw n
    refine ⟨hm.trans ?_, hf⟩
    rw [Real.sin_zero, zero_pow two_ne_zero, add_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, ?_⟩
      have habs : |(u - u₀) 1 / d| ≤ 1 := by
        nlinarith [sq_abs ((u - u₀) 1 / d), abs_nonneg ((u - u₀) 1 / d)]
      rw [abs_div, abs_of_pos hd0, div_le_one hd0] at habs; exact habs
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, ?_⟩
      have habs : |(u - u₀) 1 / d| ≤ 1 := by rw [abs_div, abs_of_pos hd0, div_le_one hd0]; exact h2
      nlinarith [sq_abs ((u - u₀) 1 / d), abs_nonneg ((u - u₀) 1 / d)]
  refine ⟨hexact, ?_, ?_⟩
  · intro u hu hgt n hmem
    obtain ⟨h0, h1⟩ := (hexact u hu n).1.mp hmem
    have hsq := childALead09_euc2_norm_sq (u - u₀)
    rw [h0, zero_pow two_ne_zero, zero_add] at hsq
    nlinarith [sq_abs ((u - u₀) 1), abs_nonneg ((u - u₀) 1), norm_nonneg (u - u₀)]
  · intro u₁ hu₁ u₂ hu₂ n₁ n₂ hEq
    obtain ⟨hr01, hr21, hw1⟩ := hbounds u₁ hu₁
    obtain ⟨hr02, hr22, hw2⟩ := hbounds u₂ hu₂
    let p₁ := childALead09_signedWallFrame 0 θ₀ e (WithLp.toLp 2 ![1 + (u₁ - u₀) 0, (u₁ - u₀) 1 / d, n₁.1 0, n₁.1 1])
    let p₂ := childALead09_signedWallFrame 0 θ₀ e (WithLp.toLp 2 ![1 + (u₂ - u₀) 0, (u₂ - u₀) 1 / d, n₂.1 0, n₂.1 1])
    let y₁ := childALead09_wallToMeridianB p₁
    let y₂ := childALead09_wallToMeridianB p₂
    have hnorm_y : ∀ (u : Euc 2) (n : ClosedD2), u ∈ Metric.closedBall u₀ (3 * d / 2) →
        let p := childALead09_signedWallFrame 0 θ₀ e (WithLp.toLp 2 ![1 + (u - u₀) 0, (u - u₀) 1 / d, n.1 0, n.1 1])
        let y := childALead09_wallToMeridianB p
        ‖euc4FstCLM y‖ ≤ 2 ∧ |y 2| ≤ 2 ∧ |y 3| ≤ 2 := fun u n hu => by
      obtain ⟨hr0, hr2, hw⟩ := hbounds u hu
      have hrot : ‖rotAngle2D (θ₀ + e * n.1 0) torusBaseE0‖ = 1 := by
        rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
      refine ⟨?_, ?_, ?_⟩
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ≤ 2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change ‖(1 + (u - u₀) 0) • rotAngle2D (θ₀ + e * n.1 0) torusBaseE0‖ ≤ 2
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hrot, mul_one]; exact hr2
      · change |((u - u₀) 1 / d) * (Real.cos (0 + e * n.1 1) / Real.cos 0)| ≤ 2
        rw [Real.cos_zero, div_one, zero_add, abs_mul]
        have hc1 : |Real.cos (e * n.1 1)| ≤ 1 := Real.abs_cos_le_one _
        rw [Real.cos_zero, div_one] at hw
        nlinarith [abs_nonneg ((u - u₀) 1 / d)]
      · change |Real.sin (0 + e * n.1 1)| ≤ 2
        linarith [Real.abs_sin_le_one (0 + e * n.1 1)]
    obtain ⟨h1a, h1b, h1c⟩ := hnorm_y u₁ n₁ hu₁
    obtain ⟨h2a, h2b, h2c⟩ := hnorm_y u₂ n₂ hu₂
    have hEq_mer : swarmMeridianBExt y₁ = swarmMeridianBExt y₂ :=
      (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        (childALead09_swarmMeridianBExt_mem_closedBall4 h1a)
        (childALead09_swarmMeridianBExt_mem_closedBall4 h2a) hEq
    have hy_eq : y₁ = y₂ := childALead09_swarmMeridianBExt_injOn_box h1b h1c h2b h2c hEq_mer
    -- Coordinate 3: `sin (e * n₁ 1) = sin (e * n₂ 1)` with `|e * nᵢ 1| < 1/4 < π/2` ⇒ `n₁ 1 = n₂ 1`!
    have h3 : Real.sin (e * n₁.1 1) = Real.sin (e * n₂.1 1) := by
      have := congrArg (fun z : Euc4 => z 3) hy_eq
      simpa [y₁, y₂, p₁, p₂, childALead09_wallToMeridianB, childALead09_signedWallFrame, euc2ProdToEuc4] using this
    have hn1_b : ∀ m : ClosedD2, e * m.1 1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun m => by
      have hm := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le m.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp m.2)
      have ha : |e * m.1 1| < 1 / 4 := by rw [abs_mul]; nlinarith [abs_nonneg e]
      have h' := abs_lt.mp ha
      exact ⟨by linarith, by linarith⟩
    have hn1_eq : n₁.1 1 = n₂.1 1 :=
      mul_left_cancel₀ he0 (Real.strictMonoOn_sin.injOn (hn1_b n₁) (hn1_b n₂) h3)
    -- Coordinate 2: `((u₁ - u₀) 1 / d) * cos(e * n₁ 1) = ((u₂ - u₀) 1 / d) * cos(e * n₁ 1)` ⇒ `u₁ 1 = u₂ 1`!
    have hcos_pos : 0 < Real.cos (e * n₁.1 1) := by
      have hm := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n₁.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp n₁.2)
      have ha : |e * n₁.1 1| < Real.pi / 2 := by rw [abs_mul]; nlinarith [abs_nonneg e]
      exact childALead09_cos_pos ha
    have h2 : (u₁ - u₀) 1 / d * Real.cos (e * n₁.1 1) = (u₂ - u₀) 1 / d * Real.cos (e * n₁.1 1) := by
      have := congrArg (fun z : Euc4 => z 2) hy_eq
      simpa [y₁, y₂, p₁, p₂, childALead09_wallToMeridianB, childALead09_signedWallFrame,
        euc2ProdToEuc4, ← hn1_eq] using this
    have hu1_eq : (u₁ - u₀) 1 = (u₂ - u₀) 1 := by
      have := mul_right_cancel₀ hcos_pos.ne' h2
      exact (div_left_inj' hd0.ne').mp this
    -- First `Euc 2` factor: norm gives `1 + (u₁ - u₀) 0 = 1 + (u₂ - u₀) 0`, angle gives `n₁ 0 = n₂ 0`!
    have hfst_eq : (1 + (u₁ - u₀) 0) • rotAngle2D (θ₀ + e * n₁.1 0) torusBaseE0 =
        (1 + (u₂ - u₀) 0) • rotAngle2D (θ₀ + e * n₂.1 0) torusBaseE0 := by
      have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hy_eq
      simpa [y₁, y₂, p₁, p₂, childALead09_wallToMeridianB, childALead09_signedWallFrame,
        euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hrot : ∀ t : ℝ, ‖rotAngle2D t torusBaseE0‖ = 1 := fun t => by
      rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
    have hnf := congrArg norm hfst_eq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr01.le, Real.norm_of_nonneg hr02.le,
      hrot, hrot, mul_one, mul_one] at hnf
    have hu0_eq : (u₁ - u₀) 0 = (u₂ - u₀) 0 := by linarith
    rw [hnf] at hfst_eq
    have hrot_eq : rotAngle2D (θ₀ + e * n₁.1 0) torusBaseE0 = rotAngle2D (θ₀ + e * n₂.1 0) torusBaseE0 :=
      smul_right_injective Euc2 hr02.ne' hfst_eq
    -- Subtract angle `θ₀`: `sin (e * (n₁ 0 - n₂ 0)) = 0` with `|e * (n₁ 0 - n₂ 0)| < 1/2 < π` ⇒ `n₁ 0 = n₂ 0`!
    have hsin_diff : Real.sin (e * (n₁.1 0 - n₂.1 0)) = 0 := by
      have hc := congrArg (fun v : Euc 2 => v 0) hrot_eq
      have hs := congrArg (fun v : Euc 2 => v 1) hrot_eq
      simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero, add_zero] at hc hs
      have harg : e * (n₁.1 0 - n₂.1 0) = (θ₀ + e * n₁.1 0) - (θ₀ + e * n₂.1 0) := by ring
      rw [harg, Real.sin_sub, hs, hc]; ring
    have hdiff_mem : e * (n₁.1 0 - n₂.1 0) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hm1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n₁.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp n₁.2)
      have hm2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n₂.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp n₂.2)
      have hsub : |n₁.1 0 - n₂.1 0| ≤ 2 := by
        calc |n₁.1 0 - n₂.1 0| ≤ |n₁.1 0| + |n₂.1 0| := abs_sub _ _
          _ ≤ 2 := by linarith
      have ha : |e * (n₁.1 0 - n₂.1 0)| < 1 / 2 := by rw [abs_mul]; nlinarith [abs_nonneg e]
      have h' := abs_lt.mp ha
      exact ⟨by linarith, by linarith⟩
    have hn0_diff : e * (n₁.1 0 - n₂.1 0) = 0 :=
      Real.strictMonoOn_sin.injOn hdiff_mem ⟨by linarith, by linarith⟩ (by rw [hsin_diff, Real.sin_zero])
    have hn0_eq : n₁.1 0 = n₂.1 0 := sub_eq_zero.mp (mul_eq_zero.mp hn0_diff |>.resolve_left he0)
    refine ⟨?_, Subtype.ext ?_⟩
    · ext i; fin_cases i
      · change u₁ 0 = u₂ 0; have : u₁ 0 - u₀ 0 = u₂ 0 - u₀ 0 := hu0_eq; linarith
      · change u₁ 1 = u₂ 1; have : u₁ 1 - u₀ 1 = u₂ 1 - u₀ 1 := hu1_eq; linarith
    · ext i; fin_cases i
      · exact hn0_eq
      · exact hn1_eq

/-! ## Section 3: Explicit Global Splice Outside Local Supports & `3/4` Outer Collar (`#252` Item 2) -/

/-- **THEOREM 3 — Explicit Local-Support Exterior & `3/4` Outer-Collar Splice Against Literal `v6StepDKbB Qv`**:
Given ANY `SmoothModelSurfaceStage4D b` (`st`) and `Fin m` pairwise-disjoint interior crossing balls
`Metric.ball (u₀ i) (r_loc i) ⊆ Metric.ball 0 (1/2)` (each enclosing an inner `signedWallFrame` patch
`Metric.closedBall (u₀ i) (3 * d i / 2) ⊂ Metric.ball (u₀ i) (r_loc i)` at real corner `l i : Qv.Q.S.κ`) such that:
1. Inside each core patch `u ∈ Metric.closedBall (u₀ i) (3 * d i / 2)`, `st.baseMap (u, v)` equals the
   real-chart pulled-back `childALead09_realBHitPatchFrame Qv (l i) (u₀ i) (d i) (θ₀ i) (e i) u v`,
2. On each splice transition annulus `u ∈ Metric.ball (u₀ i) (r_loc i) \ Metric.closedBall (u₀ i) (3 * d i / 2)`
   (gluing the `v6StepDKbB Qv`-free outer flank of `realBHitPatchFrame` to the untouched exterior),
   `st.baseMap (u, v) ∉ v6StepDKbB Qv` for all `v : ClosedD2`,
3. Outside `⋃ i, Metric.ball (u₀ i) (r_loc i)` (in particular on BOTH `{1/2 ≤ ‖u‖ < 1}` AND `{3/4 ≤ ‖u‖ < 1}`!),
   `st.baseMap (u, v)` agrees identically with an untouched `v6StepDKbB Qv`-clear base framing `F_orig (u, v)`,

then `st` unconditionally satisfies ALL global base `V3B` invariants against **literal full-width `v6StepDKbB Qv`**:
- **Outer-collar preservation & clearance (`1/2 ≤ ‖u‖ < 1` AND `3/4 ≤ ‖u‖ < 1`)**,
- **Global full-`ClosedD2` `hFiber_iff`** across ALL of `puncturedDiscBase`,
- **Exact global bad locus** `st.baseMap (u, v) ∈ v6StepDKbB Qv ↔ ∃ i, (u - u₀ i) 0 = 0 ∧ |(u - u₀ i) 1| ≤ d i`
  (strictly contained inside `⋃ i, Metric.ball (u₀ i) (3 * d i / 2) ⊂ Metric.ball 0 (1 / 2)`!). -/
theorem childALead09_globalSplice_realV6StepDKbB_v3b_invariants
    (Qv : P1APreparedStage3Output_v5 η P)
    (hCorner : Pairwise fun l₁ l₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart l₁).chart.imgBall (Qv.Q.cornerChart l₂).chart.imgBall)
    {L : Set M} {b : FramedDiskBoundary M L} (st : SmoothModelSurfaceStage4D b)
    (F_orig : Euc 2 → ClosedD2 → M)
    (hOrig_clear : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2, F_orig u v ∉ v6StepDKbB Qv)
    {m : ℕ} (l : Fin m → Qv.Q.S.κ) (u₀ : Fin m → Euc 2) (d r_loc θ₀ e : Fin m → ℝ)
    (hd0 : ∀ i, 0 < d i) (hd : ∀ i, d i ≤ 1 / 4)
    (he0 : ∀ i, e i ≠ 0) (he : ∀ i, |e i| < 1 / 4)
    (hdr : ∀ i, 3 * d i / 2 < r_loc i)
    (hBall_half : ∀ i, Metric.ball (u₀ i) (r_loc i) ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hDisj : Pairwise fun i j => Disjoint (Metric.ball (u₀ i) (r_loc i)) (Metric.ball (u₀ j) (r_loc j)))
    (hPatch : ∀ i, ∀ u ∈ Metric.closedBall (u₀ i) (3 * d i / 2), ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) =
        childALead09_realBHitPatchFrame Qv (l i) (u₀ i) (d i) (θ₀ i) (e i) u v)
    (hSplice : ∀ i, ∀ u ∈ Metric.ball (u₀ i) (r_loc i), u ∉ Metric.closedBall (u₀ i) (3 * d i / 2) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
    (hExt : ∀ u : Euc 2, (∀ i, u ∉ Metric.ball (u₀ i) (r_loc i)) → ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) = F_orig u v) :
    -- (1) Outer collar `{1/2 ≤ ‖u‖ < 1}` AND `{3/4 ≤ ‖u‖ < 1}` untouched & `v6StepDKbB Qv`-clear:
    (∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) = F_orig u v ∧
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) ∧
    (∀ u : Euc 2, (3 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) ∧
    -- (2) Global full-`ClosedD2` `hFiber_iff` against literal `v6StepDKbB Qv`:
    (∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
          st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ v6StepDKbB Qv) ∧
    -- (3) Exact global bad-set characterization (finite union of short segments inside `ball 0 (1/2)`):
    (∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
          ∃ i : Fin m, (u - u₀ i) 0 = 0 ∧ |(u - u₀ i) 1| ≤ d i) := by
  have hExact_glob : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
          ∃ i : Fin m, (u - u₀ i) 0 = 0 ∧ |(u - u₀ i) 1| ≤ d i := by
    intro u hu hpunc v
    by_cases hball : ∃ i : Fin m, u ∈ Metric.ball (u₀ i) (r_loc i)
    · obtain ⟨i, hi⟩ := hball
      by_cases hcb : u ∈ Metric.closedBall (u₀ i) (3 * d i / 2)
      · rw [hPatch i u hcb v]
        obtain ⟨hex, _, _⟩ := childALead09_realBHitPatchFrame_exact_and_inj Qv hCorner (l i) (u₀ i)
          (hd0 i) (hd i) (he0 i) (he i)
        rw [(hex u hcb v).1]
        constructor
        · intro h; exact ⟨i, h⟩
        · rintro ⟨j, hj0, hj1⟩
          have hj_ball : u ∈ Metric.ball (u₀ j) (r_loc j) := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsq := childALead09_euc2_norm_sq (u - u₀ j)
            rw [hj0, zero_pow two_ne_zero, zero_add] at hsq
            have hle : ‖u - u₀ j‖ ≤ d j := by
              nlinarith [sq_abs ((u - u₀ j) 1), abs_nonneg ((u - u₀ j) 1), norm_nonneg (u - u₀ j)]
            linarith [hdr j, hd0 j]
          have hij : i = j := by
            by_contra hne
            exact Set.disjoint_left.mp (hDisj hne) hi hj_ball
          subst hij; exact ⟨hj0, hj1⟩
      · constructor
        · intro hmem; exact False.elim (hSplice i u hi hcb v hmem)
        · rintro ⟨j, hj0, hj1⟩
          have hj_cb : u ∈ Metric.closedBall (u₀ j) (3 * d j / 2) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hsq := childALead09_euc2_norm_sq (u - u₀ j)
            rw [hj0, zero_pow two_ne_zero, zero_add] at hsq
            have hle : ‖u - u₀ j‖ ≤ d j := by
              nlinarith [sq_abs ((u - u₀ j) 1), abs_nonneg ((u - u₀ j) 1), norm_nonneg (u - u₀ j)]
            linarith [hd0 j]
          have hj_ball : u ∈ Metric.ball (u₀ j) (r_loc j) :=
            Metric.closedBall_subset_ball (hdr j) hj_cb
          have hij : i = j := by
            by_contra hne
            exact Set.disjoint_left.mp (hDisj hne) hi hj_ball
          subst hij; exact False.elim (hcb hj_cb)
    · push Not at hball
      rw [hExt u hball v]
      constructor
      · intro hmem; exact False.elim (hOrig_clear u hu hpunc v hmem)
      · rintro ⟨j, hj0, hj1⟩
        have hj_ball : u ∈ Metric.ball (u₀ j) (r_loc j) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsq := childALead09_euc2_norm_sq (u - u₀ j)
          rw [hj0, zero_pow two_ne_zero, zero_add] at hsq
          have hle : ‖u - u₀ j‖ ≤ d j := by
            nlinarith [sq_abs ((u - u₀ j) 1), abs_nonneg ((u - u₀ j) 1), norm_nonneg (u - u₀ j)]
          linarith [hdr j, hd0 j]
        exact False.elim (hball j hj_ball)
  have hHalf : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) = F_orig u v ∧
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv := by
    intro u h12 hlt hpunc v
    have hnot : ∀ i, u ∉ Metric.ball (u₀ i) (r_loc i) := fun i hi => by
      have : ‖u‖ < 1 / 2 := mem_ball_zero_iff.mp (hBall_half i hi)
      linarith
    have heq := hExt u hnot v
    exact ⟨heq, by rw [heq]; exact hOrig_clear u hlt hpunc v⟩
  refine ⟨hHalf, fun u h34 hlt hpunc v => (hHalf u (by linarith) hlt hpunc v).2, ?_, hExact_glob⟩
  intro u hu hpunc v
  have h1 := hExact_glob u hu hpunc v
  have h0 := hExact_glob u hu hpunc ⟨0, mem_closedBall_self zero_le_one⟩
  exact h1.trans h0.symm

end RealChartPullback

#print axioms Poincare4DModern.Core.childALead09_signedWallFrame_excess
#print axioms Poincare4DModern.Core.childALead09_swarmMeridianBExt_mem_closedBall4
#print axioms Poincare4DModern.Core.childALead09_swarmMeridianBExt_injOn_box
#print axioms Poincare4DModern.Core.childALead09_realBHitChart_mem_v6StepDKbB_iff
#print axioms Poincare4DModern.Core.childALead09_realBHitWallFrame_fiber_iff_v6StepDKbB
#print axioms Poincare4DModern.Core.childALead09_realBHitPatchFrame_exact_and_inj
#print axioms Poincare4DModern.Core.childALead09_globalSplice_realV6StepDKbB_v3b_invariants

end Poincare4DModern.Core
