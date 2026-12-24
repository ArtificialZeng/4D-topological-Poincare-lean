/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_03_GeneralizedMixedABDonorPlanAndTopCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B4_CapDataOffBaseDiscs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07A_DisjDiffeoCompose4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `SwCaseAAlt_05`: Real Corner-Chart Pullback of Signed-Wall Framing, Full `ClosedD2` `hFiber_iff` Against `v6StepDKbB`, and `Sub24_07A` / `3/4` Outer-Collar Gluing
(`BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D`)

Directly discharges the discriminative real-chart verification target (`GPT-V3B-36` / `#252` #2 / `#257`):

1. **Real Corner-Chart Signed-Wall Pullback (`swCaseAAltRealWallModel`, `swCaseAAltRealWallChart`)**:
   Pulls the orientation-preserving two-flank sine-strip framing (`CdxSolV3B_01`) directly into
   `swarmMeridianBExt` and lifts into the actual prepared Stage-3 corner chart
   `(Qv.Q.cornerChart l_y).chart.scaledEmbed`, preserving full `C^∞` smoothness (`ContDiff ℝ ∞`)
   and landing strictly inside `(Qv.Q.cornerChart l_y).chart.imgBall` on `0 < r_u ≤ 3/2`.
2. **Exact Full-Width `v6StepDKbB` Membership Equivalence (`swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff`)**:
   Extends `swarmMeridianBExt` injectivity across `|w₀| ≤ 4, |w₁| ≤ 1` (covering both exterior flanks
   `1 < |w| ≤ 2`) and proves across ALL corners `m : Qv.Q.S.κ` (`hCorner_pw`):
   ```
   swCaseAAltRealWallChart Qv l_y θ θ₀ e ![r_u, w, n₀, n₁] ∈ v6StepDKbB Qv
     ↔ r_u = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1
   ```
3. **Full Closed Normal Disc `ClosedD2` `hFiber_iff` & Flank Clearance**:
   - `swCaseAAlt_realChart_signedWall_hFiber_iff`: exact `↔` fiber constancy across EVERY `n : ClosedD2`
     against literal full-width `v6StepDKbB Qv` (zero wall thinning!).
   - `swCaseAAlt_realChart_signedWall_flanks_clear_v6StepDKbB`: both flanks `1 < |w| ≤ 2` clear
     `v6StepDKbB Qv` for EVERY `n : ClosedD2`.
   - `swCaseAAlt_realChart_actualParB_signedWall_hFiber_iff`: instantiates at an ACTUAL Stage-1
     `.parallelTorus l_y sgn α_y ρ_y` B-partner offset `θ = Real.arcsin (-(8 * α_y))` (`sin θ = -8 α_y`).
4. **Explicit Splicing Outside Local Support + `3/4 ≤ ‖u‖ < 1` Outer Collar (`Sub24_07A` + `CdxAstraV3B_01B4`)**:
   - `swCaseAAlt_realChart_sub24_07A_multiPush_splice_v6StepDKbB`: directly plugs our real-chart
     `hFiber_iff` into compiled `Sub24_07A.sub24_07A_multiCrossing_baseCap_v3b_preserve`, proving
     simultaneous `3/4 ≤ ‖u‖ < 1` outer-collar clearance AND global `ClosedD2` `hFiber_iff` across
     `m` pairwise-disjoint localized pushes `φ i` supported in `U i` and outside `⋃ i, U i`!
   - `swCaseAAlt_realChart_localPatches_to_v3bStagePaths`: glues finitely many isolated real-chart
     signed-wall patches inside `closedBall (c i) (d i) ⊂ closedBall (c i) (D i) ⊂ cdxAstraV3BOpenBase g`
     (`‖u‖ < 3/4`) with `v6StepDKbB`-clear exterior/outer-collar (`3/4 ≤ ‖u‖ < 1`) and thinned donor
     handles (`hTor_clear`) into compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths st (v6StepDKbB Qv)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section RealChartSignedWallModel

/-- Real-chart sine-strip wall model composed with `swarmMeridianBExt`:
`z = ![r_u, w, n₁, n₂]` maps to `swarmMeridianBExt (u_vec, w_vec)` with
`u_vec = r_u • rotAngle2D (θ₀ + e * n₁) torusBaseE0` and
`w_vec = ![w * (cos (θ + e * n₂) / cos θ), sin (θ + e * n₂)]`. -/
def swCaseAAltRealWallModel (θ θ₀ e : ℝ) (z : Euc4) : Euc4 :=
  let u_vec : Euc 2 := z 0 • rotAngle2D (θ₀ + e * z 2) torusBaseE0
  let w_vec : Euc 2 :=
    WithLp.toLp 2 ![z 1 * (Real.cos (θ + e * z 3) / Real.cos θ), Real.sin (θ + e * z 3)]
  swarmMeridianBExt (euc2ProdToEuc4 (u_vec, w_vec))

/-- Smoothness (`C^∞`) of the real-chart signed-wall model on all of `Euc4`. -/
theorem swCaseAAltRealWallModel_contDiff (θ θ₀ e : ℝ) :
    ContDiff ℝ ∞ (swCaseAAltRealWallModel θ θ₀ e) := by
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hα1 : ContDiff ℝ ∞ (fun z : Euc4 => θ₀ + e * z 2) :=
    contDiff_const.add (contDiff_const.mul (hcoord 2))
  have hα2 : ContDiff ℝ ∞ (fun z : Euc4 => θ + e * z 3) :=
    contDiff_const.add (contDiff_const.mul (hcoord 3))
  have hrot : ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (θ₀ + e * z 2) torusBaseE0) := by
    have hEq : (fun z : Euc4 => rotAngle2D (θ₀ + e * z 2) torusBaseE0) =
        fun z => (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![Real.cos (θ₀ + e * z 2), Real.sin (θ₀ + e * z 2)] := by
      funext z; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.comp hα1
    · exact Real.contDiff_sin.comp hα1
  have hu : ContDiff ℝ ∞ (fun z : Euc4 => z 0 • rotAngle2D (θ₀ + e * z 2) torusBaseE0) :=
    (hcoord 0).smul hrot
  have hw : ContDiff ℝ ∞ (fun z : Euc4 =>
      (WithLp.toLp 2 ![z 1 * (Real.cos (θ + e * z 3) / Real.cos θ), Real.sin (θ + e * z 3)] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hcoord 1).mul ((Real.contDiff_cos.comp hα2).div_const _)
    · exact Real.contDiff_sin.comp hα2
  exact contDiff_swarmMeridianBExt.comp (euc2ProdToEuc4CLM.contDiff.comp (hu.prodMk hw))

private lemma swCaseAAlt_norm_rotAngle2D_base (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
  rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]

private lemma swCaseAAlt_cos_pos_of_abs_lt_pi_div_two {a : ℝ} (ha : |a| < Real.pi / 2) :
    0 < Real.cos a := by
  rcases abs_lt.mp ha with ⟨h0, h1⟩
  exact Real.cos_pos_of_mem_Ioo ⟨h0, h1⟩

private lemma swCaseAAlt_cos_add_sin_strictMono :
    StrictMonoOn (fun t : ℝ => Real.cos t + Real.sin t) (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (Real.continuous_cos.add Real.continuous_sin).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [((Real.hasDerivAt_cos t).fun_add (Real.hasDerivAt_sin t)).deriv]
  have ht_abs : |t| ≤ 1 / 8 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht_abs)).2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht_abs, abs_nonneg t]
  linarith

private lemma swCaseAAlt_rotAngle2D_shift_injOn_half {s t : ℝ} (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2)
    (hEq : rotAngle2D (swarmShiftAngle s) torusBaseE0 =
      rotAngle2D (swarmShiftAngle t) torusBaseE0) : s = t := by
  have hsin : Real.sin (swarmShiftAngle s) = Real.sin (swarmShiftAngle t) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) hEq
  have hpi := Real.pi_gt_three
  have hmem (x : ℝ) (hx : |x| ≤ 1 / 2) :
      swarmShiftAngle x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hxs : |Real.sin x| ≤ 1 / 2 := Real.abs_sin_le_abs.trans hx
    have hbd : |swarmShiftAngle x| ≤ 1 := by
      unfold swarmShiftAngle
      calc |x + 1 / 16 - 7 / 8 * Real.sin x|
          ≤ |x + 1 / 16| + |7 / 8 * Real.sin x| := abs_sub _ _
        _ ≤ (|x| + |1 / 16|) + (7 / 8) * |Real.sin x| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]
            linarith [abs_add_le x (1 / 16)]
        _ ≤ 1 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; linarith
    rcases abs_le.mp hbd with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  exact strictMono_swarmShiftAngle.injective
    (Real.strictMonoOn_sin.injOn (hmem s hs) (hmem t ht) hsin)

/-- Extended injectivity of `swarmMeridianBExt` against any `p : StandardHandle`: covers
ALL `u ∈ Euc 2` and ALL `|w 0| ≤ 4, |w 1| ≤ 1` (both exterior flanks `1 < |w 0| ≤ 4`!). -/
lemma swCaseAAlt_swarmMeridianBExt_eq_handle_iff
    (u w : Euc 2) (hw0 : |w 0| ≤ 4) (hw1 : |w 1| ≤ 1) (p : StandardHandle) :
    swarmMeridianBExt (euc2ProdToEuc4 (u, w)) = swarmMeridianBExt (handleToEuc4 p) ↔
      u = p.1.1 ∧ w = p.2.1 := by
  constructor
  · intro hEq
    have hpw (i : Fin 2) : |(p.2 : Euc 2) i / 8| ≤ 1 / 8 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) i).trans
        (mem_closedBall_zero_iff.mp p.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hw1_8 : |w 1 / 8| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hw0_8 : |w 0 / 8| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hr1_pos (y : ℝ) : 0 < 1 - (Real.cos y + Real.sin y) / 64 := by
      have h1 := (abs_le.mp (Real.abs_cos_le_one y)).2
      have h2 := (abs_le.mp (Real.abs_sin_le_one y)).2
      linarith
    have hr2_pos (y : ℝ) : 0 < 1 - (Real.cos y - Real.sin y) / 64 := by
      have h1 := (abs_le.mp (Real.abs_cos_le_one y)).2
      have h2 := (abs_le.mp (Real.abs_sin_le_one y)).1
      linarith
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
    simp only [swarmMeridianBExt, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    have hn1 := congrArg norm h1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hr1_pos _).le, Real.norm_of_nonneg (hr1_pos _).le,
      swCaseAAlt_norm_rotAngle2D_base, swCaseAAlt_norm_rotAngle2D_base, mul_one, mul_one] at hn1
    have hw1_div : w 1 / 8 = (p.2 : Euc 2) 1 / 8 :=
      swCaseAAlt_cos_add_sin_strictMono.injOn (abs_le.mp hw1_8) (abs_le.mp (hpw 1)) (by linarith)
    have hw1_eq : w 1 = (p.2 : Euc 2) 1 := by linarith
    rw [hw1_eq] at h1
    have hw0_div := swCaseAAlt_rotAngle2D_shift_injOn_half hw0_8
      ((hpw 0).trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2))
      (smul_right_injective Euc2 (hr1_pos _).ne' h1)
    have hw0_eq : w 0 = (p.2 : Euc 2) 0 := by linarith
    have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
    simp only [swarmMeridianBExt, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hw1_eq] at h2
    have hu_eq := neg_inj.mp (swarmDiskShift2D_bijective.1 (smul_right_injective Euc2 (hr2_pos _).ne' h2))
    exact ⟨hu_eq, by ext i; fin_cases i <;> assumption⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Norm bound placing `swCaseAAltRealWallModel θ θ₀ e z` strictly inside `Metric.ball (0 : Euc4) 4`
whenever `|z 0| ≤ 3/2` (ensuring lift lands in `(Qv.Q.cornerChart l_y).chart.imgBall`). -/
lemma swCaseAAltRealWallModel_mem_ball4 (θ θ₀ e : ℝ) (z : Euc4) (hz0 : |z 0| ≤ 3 / 2) :
    swCaseAAltRealWallModel θ θ₀ e z ∈ Metric.ball (0 : Euc4) 4 := by
  rw [Metric.mem_ball, dist_zero_right]
  let u_vec : Euc 2 := z 0 • rotAngle2D (θ₀ + e * z 2) torusBaseE0
  let w_vec : Euc 2 :=
    WithLp.toLp 2 ![z 1 * (Real.cos (θ + e * z 3) / Real.cos θ), Real.sin (θ + e * z 3)]
  change ‖swarmMeridianBExt (euc2ProdToEuc4 (u_vec, w_vec))‖ < 4
  unfold swarmMeridianBExt
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4]
  set y : ℝ := w_vec 1 / 8
  set a : ℝ := 1 - (Real.cos y + Real.sin y) / 64
  set b : ℝ := 1 - (Real.cos y - Real.sin y) / 64
  have ha_abs : |a| ≤ 2 := by
    have h1 := abs_le.mp (Real.abs_cos_le_one y)
    have h2 := abs_le.mp (Real.abs_sin_le_one y)
    exact abs_le.mpr ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have hb_abs : |b| ≤ 2 := by
    have h1 := abs_le.mp (Real.abs_cos_le_one y)
    have h2 := abs_le.mp (Real.abs_sin_le_one y)
    exact abs_le.mpr ⟨by dsimp only [b]; linarith, by dsimp only [b]; linarith⟩
  have hu_norm : ‖u_vec‖ ≤ 3 / 2 := by
    dsimp [u_vec]
    rw [norm_smul, Real.norm_eq_abs, swCaseAAlt_norm_rotAngle2D_base, mul_one]; exact hz0
  have hn1 : ‖a • rotAngle2D (swarmShiftAngle (w_vec 0 / 8)) torusBaseE0‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, swCaseAAlt_norm_rotAngle2D_base, mul_one]; exact ha_abs
  have hn2 : ‖b • swarmDiskShift2D (-u_vec)‖ ≤ 3 := by
    rw [norm_smul, Real.norm_eq_abs, norm_swarmDiskShift2D, norm_neg]
    nlinarith [norm_nonneg u_vec, abs_nonneg b]
  have hsq : ‖euc2ProdToEuc4 (a • rotAngle2D (swarmShiftAngle (w_vec 0 / 8)) torusBaseE0,
      b • swarmDiskShift2D (-u_vec))‖ ^ 2 ≤ 2 ^ 2 + 3 ^ 2 := by
    have heq : ‖euc2ProdToEuc4 (a • rotAngle2D (swarmShiftAngle (w_vec 0 / 8)) torusBaseE0,
        b • swarmDiskShift2D (-u_vec))‖ ^ 2 =
        ‖a • rotAngle2D (swarmShiftAngle (w_vec 0 / 8)) torusBaseE0‖ ^ 2 +
        ‖b • swarmDiskShift2D (-u_vec)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4]; ring
    rw [heq]; nlinarith [norm_nonneg (a • rotAngle2D (swarmShiftAngle (w_vec 0 / 8)) torusBaseE0),
      norm_nonneg (b • swarmDiskShift2D (-u_vec))]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (a • rotAngle2D (swarmShiftAngle (w_vec 0 / 8)) torusBaseE0,
    b • swarmDiskShift2D (-u_vec)))]

/-- Algebraic signed-excess identity for `swCaseAAltRealWallModel`'s normal coordinate `w_vec`. -/
lemma swCaseAAlt_signedWall_excess_eq {θ e w n₁ : ℝ} (hθ : |θ| < Real.pi / 2) :
    (w * (Real.cos (θ + e * n₁) / Real.cos θ)) ^ 2 + Real.sin (θ + e * n₁) ^ 2 - 1 =
      (Real.cos (θ + e * n₁) / Real.cos θ) ^ 2 * (w ^ 2 + Real.sin θ ^ 2 - 1) := by
  have hc := (swCaseAAlt_cos_pos_of_abs_lt_pi_div_two hθ).ne'
  have h1 := Real.cos_sq_add_sin_sq θ
  have h2 := Real.cos_sq_add_sin_sq (θ + e * n₁)
  have he : (Real.cos (θ + e * n₁) / Real.cos θ) ^ 2 * Real.cos θ ^ 2 =
      Real.cos (θ + e * n₁) ^ 2 := by field_simp
  calc
    (w * (Real.cos (θ + e * n₁) / Real.cos θ)) ^ 2 + Real.sin (θ + e * n₁) ^ 2 - 1
        = (Real.cos (θ + e * n₁) / Real.cos θ) ^ 2 * w ^ 2 - Real.cos (θ + e * n₁) ^ 2 := by
          nlinarith [h2]
    _ = _ := by rw [← he]; linear_combination -(Real.cos (θ + e * n₁) / Real.cos θ) ^ 2 * h1

end RealChartSignedWallModel

section RealChartPullbackAndFiberIff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Real Corner-Chart Signed-Wall Map (`swCaseAAltRealWallChart`)**:
Lifts `swCaseAAltRealWallModel θ θ₀ e` directly into the actual Stage-3 corner chart
`(Qv.Q.cornerChart l_y).chart.scaledEmbed`. -/
def swCaseAAltRealWallChart
    (Qv : P1APreparedStage3Output_v5 η P) (l_y : Qv.Q.S.κ) (θ θ₀ e : ℝ) (z : Euc4) : M :=
  (Qv.Q.cornerChart l_y).chart.scaledEmbed (swCaseAAltRealWallModel θ θ₀ e z)

/-- **Exact Full-Width `v6StepDKbB` Membership Equivalence in the Real Corner Chart**:
Across ALL corners `m : Qv.Q.S.κ` (`hCorner_pw`), a real-chart signed-wall point lies in the
literal full-width B-cap attaching obstacle `v6StepDKbB Qv` IF AND ONLY IF
`r_u = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1` — **completely independent of `n : ClosedD2`!** -/
theorem swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ θ₀ e r_u w : ℝ}
    (hθ : |θ| ≤ 3 / 4) (he : |e| ≤ 1 / 4)
    (hr0 : 0 < r_u) (hr32 : r_u ≤ 3 / 2) (hw : |w| ≤ 2)
    (n : ClosedD2) :
    swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) ∈ v6StepDKbB Qv ↔
      r_u = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1 := by
  have hpi := Real.pi_gt_three
  have hθ_lt : |θ| < Real.pi / 2 := by linarith
  have hn1 : |n.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 1).trans (mem_closedBall_zero_iff.mp n.2)
  have hθe_lt : |θ + e * n.1 1| < Real.pi / 2 := by
    have h1 : |θ + e * n.1 1| ≤ |θ| + |e * n.1 1| := abs_add_le _ _
    have h2 : |e * n.1 1| ≤ 1 / 4 := by rw [abs_mul]; nlinarith [abs_nonneg e]
    linarith
  have hcosθ_ge : (1 / 2 : ℝ) < Real.cos θ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 : θ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
    linarith
  have hratio_le : |Real.cos (θ + e * n.1 1) / Real.cos θ| ≤ 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.cos θ)]
    have hc1 := Real.abs_cos_le_one (θ + e * n.1 1)
    rw [div_le_iff₀ (by linarith : 0 < Real.cos θ)]; linarith
  have hw0_le4 : |w * (Real.cos (θ + e * n.1 1) / Real.cos θ)| ≤ 4 := by
    rw [abs_mul]; nlinarith [abs_nonneg w, abs_nonneg (Real.cos (θ + e * n.1 1) / Real.cos θ)]
  have hw1_le1 : |Real.sin (θ + e * n.1 1)| ≤ 1 := Real.abs_sin_le_one _
  let z : Euc4 := WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]
  let u_vec : Euc 2 := r_u • rotAngle2D (θ₀ + e * n.1 0) torusBaseE0
  let w_vec : Euc 2 :=
    WithLp.toLp 2 ![w * (Real.cos (θ + e * n.1 1) / Real.cos θ), Real.sin (θ + e * n.1 1)]
  have hmod_def : swCaseAAltRealWallModel θ θ₀ e z = swarmMeridianBExt (euc2ProdToEuc4 (u_vec, w_vec)) := by
    simp [swCaseAAltRealWallModel, z, u_vec, w_vec]
  have hz_ball4 : swCaseAAltRealWallModel θ θ₀ e z ∈ Metric.ball (0 : Euc4) 4 :=
    swCaseAAltRealWallModel_mem_ball4 θ θ₀ e z (by
      have hz0_eq : z 0 = r_u := by simp [z]
      rw [hz0_eq, abs_of_pos hr0]; exact hr32)
  have hImg_ly : swCaseAAltRealWallChart Qv l_y θ θ₀ e z ∈ (Qv.Q.cornerChart l_y).chart.imgBall :=
    (Qv.Q.cornerChart l_y).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l_y).scale_four.le
      ⟨_, Metric.ball_subset_closedBall hz_ball4, rfl⟩
  have hbB_img : ∀ (m : Qv.Q.S.κ) (p : attachingRegion),
      (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map p ∈
        (Qv.Q.cornerChart m).chart.imgBall := fun m p => by
    rw [hLift.basisB_map_eq m p, ← swarmModelMeridianB.agrees_boundary p]
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
  have hpos_sq : 0 < (Real.cos (θ + e * n.1 1) / Real.cos θ) ^ 2 :=
    sq_pos_of_pos (div_pos (swCaseAAlt_cos_pos_of_abs_lt_pi_div_two hθe_lt)
      (swCaseAAlt_cos_pos_of_abs_lt_pi_div_two hθ_lt))
  have hex := swCaseAAlt_signedWall_excess_eq (e := e) (w := w) (n₁ := n.1 1) hθ_lt
  have hw_norm_sq : ‖w_vec‖ ^ 2 =
      (w * (Real.cos (θ + e * n.1 1) / Real.cos θ)) ^ 2 + Real.sin (θ + e * n.1 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [w_vec, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp,
      Real.norm_eq_abs, sq_abs]
  have hu_norm : ‖u_vec‖ = r_u := by
    dsimp [u_vec]; rw [norm_smul, Real.norm_of_nonneg hr0.le, swCaseAAlt_norm_rotAngle2D_base, mul_one]
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨m, p, hp_eq⟩
    have hml : m = l_y := by
      by_contra hne
      exact Set.disjoint_left.mp (hCorner_pw hne) (hp_eq ▸ hbB_img m p) hImg_ly
    subst hml
    rw [hLift.basisB_map_eq m p, ← swarmModelMeridianB.agrees_boundary p] at hp_eq
    have hp_ball4 : swarmModelMeridianB.framing p.1 ∈ Metric.ball (0 : Euc4) 4 :=
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩)
    have hmod_eq : swarmMeridianBExt (euc2ProdToEuc4 (u_vec, w_vec)) =
        swarmMeridianBExt (handleToEuc4 p.1) := by
      rw [← hmod_def]
      exact (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        (Metric.ball_subset_closedBall hz_ball4) (Metric.ball_subset_closedBall hp_ball4)
        hp_eq.symm
    have hpair := (swCaseAAlt_swarmMeridianBExt_eq_handle_iff u_vec w_vec
      (by simpa [w_vec] using hw0_le4) (by simpa [w_vec] using hw1_le1) p.1).mp hmod_eq
    refine ⟨?_, ?_⟩
    · rw [← hu_norm, hpair.1]; exact mem_sphere_zero_iff_norm.mp p.2
    · have hw_le1 : ‖w_vec‖ ≤ 1 := hpair.2 ▸ mem_closedBall_zero_iff.mp p.1.2.2
      have hw_sq1 : ‖w_vec‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w_vec]
      by_contra! hgt
      have hmul := mul_pos hpos_sq (sub_pos.mpr hgt)
      linarith
  · rintro ⟨rfl, hle⟩
    have hw_sq1 : ‖w_vec‖ ^ 2 ≤ 1 := by
      have hmul := mul_nonpos_of_nonneg_of_nonpos hpos_sq.le (sub_nonpos.mpr hle)
      linarith
    have hw_le1 : ‖w_vec‖ ≤ 1 := by nlinarith [norm_nonneg w_vec]
    let p_att : attachingRegion :=
      ⟨(⟨u_vec, mem_closedBall_zero_iff.mpr hu_norm.le⟩, ⟨w_vec, mem_closedBall_zero_iff.mpr hw_le1⟩),
        mem_sphere_zero_iff_norm.mpr hu_norm⟩
    refine Set.mem_iUnion.mpr ⟨l_y, p_att, ?_⟩
    rw [hLift.basisB_map_eq l_y p_att, ← swarmModelMeridianB.agrees_boundary p_att]
    exact congrArg (Qv.Q.cornerChart l_y).chart.scaledEmbed hmod_def.symm

/-- **Exact Full Closed Normal Disc `ClosedD2` `hFiber_iff` Against Literal Full-Width `v6StepDKbB Qv`**:
For EVERY real prepared input `(Qv, hLift)` and EVERY normal disc point `n : ClosedD2`, membership of
`swCaseAAltRealWallChart Qv l_y θ θ₀ e ![r_u, w, n₀, n₁]` in `v6StepDKbB Qv` is **IDENTICALLY
EQUIVALENT** to membership of its core point `![r_u, w, 0, 0]` in `v6StepDKbB Qv`! -/
theorem swCaseAAlt_realChart_signedWall_hFiber_iff
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ θ₀ e r_u w : ℝ}
    (hθ : |θ| ≤ 3 / 4) (he : |e| ≤ 1 / 4)
    (hr0 : 0 < r_u) (hr32 : r_u ≤ 3 / 2) (hw : |w| ≤ 2)
    (n : ClosedD2) :
    swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) ∈ v6StepDKbB Qv ↔
      swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, (0 : ℝ), 0]) ∈ v6StepDKbB Qv := by
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  rw [swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw l_y hθ he hr0 hr32 hw n,
    show (WithLp.toLp 2 ![r_u, w, (0 : ℝ), 0] : Euc4) =
      WithLp.toLp 2 ![r_u, w, z0.1 0, z0.1 1] by simp [z0],
    swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw l_y hθ he hr0 hr32 hw z0]

/-- **Exterior Flank Clearance (`1 < |w| ≤ 2`) Across Full `ClosedD2` Against `v6StepDKbB Qv`**:
Both exterior flanks `1 < |w| ≤ 2` avoid `v6StepDKbB Qv` across the ENTIRE closed normal disc `ClosedD2`! -/
theorem swCaseAAlt_realChart_signedWall_flanks_clear_v6StepDKbB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ θ₀ e r_u w : ℝ}
    (hθ : |θ| ≤ 3 / 4) (he : |e| ≤ 1 / 4)
    (hr0 : 0 < r_u) (hr32 : r_u ≤ 3 / 2) (hw_gt : 1 < |w|) (hw_le : |w| ≤ 2)
    (n : ClosedD2) :
    swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) ∉ v6StepDKbB Qv := by
  rw [swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw l_y hθ he hr0 hr32 hw_le n]
  rintro ⟨_, hle⟩
  have h1 : 1 < w ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
  nlinarith [sq_nonneg (Real.sin θ)]

/-- **Instantiation at an Actual Stage-1 `.parallelTorus l_y sgn α_y ρ_y` B-Partner Hit**:
Setting `θ := Real.arcsin (-(8 * α_y))` (for ANY `|α_y| ≤ 1/16`), we get `Real.sin θ = -(8 * α_y)`
(the EXACT B-partner parallel attaching offset `w₁ = -8 α_y`), `|θ| ≤ 3/4`, and full `ClosedD2`
`hFiber_iff` against literal `v6StepDKbB Qv` in `(Qv.Q.cornerChart l_y)`! -/
theorem swCaseAAlt_realChart_actualParB_signedWall_hFiber_iff
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.C k_y).g)
    (l_y : Qv.Q.S.κ) (sgn : Bool) {α_y ρ_y : ℝ}
    (hα : |α_y| ≤ 1 / 16) (hρ0 : 0 < ρ_y) (hρ32 : ρ_y ≤ 1 / 32) (hA hB)
    (_hk : S1.kind k_y j_y = .parallelTorus l_y sgn α_y ρ_y hα hρ0 hρ32 hA hB)
    {θ₀ e r_u w : ℝ} (he : |e| ≤ 1 / 4) (hr0 : 0 < r_u) (hr32 : r_u ≤ 3 / 2) (hw : |w| ≤ 2)
    (n : ClosedD2) :
    let θ := Real.arcsin (-(8 * α_y))
    Real.sin θ = -(8 * α_y) ∧
    (swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) ∈ v6StepDKbB Qv ↔
      swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![r_u, w, (0 : ℝ), 0]) ∈ v6StepDKbB Qv) := by
  intro θ
  have hx : |-(8 * α_y)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hα
  have hsin_eq : Real.sin θ = -(8 * α_y) :=
    Real.sin_arcsin (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  have hθ34 : |θ| ≤ 3 / 4 := by
    have hsin34 : (1 / 2 : ℝ) < Real.sin (3 / 4) := by
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 4)
      linarith
    have hpi := Real.pi_gt_three
    have hlo : Real.sin (-(3 / 4)) ≤ Real.sin θ := by
      rw [Real.sin_neg, hsin_eq]; linarith [(abs_le.mp hx).1]
    have hhi : Real.sin θ ≤ Real.sin (3 / 4) := by
      rw [hsin_eq]; linarith [(abs_le.mp hx).2]
    have hmem_θ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have h1 : -(3 / 4 : ℝ) ≤ θ := by
      by_contra! hlt
      exact absurd (Real.strictMonoOn_sin hmem_θ ⟨by linarith, by linarith⟩ hlt) (not_lt.mpr hlo)
    have h2 : θ ≤ 3 / 4 := by
      by_contra! hgt
      exact absurd (Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem_θ hgt) (not_lt.mpr hhi)
    exact abs_le.mpr ⟨h1, h2⟩
  exact ⟨hsin_eq,
    swCaseAAlt_realChart_signedWall_hFiber_iff Qv hLift hCorner_pw l_y hθ34 he hr0 hr32 hw n⟩

/-- **Explicit Multi-Push Splicing via Compiled `Sub24_07A.sub24_07A_multiCrossing_baseCap_v3b_preserve`**:
Combines our real-chart `swCaseAAlt_realChart_signedWall_hFiber_iff` with compiled `Sub24_07A` to
splice `m` pairwise-disjoint localized pushes `φ i` (each agreeing inside `U i` with
`swCaseAAltRealWallChart`) with the untouched exterior off `⋃ i, U i` AND the `3/4 ≤ ‖u‖ < 1`
outer collar, producing global `3/4` outer-collar clearance + global `ClosedD2` `hFiber_iff`
against literal full-width `v6StepDKbB Qv`! -/
theorem swCaseAAlt_realChart_sub24_07A_multiPush_splice_v6StepDKbB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C C' : SmoothCap4D b)
    (m : ℕ) (φ : Fin m → SmoothDiffeo4D M) (U : Fin m → Set M)
    (hOut : ∀ p : StandardHandle, (∀ i, C.disc.framing p ∉ U i) → C'.disc.framing p = C.disc.framing p)
    (hIn : ∀ i (p : StandardHandle), C.disc.framing p ∈ U i → C'.disc.framing p = φ i (C.disc.framing p))
    (hOuter_C : ∀ (u : Euc 2) (v : ClosedD2), (3 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
    (hOuter_disj_U : ∀ (i : Fin m) (u : Euc 2) (v : ClosedD2), (3 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ U i)
    {P_ok : Euc 2 → Prop}
    (hC_clear_outside_U : ∀ (u : Euc 2), ‖u‖ < 1 → P_ok u →
      (∀ i (v : ClosedD2), C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ U i) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (ru_of w_of : Fin m → Euc 2 → ℝ)
    (hFiber_dich : ∀ (u : Euc 2), ‖u‖ < 1 → P_ok u →
      (∀ i (v : ClosedD2), C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ U i) ∨
      ∃ i : Fin m,
        0 < ru_of i u ∧ ru_of i u ≤ 3 / 2 ∧ |w_of i u| ≤ 2 ∧
        (∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ U i) ∧
        (∀ v : ClosedD2, φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) =
          swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
            (WithLp.toLp 2 ![ru_of i u, w_of i u, v.1 0, v.1 1]))) :
    (∀ (u : Euc 2) (v : ClosedD2), (3 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) ∧
    (∀ (u : Euc 2), ‖u‖ < 1 → P_ok u → ∀ v : ClosedD2,
      C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
      C'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ v6StepDKbB Qv) := by
  refine sub24_07A_multiCrossing_baseCap_v3b_preserve C C' m φ U hOut hIn
    (R_src := 3 / 4) hOuter_C hOuter_disj_U (P_ok := P_ok) ?_ ?_
  · intro u hu1 hok hAllOut v
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    exact ⟨fun h => (hC_clear_outside_U u hu1 hok hAllOut v h).elim,
      fun h => (hC_clear_outside_U u hu1 hok hAllOut z0 h).elim⟩
  · intro u hu1 hok
    rcases hFiber_dich u hu1 hok with hAllOut | ⟨i, hru0, hru32, hw2, hInU, hEqChart⟩
    · exact Or.inl hAllOut
    · refine Or.inr ⟨i, hInU, fun v => ?_⟩
      let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      rw [hEqChart v, show (0 : Euc 2) = z0.1 from rfl, hEqChart z0]
      exact swCaseAAlt_realChart_signedWall_hFiber_iff Qv hLift hCorner_pw (l_of i)
        (hθ_of i) (he_of i) hru0 hru32 hw2 v

/-- **Explicit Local-Support + `3/4 ≤ ‖u‖ < 1` Outer-Collar Gluing → `CdxAstraV3BStagePaths`**:
Given ANY Stage-2 `SmoothModelSurfaceStage4D b` `st` whose:
- thinned donor handles avoid full-width `v6StepDKbB Qv` (`hTor_clear`),
- points outside finitely many isolated support balls `closedBall (c i) (d i) ⊂ closedBall (c i) (D i) ⊂ cdxAstraV3BOpenBase g`
  (contained in `{‖u‖ < 3/4}`, hence automatically covering ALL of the `3/4 ≤ ‖u‖ < 1` outer collar!)
  avoid `v6StepDKbB Qv` across the full closed normal disc `ClosedD2` (`hOutside_full`),
- points inside each support ball `closedBall (c i) (d i)` agree with `swCaseAAltRealWallChart`
  at real corner `l_i` (`hPatch_realChart`), with a local `v6StepDKbB`-free exit (`hExit`),
unconditionally certifies ALL 4 fields of compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths st (v6StepDKbB Qv)`
(including global `hFiber_iff` on full `ClosedD2`, `hOuter_clear` on `3/4 ≤ ‖u‖ < 1`, and `hPath_clear`)! -/
theorem swCaseAAlt_realChart_localPatches_to_v3bStagePaths
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b)
    (hTor_clear : ∀ j₂ : Fin st.toThickened.genus,
      Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    {n : ℕ} (c : Fin n → Euc 2) (d D : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hIn34 : ∀ i u, u ∈ closedBall (c i) (d i) → ‖u‖ < (3 / 4 : ℝ))
    (hOutside_full : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      (∀ i, u ∉ closedBall (c i) (d i)) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
    (l_of : Fin n → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin n → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (ru_of w_of : Fin n → Euc 2 → ℝ)
    (hru_pos : ∀ i u, u ∈ closedBall (c i) (d i) → 0 < ru_of i u)
    (hru_le : ∀ i u, u ∈ closedBall (c i) (d i) → ru_of i u ≤ 3 / 2)
    (hw_le : ∀ i u, u ∈ closedBall (c i) (d i) → |w_of i u| ≤ 2)
    (hPatch_realChart : ∀ i u, u ∈ closedBall (c i) (d i) → ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i u, w_of i u, v.1 0, v.1 1]))
    (hExit : ∀ (i : Fin n) (u : Euc 2), u ∈ closedBall (c i) (d i) →
      ¬ (ru_of i u = 1 ∧ w_of i u ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1) →
      ∃ γ : C(unitInterval, Euc 2), γ 0 = u ∧
        (∀ j, γ 1 ∉ closedBall (c j) (d j)) ∧
        ∀ s : unitInterval, γ s ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧
          st.baseMap (euc2ProdToEuc4 (γ s, 0)) ∉ v6StepDKbB Qv) :
    CdxAstraV3BStagePaths st (v6StepDKbB Qv) := by
  have hFiber : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
          st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ v6StepDKbB Qv := by
    intro u hu1 hpunc v
    by_cases hex : ∃ i : Fin n, u ∈ closedBall (c i) (d i)
    · rcases hex with ⟨i, hi⟩
      let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      rw [hPatch_realChart i u hi v, show (0 : Euc 2) = z0.1 from rfl, hPatch_realChart i u hi z0]
      exact swCaseAAlt_realChart_signedWall_hFiber_iff Qv hLift hCorner_pw (l_of i)
        (hθ_of i) (he_of i) (hru_pos i u hi) (hru_le i u hi) (hw_le i u hi) v
    · push Not at hex
      let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      exact ⟨fun h => (hOutside_full u hu1 hpunc hex v h).elim,
        fun h => (hOutside_full u hu1 hpunc hex z0 h).elim⟩
  refine
    { hTor_clear := hTor_clear
      hOuter_clear := fun u v h34 hu1 => by
        have hPunc : ∀ j₂ : Fin st.toThickened.genus,
            punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖ := by
          intro j₂
          have hlt := punctureCenter_norm_add_radius_lt_quarter st.genus_pos j₂
          have htri := norm_add_le (u - punctureCenter st.toThickened.genus j₂)
            (punctureCenter st.toThickened.genus j₂)
          rw [sub_add_cancel] at htri
          linarith
        exact hOutside_full u hu1 hPunc (fun i hi => by linarith [hIn34 i u hi]) v
      hFiber_iff := hFiber
      hPath_clear := by
        let S_ok : Set (Euc 2) :=
          {u | u ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧
            st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ v6StepDKbB Qv}
        have hExitToOut : ∀ u ∈ S_ok, ∃ u' ∈ S_ok, (∀ i, u' ∉ closedBall (c i) (d i)) ∧
            JoinedIn S_ok u u' := by
          intro u hu
          by_cases hex : ∃ i : Fin n, u ∈ closedBall (c i) (d i)
          · rcases hex with ⟨i, hi⟩
            let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
            have hnot_wall : ¬ (ru_of i u = 1 ∧ w_of i u ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1) := by
              intro hwall
              apply hu.2
              change st.baseMap (euc2ProdToEuc4 (u, z0.1)) ∈ v6StepDKbB Qv
              rw [hPatch_realChart i u hi z0]
              exact (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
                (hθ_of i) (he_of i) (hru_pos i u hi) (hru_le i u hi) (hw_le i u hi) z0).mpr hwall
            obtain ⟨γ, h0, h1out, hok⟩ := hExit i u hi hnot_wall
            exact ⟨γ 1, hok 1, h1out, ⟨⟨γ, h0, rfl⟩, hok⟩⟩
          · push Not at hex
            exact ⟨u, hu, hex, JoinedIn.refl hu⟩
        intro u₀ u₁ hu₀ hu₁ h0 h1
        obtain ⟨u₀', hu₀', h0'out, hJ0⟩ := hExitToOut u₀ ⟨hu₀, h0⟩
        obtain ⟨u₁', hu₁', h1'out, hJ1⟩ := hExitToOut u₁ ⟨hu₁, h1⟩
        have hp := punctureRadius_pos st.genus_pos
        obtain ⟨α, hstart, hend, hα⟩ := s32c_puncturedDisk_path_avoiding_balls
          (fun _ => hp)
          (fun j => (punctureCenter_norm_add_radius_lt_quarter st.genus_pos j).trans (by norm_num))
          (fun _ _ hij => by linarith [punctureCenter_sep st.genus_pos hij])
          hu₀'.1.1 hu₁'.1.1 hu₀'.1.2 hu₁'.1.2
        obtain ⟨p, hp_mem⟩ := cdx24P2_joinedIn_remove_finset_balls Finset.univ c d D hd hD hRoom hSep
          ⟨⟨α, hstart, hend⟩, hα⟩ h0'out h1'out
        let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
        have hJmid : JoinedIn S_ok u₀' u₁' :=
          ⟨p, fun s => ⟨(hp_mem s).1, hOutside_full (p s) (hp_mem s).1.1
            (fun j => ((hp_mem s).1.2 j).le)
            (fun i hi => (hp_mem s).2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hi⟩)) z0⟩⟩
        obtain ⟨q, hq⟩ := (hJ0.trans hJmid).trans hJ1.symm
        exact ⟨q.toContinuousMap, q.source, q.target, hq⟩ }

end RealChartPullbackAndFiberIff

#print axioms swCaseAAltRealWallModel_contDiff
#print axioms swCaseAAlt_swarmMeridianBExt_eq_handle_iff
#print axioms swCaseAAltRealWallModel_mem_ball4
#print axioms swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff
#print axioms swCaseAAlt_realChart_signedWall_hFiber_iff
#print axioms swCaseAAlt_realChart_signedWall_flanks_clear_v6StepDKbB
#print axioms swCaseAAlt_realChart_actualParB_signedWall_hFiber_iff
#print axioms swCaseAAlt_realChart_sub24_07A_multiPush_splice_v6StepDKbB
#print axioms swCaseAAlt_realChart_localPatches_to_v3bStagePaths

end Poincare4DModern.Core
