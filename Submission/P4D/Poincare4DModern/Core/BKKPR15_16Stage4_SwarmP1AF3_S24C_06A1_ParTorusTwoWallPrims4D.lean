import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3B_ParTorusWallPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06C2_UncondStage1AllPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step C — Module 06A1: Two-Wall (`b_A ∪ b_B`) Characterizations & Punctured-Square Path
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06A1_ParTorusTwoWallPrims4D`)

Provides the exact two-wall characterizations and punctured-square path-to-seam lemma for
`b_A ∪ b_B`-free (`v0AllCapBdy Qv`-free) Stage-1 `.parallelTorus` clearing in Round 1 (`K_par = ∅`):

1. **`s24cKbA` & `s24c_v0AllCapBdy_eq_union`**: splits `v0AllCapBdy Qv = s24cKbA Qv ∪ v6StepDKbB Qv`.
2. **`s24c_exists_pinch_thresholds_ext`**: 5-threshold pinch chain `0 < α₀ < α₀' < α₁ < α_s < α₂ < 1/4`.
3. **`s24c_swarmParTorusMap_mem_meridianA_iff`, `s24c_parTorus_mem_s24cKbA_iff`,
   `s24c_parTorus_mem_v6KbB_iff`**: exact `↔` characterizations of hitting `b_A m` or `b_B m`.
4. **`s24cSafeAnchorS1` & `s24c_parTorus_punctured_square_path_to_seam`**: connects any
   `(θ₀, φ₀) ∈ torusPunctured2D` outside BOTH walls (`α₁ ≤ α_θ`, `α₁ ≤ α_φ`) to `torusPuncturedBdry`
   while staying inside `{q ∈ torusPunctured2D | α₁ ≤ α_θ(q.1) ∧ α₁ ≤ α_φ(q.2)}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Extended Pinch Thresholds & Exact `b_A` / `b_B` Wall Equivalences -/

section TwoWallExactIff

/-- Global closed union of Stage-3 A-cap attaching boundaries `⋃ m, Set.range (b_A m).map`. -/
def s24cKbA
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ m : Qv.Q.S.κ,
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map

lemma s24c_v0AllCapBdy_eq_union
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    v0AllCapBdy Qv = s24cKbA Qv ∪ v6StepDKbB Qv := by
  ext y; simp [v0AllCapBdy, s24cKbA, v6StepDKbB, Set.mem_iUnion, exists_or]

lemma s24c_exists_pinch_thresholds_ext {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ α₀ α₀' α₁ α_s α₂ : ℝ,
      0 < α₀ ∧ α₀ < α₀' ∧ α₀' < α₁ ∧ α₁ < α_s ∧ α_s < α₂ ∧ α₂ < 1 / 4 ∧
      swarmNarrowPinchAngle ρ α₀ = 1 / 10 ∧
      swarmNarrowPinchAngle ρ α₀' = 1 / 9 ∧
      swarmNarrowPinchAngle ρ α₁ = 1252 / 10000 ∧
      swarmNarrowPinchAngle ρ α_s = 1254 / 10000 ∧
      swarmNarrowPinchAngle ρ α₂ = 1256 / 10000 := by
  have hcont : Continuous (swarmNarrowPinchAngle ρ) :=
    contDiff_swarmNarrowPinchAngle.continuous.comp (continuous_const.prodMk continuous_id)
  have hsm : StrictMono (swarmNarrowPinchAngle ρ) := swarmNarrowPinchAngle_strictMono hρ0 hρ1
  have h0 : swarmNarrowPinchAngle ρ 0 = 0 := by
    rw [swarmNarrowPinchAngle_eq_mul (by norm_num)]; ring
  have hq : (1258 / 10000 : ℝ) < swarmNarrowPinchAngle ρ (1 / 4) :=
    r2b_swarmNarrowPinchAngle_quarter_gt hρ0.le hρ1
  have hpick : ∀ y : ℝ, 0 < y → y < 1258 / 10000 →
      ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ swarmNarrowPinchAngle ρ a = y := fun y hy0 hy1 =>
    intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨α₀, _, hα₀⟩ := hpick (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨α₀', _, hα₀'⟩ := hpick (1 / 9) (by norm_num) (by norm_num)
  obtain ⟨α₁, _, hα₁⟩ := hpick (1252 / 10000) (by norm_num) (by norm_num)
  obtain ⟨α_s, _, hαs⟩ := hpick (1254 / 10000) (by norm_num) (by norm_num)
  obtain ⟨α₂, _, hα₂⟩ := hpick (1256 / 10000) (by norm_num) (by norm_num)
  refine ⟨α₀, α₀', α₁, α_s, α₂,
    hsm.lt_iff_lt.mp (by rw [h0, hα₀]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₀, hα₀']; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₀', hα₁]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₁, hαs]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hαs, hα₂]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₂]; linarith),
    hα₀, hα₀', hα₁, hαs, hα₂⟩

/-- Exact `↔` characterization of `swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)` hitting
`swarmModelMeridianA.framing '' attachingRegion` (exact mirror of `r2b_swarmParTorusMap_mem_meridianB_iff`). -/
theorem s24c_swarmParTorusMap_mem_meridianA_iff (sgnV1 : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    (∃ p : attachingRegion,
        swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v) = swarmModelMeridianA.framing p.1) ↔
      ∃ s : ℝ,
        s ^ 2 + (α + ρ * stripAngle ((swarmParFlipV1 sgnV1 v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 ∧
        swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv φ.1) = rotAngle2D s torusAntiE0 ∧
        v 0 = -r2bVWall (v 1) := by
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
  have hvwall_neg : -r2bVWall (v 1) = (stripDeriv (v 1))⁻¹ := by unfold r2bVWall; ring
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
    have ht_abs : |t| ≤ 1 / 8 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg s]) (by norm_num)
    have hq1_pos : 0 < 1 + (Real.cos t + Real.sin t) / 64 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one t)).1, (abs_le.mp (Real.abs_sin_le_one t)).1]
    have hq2_pos : 0 < 1 + (Real.cos t - Real.sin t) / 64 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one t)).1, (abs_le.mp (Real.abs_sin_le_one t)).2]
    have hmf : euc4FstCLM (swarmModelMeridianA.framing p.1) =
        (1 + (Real.cos t + Real.sin t) / 64) • swarmDiskShift2D (-p.1.1.1) := by
      change euc4FstCLM (swarmMeridianAExt (handleToEuc4 p.1)) = _
      unfold swarmMeridianAExt
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, t]
    have hms : euc4SndCLM (swarmModelMeridianA.framing p.1) =
        (1 + (Real.cos t - Real.sin t) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0 := by
      change euc4SndCLM (swarmMeridianAExt (handleToEuc4 p.1)) = _
      unfold swarmMeridianAExt
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, s, t]
    have hfst : (1 + ((normalStripMap α ρ vf) 0 + (normalStripMap α ρ vf) 1) / 64) •
        swarmAngleShift2D (-swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ.1)) =
        (1 + (Real.cos t + Real.sin t) / 64) • swarmDiskShift2D (-p.1.1.1) := by
      have h0 := congrArg euc4FstCLM hp; rw [hmf] at h0
      simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
    have hsnd : (1 + ((normalStripMap α ρ vf) 0 - (normalStripMap α ρ vf) 1) / 64) •
        swarmAngleShift2D (-swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ.1)) =
        (1 + (Real.cos t - Real.sin t) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0 := by
      have h0 := congrArg euc4SndCLM hp; rw [hms] at h0
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
    have hnf : 1 + ((normalStripMap α ρ vf) 0 + (normalStripMap α ρ vf) 1) / 64 =
        1 + (Real.cos t + Real.sin t) / 64 := by
      have hn := congrArg norm hfst
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp1.le, Real.norm_of_nonneg hq1_pos.le,
        norm_swarmAngleShift2D, norm_neg, hθ''n, norm_swarmDiskShift2D, norm_neg,
        mem_sphere_zero_iff_norm.mp p.2, mul_one, mul_one] at hn
      exact hn
    have hns : 1 + ((normalStripMap α ρ vf) 0 - (normalStripMap α ρ vf) 1) / 64 =
        1 + (Real.cos t - Real.sin t) / 64 := by
      have hn := congrArg norm hsnd
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp2.le, Real.norm_of_nonneg hq2_pos.le,
        norm_swarmAngleShift2D, norm_neg, hφ''n, norm_rotAngle2D, norm_torusBaseE0, mul_one, mul_one] at hn
      exact hn
    have hvn0_eq : (normalStripMap α ρ vf) 0 = Real.cos t := by linarith
    have hvn1_eq : (normalStripMap α ρ vf) 1 = Real.sin t := by linarith
    have ht_eq : t = β := by
      have hsin_eq : Real.sin β = Real.sin t := hvn1_eq
      have hpi := Real.pi_gt_three
      exact (Real.strictMonoOn_sin.injOn
        ⟨by linarith [(abs_lt.mp hβ_abs).1], by linarith [(abs_lt.mp hβ_abs).2]⟩
        ⟨by linarith [(abs_le.mp ht_abs).1], by linarith [(abs_le.mp ht_abs).2]⟩ hsin_eq).symm
    have hv0_eq : v 0 = -r2bVWall (v 1) := by
      rw [hvwall_neg]
      change vf 0 * Real.cos β * stripDeriv (vf 1) = Real.cos t at hvn0_eq
      rw [hvf0, hsd_eq, ht_eq] at hvn0_eq
      have hmul : v 0 * stripDeriv (v 1) = 1 :=
        mul_right_cancel₀ hcos_pos.ne' (by linarith [hvn0_eq])
      exact eq_inv_of_mul_eq_one_left hmul
    have hvf0_ge : (1 / 2 : ℝ) ≤ vf 0 := by
      rw [hvf0, hv0_eq, hvwall_neg]
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [one_div]; exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hsd_b.1) (hsd_b.2.trans hsq2)
    have hdir : swarmAngleShift2D (-swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ.1)) =
        swarmAngleShift2D (rotAngle2D s torusBaseE0) := by
      rw [swarmAngleShift2D_rotBase]
      have hsnd' : (1 + (Real.cos t - Real.sin t) / 64) •
          swarmAngleShift2D (-swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ.1)) =
          (1 + (Real.cos t - Real.sin t) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0 := by
        rw [hns] at hsnd; exact hsnd
      exact smul_right_injective (Euc 2) hq2_pos.ne' hsnd'
    have hdir' := r2b_swarmAngleShift2D_injOn_sphere (by rw [norm_neg]; exact hφ''n)
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) hdir
    rw [phiPinchScale_eq_rho hvf0_ge] at hdir'
    refine ⟨s, by rw [ht_eq] at hst_sq; exact hst_sq, ?_, hv0_eq⟩
    have := congrArg Neg.neg hdir'
    rw [neg_neg] at this; rw [this]
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
  · rintro ⟨s, hsb, hφs, hv0_eq⟩
    have hvf0_ge : (1 / 2 : ℝ) ≤ vf 0 := by
      rw [hvf0, hv0_eq, hvwall_neg]
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [one_div]; exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hsd_b.1) (hsd_b.2.trans hsq2)
    set θ'' := swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ.1)
    let wA : Euc 2 := WithLp.toLp 2 ![8 * s, 8 * β]
    have hwA_mem : wA ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖wA‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : wA 0 = 8 * s := rfl
        have h1 : wA 1 = 8 * β := rfl
        rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have hsb' : s ^ 2 + β ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := hsb
        nlinarith [hsb']
      nlinarith [hsq, norm_nonneg wA]
    let p : attachingRegion :=
      ⟨(⟨θ'', mem_closedBall_zero_iff.mpr hθ''n.le⟩, ⟨wA, hwA_mem⟩), mem_sphere_zero_iff_norm.mpr hθ''n⟩
    refine ⟨p, ?_⟩
    rw [happ]
    have hvn0 : (normalStripMap α ρ vf) 0 = Real.cos β := by
      change vf 0 * Real.cos β * stripDeriv (vf 1) = Real.cos β
      rw [hvf0, hv0_eq, hvwall_neg, hsd_eq]
      have hne : stripDeriv (v 1) ≠ 0 := by linarith [hsd_b.1]
      field_simp [hne]
    have hvn1 : (normalStripMap α ρ vf) 1 = Real.sin β := rfl
    have hmf : swarmModelMeridianA.framing p.1 =
        euc2ProdToEuc4
          ((1 + (Real.cos β + Real.sin β) / 64) • swarmAngleShift2D (-θ''),
           (1 + (Real.cos β - Real.sin β) / 64) • rotAngle2D (swarmShiftAngle s) torusBaseE0) := by
      change swarmMeridianAExt (handleToEuc4 p.1) = _
      unfold swarmMeridianAExt
      have hw0 : (euc4SndCLM (handleToEuc4 p.1)) 0 / 8 = s := by
        simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p, wA]
      have hw1 : (euc4SndCLM (handleToEuc4 p.1)) 1 / 8 = β := by
        simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p, wA]
      have hu : euc4FstCLM (handleToEuc4 p.1) = θ'' := by
        simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p]
      dsimp only; rw [hw0, hw1, hu, swarmDiskShift2D_on_sphere (by rw [norm_neg]; exact hθ''n)]
    rw [hmf, phiPinchScale_eq_rho hvf0_ge, hφs, hneg_anti, swarmAngleShift2D_rotBase, hvn0, hvn1]

/-- Lifted manifold `↔` characterization of hitting `s24cKbA Qv`. -/
lemma s24c_parTorus_mem_s24cKbA_iff
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)) ∈ s24cKbA Qv ↔
      ∃ s : ℝ,
        s ^ 2 + (α + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 ∧
        swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv φ.1) = rotAngle2D s torusAntiE0 ∧
        v 0 = -r2bVWall (v 1) := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hball := (v0_cliffRhoSq_swarmParTorusMap sgn hα16 hρ0 hρ32
    (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hv0 hv1).2
  have hz4 : swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
  rw [← s24c_swarmParTorusMap_mem_meridianA_iff sgn hα0 hα200 hρ0 hρ8 θ φ hv0 hv1]
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨k, p, hp⟩
    have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p.1) := by
      rw [hLift.basisA_map_eq k p]; exact congrArg _ (swarmModelMeridianA.agrees_boundary p).symm
    have hp4 : swarmModelMeridianA.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩))
    by_cases hkm : k = m
    · subst hkm
      exact ⟨p, (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
        hz4 hp4 (hp.symm.trans hp_eq)⟩
    · exfalso
      have h1 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hz4, rfl⟩
      have h2 := (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le ⟨_, hp4, rfl⟩
      rw [← hp_eq, hp] at h2
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hkm)) h1 h2
  · rintro ⟨p, hp⟩
    refine Set.mem_iUnion.mpr ⟨m, p, ?_⟩
    rw [hLift.basisA_map_eq m p, ← swarmModelMeridianA.agrees_boundary p, hp]

/-- Lifted manifold `↔` characterization of hitting `v6StepDKbB Qv` (public export). -/
lemma s24c_parTorus_mem_v6KbB_iff
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)) ∈ v6StepDKbB Qv ↔
      ∃ s : ℝ,
        s ^ 2 + (α + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 ∧
        swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv θ.1) = rotAngle2D s torusAntiE0 ∧
        v 0 = r2bVWall (v 1) := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hball := (v0_cliffRhoSq_swarmParTorusMap sgn hα16 hρ0 hρ32
    (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hv0 hv1).2
  have hz4 : swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
  unfold r2bVWall
  rw [← r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα200 hρ0 hρ8 θ φ hv0 hv1]
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨k, p, hp⟩
    have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
      rw [hLift.basisB_map_eq k p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
    have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
    by_cases hkm : k = m
    · subst hkm
      exact ⟨p, (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
        hz4 hp4 (hp.symm.trans hp_eq)⟩
    · exfalso
      have h1 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hz4, rfl⟩
      have h2 := (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le ⟨_, hp4, rfl⟩
      rw [← hp_eq, hp] at h2
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hkm)) h1 h2
  · rintro ⟨p, hp⟩
    refine Set.mem_iUnion.mpr ⟨m, p, ?_⟩
    rw [hLift.basisB_map_eq m p, ← swarmModelMeridianB.agrees_boundary p, hp]

end TwoWallExactIff

/-! ## Section 2: Punctured-Square Path-to-Seam Avoiding BOTH Walls -/

section PuncturedSquarePath

/-- Safe anchor `θ_safe := swarmPuncDiskDiffeo2D.symm torusBaseE0` with `α = 1/2` and `‖θ_safe - e₀‖ > 1/4`. -/
def s24cSafeAnchorS1 : BoundaryS1 :=
  ⟨swarmPuncDiskDiffeo2D.toEquiv.symm torusBaseE0, by
    rw [mem_sphere_zero_iff_norm]
    have h := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm torusBaseE0)
    rw [Equiv.apply_symm_apply, norm_torusBaseE0] at h; linarith⟩

lemma s24cSafeAnchorS1_absAlpha : r2bThetaAbsAlphaClamped s24cSafeAnchorS1.1 = 1 / 2 := by
  unfold r2bThetaAbsAlphaClamped s24cSafeAnchorS1
  rw [Equiv.apply_symm_apply]
  have h1 : ¬ ((torusBaseE0 : Euc 2) 0 ≤ 0) := by simp [torusBaseE0]
  exact ite_eq_right h1

lemma s24cSafeAnchorS1_norm_sub_e0_gt_quarter : (1 / 4 : ℝ) < ‖s24cSafeAnchorS1.1 - torusBaseE0‖ := by
  by_contra hle; push Not at hle
  obtain ⟨t, ht_lo, ht_hi, ht_eq⟩ := s32c_exists_angle_boundaryS1 s24cSafeAnchorS1
  have hθ_eq : s24cSafeAnchorS1.1 = rotAngle2D t torusBaseE0 := congrArg Subtype.val ht_eq.symm
  have hdist2 : 2 - 2 * Real.cos t ≤ 1 / 16 := by
    have hsq : ‖s24cSafeAnchorS1.1 - torusBaseE0‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (s24cSafeAnchorS1.1 - torusBaseE0)]
    rw [hθ_eq, r2b_rotAngle2D_dist_sq_base] at hsq; linarith
  have habs_t : |t| ≤ 63 / 250 := by
    by_contra hgt; push Not at hgt
    have hpi := Real.pi_gt_three
    have hsin_sq : Real.sin (|t| / 2) ^ 2 = (1 - Real.cos t) / 2 := by
      have h2 := Real.cos_two_mul (|t| / 2)
      rw [show 2 * (|t| / 2) = |t| by ring, Real.cos_abs] at h2
      linarith [Real.cos_sq_add_sin_sq (|t| / 2)]
    have hsin_le : Real.sin (|t| / 2) ≤ 1 / 8 := by
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := |t| / 2) (div_nonneg (abs_nonneg t) (by norm_num))
        (by have : |t| ≤ Real.pi := abs_le.mpr ⟨ht_lo, ht_hi⟩; linarith)
      nlinarith
    have hsin_gt : (1 / 8 : ℝ) < Real.sin (|t| / 2) := by
      by_cases h1 : |t| / 2 ≤ 1
      · have hcube := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < |t| / 2)
        have hd : (|t| / 2 - (|t| / 2) ^ 3 / 6) - ((63 / 500 : ℝ) - (63 / 500 : ℝ) ^ 3 / 6) =
            (|t| / 2 - 63 / 500) * (1 - ((|t| / 2) ^ 2 + (|t| / 2) * (63 / 500) + (63 / 500) ^ 2) / 6) := by ring
        have hpos2 : (0 : ℝ) < 1 - ((|t| / 2) ^ 2 + (|t| / 2) * (63 / 500) + (63 / 500) ^ 2) / 6 := by nlinarith
        nlinarith
      · push Not at h1
        have hle_pi2 : |t| / 2 ≤ Real.pi / 2 := by
          have : |t| ≤ Real.pi := abs_le.mpr ⟨ht_lo, ht_hi⟩; linarith
        have hmon := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hle_pi2⟩ h1.le
        have hs1 : (1 / 2 : ℝ) ≤ Real.sin 1 := by
          rw [← Real.sin_pi_div_six]
          exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_lt_four])
        linarith
    linarith
  obtain ⟨hpunc, hpinch_bd⟩ := swarmPuncDiskDiffeo2D_near_baseE0 habs_t
  rw [← hθ_eq] at hpunc
  have h1 : (swarmPuncDiskDiffeo2D.toEquiv s24cSafeAnchorS1.1) 0 = 1 := by
    change (swarmPuncDiskDiffeo2D.toEquiv (swarmPuncDiskDiffeo2D.toEquiv.symm torusBaseE0)) 0 = 1
    rw [Equiv.apply_symm_apply]; simp [torusBaseE0]
  rw [hpunc] at h1
  simp only [rotAngle2D_torusBaseE0, Fin.isValue, Matrix.cons_val_zero] at h1
  set s := swarmParBeta + circlePinchAngle (1 / 64) t
  have hs_lo : Real.pi / 2 < s := by
    have := (abs_lt.mp hpinch_bd).1; dsimp only [s]; linarith [swarmParBeta_bounds.1, Real.pi_gt_three]
  have hs_hi : s < 3 * Real.pi / 2 := by
    have := (abs_lt.mp hpinch_bd).2; dsimp only [s]; linarith [swarmParBeta_bounds.2, Real.pi_gt_three]
  have hcos_neg : Real.cos s < 0 := by
    have hcos_eq := Real.cos_sub_pi s
    have hpos := Real.cos_pos_of_mem_Ioo (x := s - Real.pi) ⟨by linarith, by linarith⟩
    linarith
  linarith

/-- **Punctured-Square Path-to-Seam (`s24c_parTorus_punctured_square_path_to_seam`)**:
Any `(θ₀, φ₀) ∈ torusPunctured2D` outside BOTH walls (`α₁ ≤ α_θ(θ₀)` and `α₁ ≤ α_φ(φ₀)`)
connects inside `{q ∈ torusPunctured2D | α₁ ≤ α_θ(q.1) ∧ α₁ ≤ α_φ(q.2)}` to `torusPuncturedBdry`! -/
theorem s24c_parTorus_punctured_square_path_to_seam
    {α₁ : ℝ} (hα₁0 : 0 < α₁) (hα₁_lt : α₁ < 1 / 4)
    (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    (hθ₀ : α₁ ≤ r2bThetaAbsAlphaClamped θ₀.1)
    (hφ₀ : α₁ ≤ r2bThetaAbsAlphaClamped φ₀.1) :
    ∃ γ : C(unitInterval, BoundaryS1 × BoundaryS1),
      γ 0 = (θ₀, φ₀) ∧
      γ 1 ∈ torusPuncturedBdry ∧
      (∀ s : unitInterval, γ s ∈ torusPunctured2D ∧
        α₁ ≤ r2bThetaAbsAlphaClamped (γ s).1.1 ∧
        α₁ ≤ r2bThetaAbsAlphaClamped (γ s).2.1) := by
  have hpi := Real.pi_gt_three
  have he₀_clear : α₁ ≤ r2bThetaAbsAlphaClamped torusBaseE0 :=
    (hα₁_lt.trans (by norm_num : (1 / 4 : ℝ) < 2 / 5)).le.trans s32c_r2bThetaAbsAlphaClamped_baseE0.le
  have hsafe_clear : α₁ ≤ r2bThetaAbsAlphaClamped s24cSafeAnchorS1.1 := by
    rw [s24cSafeAnchorS1_absAlpha]; linarith
  have hsymm_norm : ∀ u : Euc 2, ‖u‖ = 1 → ‖swarmPuncDiskDiffeo2D.toEquiv.symm u‖ = 1 := fun u hu => by
    have := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm u)
    rw [Equiv.apply_symm_apply] at this; linarith
  have hrepr : ∀ u : BoundaryS1, ∃ t : ℝ, -Real.pi ≤ t ∧ t ≤ Real.pi ∧ u = r2bUnitCircle t := fun u => by
    obtain ⟨t, ht_lo, ht_hi, ht_eq⟩ := s32c_exists_angle_boundaryS1 u
    refine ⟨t, ht_lo, ht_hi, Subtype.ext ?_⟩
    ext i; fin_cases i
    · simpa [r2bUnitCircle, rotAngle2D_torusBaseE0] using (congrArg (fun v : BoundaryS1 => v.1 0) ht_eq).symm
    · simpa [r2bUnitCircle, rotAngle2D_torusBaseE0] using (congrArg (fun v : BoundaryS1 => v.1 1) ht_eq).symm
  have hangle_in : ∀ u : BoundaryS1, α₁ ≤ r2bThetaAbsAlphaClamped u.1 →
      ∃ g : ℝ, -Real.pi + α₁ ≤ g ∧ g ≤ Real.pi - α₁ ∧
        swarmPuncDiskDiffeo2D.toEquiv u.1 = rotAngle2D g torusBaseE0 := fun u hcl => by
    let v : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
      rw [mem_sphere_zero_iff_norm, norm_swarmPuncDiskDiffeo2D, norm_eq_one_of_boundaryS1 u]⟩
    obtain ⟨g, hg_lo, hg_hi, hgv⟩ := hrepr v
    have heq : swarmPuncDiskDiffeo2D.toEquiv u.1 = rotAngle2D g torusBaseE0 := congrArg Subtype.val hgv
    refine ⟨g, ?_, ?_, heq⟩
    · by_contra hlt; push Not at hlt
      have hα : |g + Real.pi| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
      have hrot : swarmPuncDiskDiffeo2D.toEquiv u.1 = rotAngle2D (g + Real.pi) torusAntiE0 := by
        rw [heq]; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_add_pi, Real.sin_add_pi]
      have ha := (r2b_absAlpha_of_rotAnti hα hrot).2
      rw [abs_of_nonneg (by linarith)] at ha; linarith
    · by_contra hlt; push Not at hlt
      have hα : |g - Real.pi| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
      have hrot : swarmPuncDiskDiffeo2D.toEquiv u.1 = rotAngle2D (g - Real.pi) torusAntiE0 := by
        rw [heq]; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_sub_pi, Real.sin_sub_pi]
      have ha := (r2b_absAlpha_of_rotAnti hα hrot).2
      rw [abs_of_nonpos (by linarith)] at ha; linarith
  have hseg_1d : ∀ u₁ u₂ : BoundaryS1,
      α₁ ≤ r2bThetaAbsAlphaClamped u₁.1 → α₁ ≤ r2bThetaAbsAlphaClamped u₂.1 →
      ∃ c : C(unitInterval, BoundaryS1), c 0 = u₁ ∧ c 1 = u₂ ∧
        ∀ s : unitInterval, α₁ ≤ r2bThetaAbsAlphaClamped (c s).1 := fun u₁ u₂ h₁ h₂ => by
    obtain ⟨g₁, hg1_lo, hg1_hi, hg1_eq⟩ := hangle_in u₁ h₁
    obtain ⟨g₂, hg2_lo, hg2_hi, hg2_eq⟩ := hangle_in u₂ h₂
    let c : C(unitInterval, BoundaryS1) :=
      ⟨fun s => ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (r2bUnitCircle ((1 - (s : ℝ)) * g₁ + (s : ℝ) * g₂)).1, by
          rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (norm_eq_one_of_boundaryS1 _)⟩,
       Continuous.subtype_mk (swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp
         (continuous_subtype_val.comp (r2bUnitCircle_continuous.comp
           (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
             (continuous_subtype_val.mul continuous_const)))))
         (fun s => by rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (norm_eq_one_of_boundaryS1 _))⟩
    refine ⟨c, Subtype.ext (by change swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D ((1 - 0) * g₁ + 0 * g₂) torusBaseE0) = u₁.1; simp [← hg1_eq]),
      Subtype.ext (by change swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D ((1 - 1) * g₁ + 1 * g₂) torusBaseE0) = u₂.1; simp [← hg2_eq]),
      fun s => ?_⟩
    set g := (1 - (s : ℝ)) * g₁ + (s : ℝ) * g₂
    have hg_lo : -Real.pi + α₁ ≤ g := by dsimp only [g]; nlinarith [s.2.1, s.2.2]
    have hg_hi : g ≤ Real.pi - α₁ := by dsimp only [g]; nlinarith [s.2.1, s.2.2]
    by_contra hlt; push Not at hlt
    obtain ⟨_, habs, hrot⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (θ := c s) (by linarith) hlt.le
    have hrot' : rotAngle2D g torusBaseE0 = rotAngle2D (r2bThetaRawAlpha (c s).1) torusAntiE0 := by
      have : swarmPuncDiskDiffeo2D.toEquiv (c s).1 = rotAngle2D g torusBaseE0 := Equiv.apply_symm_apply _ _
      rw [← this]; exact hrot
    by_cases hgn : 0 ≤ g
    · have hEq' : rotAngle2D g torusBaseE0 = rotAngle2D (Real.pi + r2bThetaRawAlpha (c s).1) torusBaseE0 := by
        rw [hrot']; ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
      have := r2b_rotAngle2D_base_eq_of_abs_sub_lt
        (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]) hEq'
      have hne : r2bThetaRawAlpha (c s).1 ≠ -α₁ := fun he => by
        have := (r2b_absAlpha_of_rotAnti (θ := c s) (by linarith) hrot).2
        rw [he, abs_neg, abs_of_pos hα₁0] at this; linarith
      exact hne (by linarith [(abs_le.mp habs).1])
    · push Not at hgn
      have hEq' : rotAngle2D g torusBaseE0 = rotAngle2D (-Real.pi + r2bThetaRawAlpha (c s).1) torusBaseE0 := by
        rw [hrot']; ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
      have := r2b_rotAngle2D_base_eq_of_abs_sub_lt
        (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]) hEq'
      have hne : r2bThetaRawAlpha (c s).1 ≠ α₁ := fun he => by
        have := (r2b_absAlpha_of_rotAnti (θ := c s) (by linarith) hrot).2
        rw [he, abs_of_pos hα₁0] at this; linarith
      exact hne (by linarith [(abs_le.mp habs).2])
  have hcat : ∀ (a b : C(unitInterval, BoundaryS1 × BoundaryS1)), a 1 = b 0 →
      ∃ c : C(unitInterval, BoundaryS1 × BoundaryS1), c 0 = a 0 ∧ c 1 = b 1 ∧
        ∀ s, c s ∈ Set.range a ∪ Set.range b := fun a b hm => by
    let t1 : unitInterval → unitInterval := fun s =>
      ⟨min 1 (2 * (s : ℝ)), le_min zero_le_one (by linarith [s.2.1]), min_le_left _ _⟩
    let t2 : unitInterval → unitInterval := fun s =>
      ⟨max 0 (2 * (s : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩
    let F : unitInterval → BoundaryS1 × BoundaryS1 := fun s => if (s : ℝ) ≤ 1 / 2 then a (t1 s) else b (t2 s)
    have hFc : Continuous F := by
      let S₁ : Set unitInterval := {s | (s : ℝ) ≤ 1 / 2}
      let S₂ : Set unitInterval := {s | 1 / 2 ≤ (s : ℝ)}
      have hcov : S₁ ∪ S₂ = Set.univ := by ext s; simp [S₁, S₂, le_total]
      rw [← continuousOn_univ, ← hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_le continuous_subtype_val continuous_const)
        (isClosed_le continuous_const continuous_subtype_val)
      · exact (a.continuous.comp ((continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _)).continuousOn.congr
          fun s hs => by dsimp only [F]; exact ite_eq_left (show (s : ℝ) ≤ 1 / 2 from hs)
      · exact (b.continuous.comp ((continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _)).continuousOn.congr
          fun s hs => by
            dsimp only [F]
            by_cases h : (s : ℝ) ≤ 1 / 2
            · rw [ite_eq_left h]
              have he : (s : ℝ) = 1 / 2 := le_antisymm h hs
              have h1 : t1 s = 1 := Subtype.ext (by simp [t1, he])
              have h2 : t2 s = 0 := Subtype.ext (by simp [t2, he])
              change a (t1 s) = b (t2 s); rw [h1, h2, hm]
            · exact ite_eq_right h
    refine ⟨⟨F, hFc⟩, ?_, ?_, fun s => ?_⟩
    · change F 0 = a 0; simp only [F, Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
      congr 1; apply Subtype.ext; simp [t1]
    · change F 1 = b 1; simp only [F, Set.Icc.coe_one, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
      congr 1; apply Subtype.ext; simp [t2]; norm_num
    · change F s ∈ _; dsimp only [F]; split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
  have hFromAnchor : ∃ γ_end : C(unitInterval, BoundaryS1 × BoundaryS1),
      γ_end 0 = (r2bBaseE0S1, s24cSafeAnchorS1) ∧ γ_end 1 ∈ torusPuncturedBdry ∧
      ∀ s : unitInterval, γ_end s ∈ torusPunctured2D ∧
        α₁ ≤ r2bThetaAbsAlphaClamped (γ_end s).1.1 ∧ α₁ ≤ r2bThetaAbsAlphaClamped (γ_end s).2.1 := by
    obtain ⟨c, hc0, hc1, hc_ok⟩ := hseg_1d s24cSafeAnchorS1 r2bBaseE0S1 hsafe_clear he₀_clear
    let distFn : unitInterval → ℝ := fun s => ‖(c s).1 - torusBaseE0‖
    have hd_cont : Continuous distFn := ((continuous_subtype_val.comp c.continuous).sub continuous_const).norm
    have hd0 : (1 / 4 : ℝ) < distFn 0 := by dsimp only [distFn]; rw [hc0]; exact s24cSafeAnchorS1_norm_sub_e0_gt_quarter
    have hd1 : distFn 1 = 0 := by dsimp only [distFn]; rw [hc1]; simp [r2bBaseE0S1]
    let Z : Set unitInterval := {s | distFn s ≤ 1 / 4}
    have hZ_cl : IsClosed Z := isClosed_le hd_cont continuous_const
    have hZ_ne : Z.Nonempty := ⟨1, by show distFn 1 ≤ 1 / 4; rw [hd1]; norm_num⟩
    have : CompactSpace unitInterval := isCompact_iff_compactSpace.mp isCompact_Icc
    obtain ⟨s_min, hs_minZ, hs_min_le⟩ := hZ_cl.isCompact.exists_isMinOn hZ_ne continuous_subtype_val.continuousOn
    have hsmin_eq : distFn s_min = 1 / 4 := by
      by_contra hne
      have hlt : distFn s_min < 1 / 4 := lt_of_le_of_ne hs_minZ hne
      let clampU : ℝ → unitInterval := fun x =>
        ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hclamp_c : Continuous clampU :=
        (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
      have hdistR_c : Continuous (distFn ∘ clampU) := hd_cont.comp hclamp_c
      have hc0' : clampU 0 = 0 := Subtype.ext (by simp [clampU])
      have hcs' : clampU (s_min : ℝ) = s_min := Subtype.ext (by
        change max 0 (min 1 (s_min : ℝ)) = s_min; rw [min_eq_right s_min.2.2, max_eq_right s_min.2.1])
      obtain ⟨x', hx'_mem, hx'_eq⟩ := intermediate_value_Icc' s_min.2.1 hdistR_c.continuousOn
        (show (1 / 4 : ℝ) ∈ Set.Icc ((distFn ∘ clampU) (s_min : ℝ)) ((distFn ∘ clampU) 0) by
          simp only [Function.comp_apply, hc0', hcs']; exact ⟨hlt.le, hd0.le⟩)
      let s' : unitInterval := ⟨x', hx'_mem.1, hx'_mem.2.trans s_min.2.2⟩
      have hcl_s' : clampU x' = s' := Subtype.ext (by
        change max 0 (min 1 x') = x'; rw [min_eq_right (hx'_mem.2.trans s_min.2.2), max_eq_right hx'_mem.1])
      have hs'_eq : distFn s' = 1 / 4 := by simpa only [Function.comp_apply, hcl_s'] using hx'_eq
      have hs'_Z : s' ∈ Z := show distFn s' ≤ 1 / 4 by rw [hs'_eq]
      have hEqs : s' = s_min := Subtype.ext (le_antisymm hx'_mem.2 (hs_min_le hs'_Z))
      rw [hEqs] at hs'_eq; linarith
    let scaleU : unitInterval → unitInterval := fun t =>
      ⟨(t : ℝ) * (s_min : ℝ), mul_nonneg t.2.1 s_min.2.1, (mul_le_of_le_one_left s_min.2.1 t.2.2).trans s_min.2.2⟩
    have hscaleU_c : Continuous scaleU := (continuous_subtype_val.mul continuous_const).subtype_mk _
    have hsc0 : scaleU 0 = 0 := Subtype.ext (zero_mul _)
    have hsc1 : scaleU 1 = s_min := Subtype.ext (one_mul _)
    let γ_end : C(unitInterval, BoundaryS1 × BoundaryS1) :=
      ⟨fun t => (r2bBaseE0S1, c (scaleU t)), continuous_const.prodMk (c.continuous.comp hscaleU_c)⟩
    refine ⟨γ_end, Prod.ext rfl (by change c (scaleU 0) = s24cSafeAnchorS1; rw [hsc0, hc0]), ?_, fun t => ?_⟩
    · change ‖(r2bBaseE0S1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(c (scaleU 1)).1 - torusBaseE0‖ ^ 2 = 1 / 16
      rw [hsc1]; change ‖(r2bBaseE0S1 : Euc 2) - torusBaseE0‖ ^ 2 + (distFn s_min) ^ 2 = 1 / 16
      simp [r2bBaseE0S1, hsmin_eq]; norm_num
    · refine ⟨?_, he₀_clear, hc_ok _⟩
      have hd_ge : (1 / 4 : ℝ) ≤ distFn (scaleU t) := by
        by_contra hlt; push Not at hlt
        have hle' : (s_min : ℝ) ≤ (scaleU t : ℝ) := hs_min_le hlt.le
        have hEqs : scaleU t = s_min := Subtype.ext (le_antisymm (mul_le_of_le_one_left s_min.2.1 t.2.2) hle')
        rw [hEqs, hsmin_eq] at hlt; exact lt_irrefl _ hlt
      change (1 / 16 : ℝ) ≤ ‖(r2bBaseE0S1 : Euc 2) - torusBaseE0‖ ^ 2 + (distFn (scaleU t)) ^ 2
      nlinarith [sq_nonneg ‖(r2bBaseE0S1 : Euc 2) - torusBaseE0‖]
  obtain ⟨γ_end, hge0, hge1, hge_ok⟩ := hFromAnchor
  have hCaseTheta : ∀ (θ₁ φ₁ : BoundaryS1), (1 / 4 : ℝ) ≤ ‖θ₁.1 - torusBaseE0‖ →
      α₁ ≤ r2bThetaAbsAlphaClamped θ₁.1 → α₁ ≤ r2bThetaAbsAlphaClamped φ₁.1 →
      ∃ γ : C(unitInterval, BoundaryS1 × BoundaryS1),
        γ 0 = (θ₁, φ₁) ∧ γ 1 ∈ torusPuncturedBdry ∧
        ∀ s, γ s ∈ torusPunctured2D ∧ α₁ ≤ r2bThetaAbsAlphaClamped (γ s).1.1 ∧
          α₁ ≤ r2bThetaAbsAlphaClamped (γ s).2.1 := fun θ₁ φ₁ hθ14 hθ₁c hφ₁c => by
    obtain ⟨c1, hc1_0, hc1_1, hc1_ok⟩ := hseg_1d φ₁ s24cSafeAnchorS1 hφ₁c hsafe_clear
    obtain ⟨c2, hc2_0, hc2_1, hc2_ok⟩ := hseg_1d θ₁ r2bBaseE0S1 hθ₁c he₀_clear
    let γ1 : C(unitInterval, BoundaryS1 × BoundaryS1) := ⟨fun s => (θ₁, c1 s), continuous_const.prodMk c1.continuous⟩
    let γ2 : C(unitInterval, BoundaryS1 × BoundaryS1) := ⟨fun s => (c2 s, s24cSafeAnchorS1), c2.continuous.prodMk continuous_const⟩
    obtain ⟨γ12, h12_0, h12_1, h12_rng⟩ := hcat γ1 γ2 (Prod.ext hc2_0.symm hc1_1)
    have hjoin : γ12 1 = γ_end 0 := by
      rw [h12_1]; change (c2 1, s24cSafeAnchorS1) = γ_end 0; rw [hc2_1, hge0]
    obtain ⟨γ, hγ0, hγ1, hγ_rng⟩ := hcat γ12 γ_end hjoin
    refine ⟨γ, hγ0.trans (h12_0.trans (Prod.ext rfl hc1_0)), hγ1.symm ▸ hge1, fun s => ?_⟩
    rcases hγ_rng s with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [← ht]; rcases h12_rng t with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu]
        exact ⟨show (1 / 16 : ℝ) ≤ ‖θ₁.1 - torusBaseE0‖ ^ 2 + ‖(c1 u).1 - torusBaseE0‖ ^ 2 by
          nlinarith [sq_nonneg ‖(c1 u).1 - torusBaseE0‖], hθ₁c, hc1_ok u⟩
      · rw [← hu]
        exact ⟨show (1 / 16 : ℝ) ≤ ‖(c2 u).1 - torusBaseE0‖ ^ 2 + ‖s24cSafeAnchorS1.1 - torusBaseE0‖ ^ 2 by
          nlinarith [s24cSafeAnchorS1_norm_sub_e0_gt_quarter, sq_nonneg ‖(c2 u).1 - torusBaseE0‖],
          hc2_ok u, hsafe_clear⟩
    · rw [← ht]; exact hge_ok t
  by_cases hθ14 : (1 / 4 : ℝ) ≤ ‖θ₀.1 - torusBaseE0‖
  · exact hCaseTheta θ₀ φ₀ hθ14 hθ₀ hφ₀
  · push Not at hθ14
    obtain ⟨t₀, ht₀_lo, ht₀_hi, ht₀_eq⟩ := hrepr θ₀
    let t_q : ℝ := Real.arccos (31 / 32)
    have htq_pos : 0 < t_q := Real.arccos_pos.mpr (by norm_num)
    have htq_le_pi : t_q ≤ Real.pi := Real.arccos_le_pi _
    have hcos_tq : Real.cos t_q = 31 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
    have habs_t0_lt : |t₀| < t_q := by
      have hsq : 2 - 2 * Real.cos t₀ < 1 / 16 := by
        have h1 : ‖θ₀.1 - torusBaseE0‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg (θ₀.1 - torusBaseE0)]
        rw [ht₀_eq, show (r2bUnitCircle t₀).1 = rotAngle2D t₀ torusBaseE0 from rfl, r2b_rotAngle2D_dist_sq_base] at h1
        linarith
      have hcos_gt : Real.cos t_q < Real.cos |t₀| := by rw [hcos_tq, Real.cos_abs]; linarith
      by_contra hge; push Not at hge
      have := Real.strictAntiOn_cos.antitoneOn ⟨htq_pos.le, htq_le_pi⟩ ⟨abs_nonneg t₀, abs_le.mpr ⟨ht₀_lo, ht₀_hi⟩⟩ hge
      linarith
    let t_end : ℝ := if 0 ≤ t₀ then t_q else -t_q
    let γ₀ : C(unitInterval, BoundaryS1 × BoundaryS1) :=
      ⟨fun s => (r2bUnitCircle ((1 - (s : ℝ)) * t₀ + (s : ℝ) * t_end), φ₀),
       (r2bUnitCircle_continuous.comp
         (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
           (continuous_subtype_val.mul continuous_const))).prodMk continuous_const⟩
    have hγ₀0 : γ₀ 0 = (θ₀, φ₀) := Prod.ext (by simp [γ₀, ht₀_eq]) rfl
    set θ₁ : BoundaryS1 := r2bUnitCircle t_end
    have hγ₀1 : γ₀ 1 = (θ₁, φ₀) := Prod.ext (by simp [γ₀, θ₁]) rfl
    have hθ₁_norm : ‖θ₁.1 - torusBaseE0‖ = 1 / 4 := by
      have hsq : ‖θ₁.1 - torusBaseE0‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        change ‖rotAngle2D t_end torusBaseE0 - torusBaseE0‖ ^ 2 = _
        rw [r2b_rotAngle2D_dist_sq_base]
        dsimp only [t_end]; split_ifs <;> (simp [hcos_tq]; norm_num)
      nlinarith [norm_nonneg (θ₁.1 - torusBaseE0)]
    have hγ₀_ok : ∀ s : unitInterval, γ₀ s ∈ torusPunctured2D ∧
        α₁ ≤ r2bThetaAbsAlphaClamped (γ₀ s).1.1 ∧ α₁ ≤ r2bThetaAbsAlphaClamped (γ₀ s).2.1 := fun s => by
      set t := (1 - (s : ℝ)) * t₀ + (s : ℝ) * t_end
      have ht_bounds : |t₀| ≤ |t| ∧ |t| ≤ t_q := by
        dsimp only [t, t_end]; split_ifs with h0
        · rw [abs_of_nonneg h0] at habs_t0_lt ⊢
          have hnn : 0 ≤ (1 - (s : ℝ)) * t₀ + (s : ℝ) * t_q := by nlinarith [s.2.1, s.2.2]
          rw [abs_of_nonneg hnn]; constructor <;> nlinarith [s.2.1, s.2.2]
        · push Not at h0
          rw [abs_of_neg h0] at habs_t0_lt ⊢
          have hnp : (1 - (s : ℝ)) * t₀ + (s : ℝ) * (-t_q) ≤ 0 := by nlinarith [s.2.1, s.2.2]
          rw [abs_of_nonpos hnp]; constructor <;> nlinarith [s.2.1, s.2.2]
      have hcos_le : Real.cos t ≤ Real.cos t₀ := by
        rw [← Real.cos_abs t, ← Real.cos_abs t₀]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg t₀, habs_t0_lt.le.trans htq_le_pi⟩
          ⟨abs_nonneg t, ht_bounds.2.trans htq_le_pi⟩ ht_bounds.1
      have hcos_ge : Real.cos t_q ≤ Real.cos t := by
        rw [← Real.cos_abs t]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg t, ht_bounds.2.trans htq_le_pi⟩
          ⟨htq_pos.le, htq_le_pi⟩ ht_bounds.2
      have hmem_s : γ₀ s ∈ torusPunctured2D := by
        change (1 / 16 : ℝ) ≤ ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 + ‖φ₀.1 - torusBaseE0‖ ^ 2
        rw [r2b_rotAngle2D_dist_sq_base]
        have hm := hmem; change (1 / 16 : ℝ) ≤ _ at hm
        rw [ht₀_eq, show (r2bUnitCircle t₀).1 = rotAngle2D t₀ torusBaseE0 from rfl, r2b_rotAngle2D_dist_sq_base] at hm
        linarith
      have hnorm_le : ‖(γ₀ s).1.1 - torusBaseE0‖ ≤ 1 / 4 := by
        have hsq : ‖(γ₀ s).1.1 - torusBaseE0‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          change ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 ≤ _
          rw [r2b_rotAngle2D_dist_sq_base, hcos_tq] at *; linarith
        nlinarith [norm_nonneg ((γ₀ s).1.1 - torusBaseE0)]
      have hcl_s : α₁ ≤ r2bThetaAbsAlphaClamped (γ₀ s).1.1 := by
        by_contra hlt; push Not at hlt
        exact absurd (s32c_norm_sub_e0_gt_quarter_of_absAlpha_lt_quarter (hlt.trans hα₁_lt)) (not_lt.mpr hnorm_le)
      exact ⟨hmem_s, hcl_s, hφ₀⟩
    have hθ₁_cl : α₁ ≤ r2bThetaAbsAlphaClamped θ₁.1 := by
      have := (hγ₀_ok 1).2.1; rwa [hγ₀1] at this
    obtain ⟨γ_rest, hr0, hr1, hr_ok⟩ := hCaseTheta θ₁ φ₀ hθ₁_norm.ge hθ₁_cl hφ₀
    obtain ⟨γ, hγ0, hγ1, hγ_rng⟩ := hcat γ₀ γ_rest (hγ₀1.trans hr0.symm)
    refine ⟨γ, hγ0.trans hγ₀0, hγ1.symm ▸ hr1, fun s => ?_⟩
    rcases hγ_rng s with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]; exact hγ₀_ok u
    · rw [← hu]; exact hr_ok u

end PuncturedSquarePath

#print axioms s24c_exists_pinch_thresholds_ext
#print axioms s24c_swarmParTorusMap_mem_meridianA_iff
#print axioms s24c_parTorus_mem_s24cKbA_iff
#print axioms s24c_parTorus_mem_v6KbB_iff
#print axioms s24c_parTorus_punctured_square_path_to_seam

end Poincare4DModern.Core
