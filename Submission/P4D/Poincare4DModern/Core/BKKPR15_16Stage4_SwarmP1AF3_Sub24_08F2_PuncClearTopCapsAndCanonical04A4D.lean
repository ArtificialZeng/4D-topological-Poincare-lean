/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F1_ClifClearStage1AndThinDonorThresh4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_04B_ConditionalMasterBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_01_DonorCapAndDoublePts4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Own-Puncture-Box-Clear Top Caps & Full Canonical `04A + Gap2 + Gap3` Package (`Sub24_08F2`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F2_PuncClearTopCapsAndCanonical04A4D`)

Closes Gap 3 (`#456/#457`) and combines it with `Sub24_08F1` (Gap 2) into a single plug-and-play
upgrade of `SwV3BSub32_04B.SwV3BSub32Canonical04AGood`:
1. **`sub24_08F2_donorPuncBox T`**: compact full-normal donor puncture box
   `(T.torusMap ∘ torusChordMap) '' {z | ‖fst z‖ ≤ 1/4 ∧ ‖snd z‖ ≤ 1}`, containing
   `H_don '' {‖q‖ ≤ 1/4 ∧ ‖v‖ ≤ 1}` for every thinning scale `0 ≤ d ≤ 1`, and proven 100% disjoint
   from `torusBasis{A,B}Map`, `sub25BInj_thinDonorBoundary`, and `thinCollarModel4D d side` via a
   uniform first-coordinate sign obstruction (`-cos(t/8) < 0 < 1 - s²/2`).
2. **`sub24_08F2_donor_topCap_v3_transport_puncClear`**: upgrades `Sub25BInj_08B`'s
   `sub25BInj_donor_topCap_v3_transport_of_parSubCap` by excluding `sub24_08F2_donorPuncBox T` from
   `V_seam`, yielding ALL 9 frozen V3 top-cap guarantees PLUS
   `Disjoint (Set.range C_ext.disc.framing) (sub24_08F2_donorPuncBox T)`.
3. **`sub24_08F2_canonical_clifClear_04A_and_puncClear_topCaps`**: 1-call master builder exporting
   `SwV3BSub32Canonical04AGood` TOGETHER WITH:
   - **Gap 2**: per-corner `b_clif l > 0` with `(R i.1).num.offset i.2 < b_clif l` so EVERY thin full
     donor (`0 ≤ d < b_clif l`, `d ≤ 1`, including `0 ≤ ‖q‖ < r_res l` and the `d = 0` pole!) clears
     ALL Stage-1 tori (`.localFill` + `.parallelTorus` necks `K_n` + bodies), `s24cLocalFillUnion S1`,
     and `outerCollar`, PLUS full `d = 1` foreign retained-base clearance!
   - **Gap 3**: every own closed top-cap framing `Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing`
     is completely disjoint from `sub24_08F2_donorPuncBox ((R i.1).torus i.2)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
open private full_clear basis_sub from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedCrossingDonors4D

/-! ## Section 1: Donor Puncture Box & Sign-Obstruction Disjointness -/

section DonorPuncBox

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}

/-- Full-normal donor puncture box `(T.torusMap ∘ torusChordMap) '' {‖q‖ ≤ 1/4, ‖v‖ ≤ 1}`. -/
def sub24_08F2_donorPuncBox
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ) : Set M :=
  (T.torusMap ∘ torusChordMap) ''
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

lemma sub24_08F2_donorPuncBox_subset_full
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ) :
    sub24_08F2_donorPuncBox T ⊆ T.torusMap '' swarmFullThickTorus4D := by
  rintro _ ⟨z, ⟨hq, hv⟩, rfl⟩
  refine ⟨torusChordMap z, ?_, rfl⟩
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
  exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hq.trans (by norm_num)) hv

lemma sub24_08F2_thinChordBox_subset_donorPuncBox
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (T.torusMap ∘ torusNormalScale d ∘ torusChordMap) ''
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆
      sub24_08F2_donorPuncBox T := by
  rintro _ ⟨z, ⟨hq, hv⟩, rfl⟩
  have hq0 : |(euc4ToEuc2Prod z).1 0| ≤ 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).1 0).trans hq).trans (by norm_num)
  have hq1 : |(euc4ToEuc2Prod z).1 1| ≤ 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).1 1).trans hq).trans (by norm_num)
  refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, d • (euc4ToEuc2Prod z).2), ?_, ?_⟩
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, d • (euc4ToEuc2Prod z).2))).1‖ ≤ 1 / 4 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, d • (euc4ToEuc2Prod z).2))).2‖ ≤ 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨hq, by rw [norm_smul, Real.norm_of_nonneg hd0]; nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]⟩
  · change T.torusMap (torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, d • (euc4ToEuc2Prod z).2))) =
      T.torusMap (torusNormalScale d (torusChordMap z))
    congr 1; unfold torusChordMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, torusNormalScale_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1) hv]

lemma sub24_08F2_donorPuncBox_isCompact
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ) :
    IsCompact (sub24_08F2_donorPuncBox T) := by
  let B : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hBcl : IsClosed B :=
    (isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
      (isClosed_le euc4SndCLM.continuous.norm continuous_const)
  have hBsub : B ⊆ Metric.closedBall (0 : Euc4) 2 := fun z ⟨hq, hv⟩ => by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : (euc4FstCLM z) 0 = z 0 := rfl; have h1 : (euc4FstCLM z) 1 = z 1 := rfl
      have h2 : (euc4SndCLM z) 0 = z 2 := rfl; have h3 : (euc4SndCLM z) 1 = z 3 := rfl
      simp only [h0, h1, h2, h3, Real.norm_eq_abs, sq_abs]; ring
    have hq' : ‖euc4FstCLM z‖ ≤ 1 / 4 := hq
    have hv' : ‖euc4SndCLM z‖ ≤ 1 := hv
    nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  have hBcpt : IsCompact B := (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hBcl hBsub
  have hCont : ContinuousOn (T.torusMap ∘ torusChordMap) B :=
    T.htor_cd.continuousOn.comp
      (SwarmV5.contDiffOn_torusChordMap.continuousOn.mono (by exact fun z hz => hz.1.trans_lt (by norm_num)))
      fun z ⟨hq, hv⟩ => T.htor_dom_full (by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hq.trans (by norm_num)) hv)
  exact hBcpt.image_of_continuousOn hCont

private lemma sub24_08F2_norm_torusAntiE0 : ‖torusAntiE0‖ = 1 := by
  have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [torusAntiE0]
  nlinarith [norm_nonneg torusAntiE0]

private lemma sub24_08F2_rotAnti_ne_chordS1 {t s : ℝ} (ht : |t| ≤ 1) (hs : |s| ≤ 1) :
    rotAngle2D ((1 / 8 : ℝ) * t) torusAntiE0 ≠ chordS1 s := by
  intro h
  have h0 := congrArg (fun u : Euc 2 => u 0) h
  simp only [rotAngle2D, torusAntiE0, chordS1, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero] at h0
  have hpi : (1 / 8 : ℝ) * t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hp := Real.two_le_pi; rcases abs_le.mp ht with ⟨h1, h2⟩; constructor <;> linarith
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * t) := Real.cos_pos_of_mem_Ioo hpi
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
  linarith

private lemma sub24_08F2_torusThick_rotAnti_not_mem_puncBox
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    (side : Bool) {dir v : Euc 2} {t : ℝ}
    (hdir : ‖dir‖ = 1) (hv : ‖v‖ ≤ 1) (ht : |t| ≤ 1) :
    let cross := rotAngle2D ((1 / 8 : ℝ) * t) torusAntiE0
    T.torusMap (torusThickMap (if side then cross else dir) (if side then dir else cross) v) ∉
      sub24_08F2_donorPuncBox T := by
  intro cross hmem
  rcases hmem with ⟨z, ⟨hq, hvz⟩, hEq⟩
  have hcross : ‖cross‖ = 1 := by dsimp only [cross]; rw [norm_rotAngle2D, sub24_08F2_norm_torusAntiE0]
  have hmem1 : torusThickMap (if side then cross else dir) (if side then dir else cross) v ∈
      swarmFullThickTorus4D := by
    cases side <;> exact ⟨_, _, v, by assumption, by assumption, hv, rfl⟩
  have hmem2 : torusChordMap z ∈ swarmFullThickTorus4D := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hq.trans (by norm_num)) hvz
  have hEq4 : torusChordMap z =
      torusThickMap (if side then cross else dir) (if side then dir else cross) v :=
    T.htor_inj_full hmem2 hmem1 hEq
  have hq0 : |(euc4ToEuc2Prod z).1 0| ≤ 1 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).1 0).trans hq).trans (by norm_num)
  have hq1 : |(euc4ToEuc2Prod z).1 1| ≤ 1 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).1 1).trans hq).trans (by norm_num)
  have hInv2 := torusThickInv_leftInverse
    (norm_chordS1 (hq0.trans (by norm_num))) (norm_chordS1 (hq1.trans (by norm_num))) hvz
  cases side
  · have hInv1 := torusThickInv_leftInverse hdir hcross hv
    have hφ : chordS1 ((euc4ToEuc2Prod z).1 1) = cross := by
      rw [← hInv2.2.1, ← hInv1.2.1]; exact congrArg torusThickInvPhi hEq4
    exact sub24_08F2_rotAnti_ne_chordS1 ht hq1 hφ.symm
  · have hInv1 := torusThickInv_leftInverse hcross hdir hv
    have hθ : chordS1 ((euc4ToEuc2Prod z).1 0) = cross := by
      rw [← hInv2.1, ← hInv1.1]; exact congrArg torusThickInvTheta hEq4
    exact sub24_08F2_rotAnti_ne_chordS1 ht hq0 hθ.symm

lemma sub24_08F2_scaledBasis_not_mem_puncBox
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (side : Bool) (p : attachingRegion) :
    T.torusMap (torusNormalScale d (if side then torusBasisBMap p else torusBasisAMap p)) ∉
      sub24_08F2_donorPuncBox T := by
  have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hp2 : ‖(p.1.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
  have ht : |(p.1.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans hp2
  have hcr : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, sub24_08F2_norm_torusAntiE0]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
    have hv1 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    rw [torusNormalScale_torusThickMap hp1 hcr hv1.le]
    exact sub24_08F2_torusThick_rotAnti_not_mem_puncBox T false hp1
      (by rw [norm_smul, Real.norm_of_nonneg hd0, hv1, mul_one]; exact hd1) ht
  · simp only [↓reduceIte, torusBasisBMap]
    have hv1 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, sub24_08F2_norm_torusAntiE0]
    rw [torusNormalScale_torusThickMap hcr hp1 hv1.le]
    exact sub24_08F2_torusThick_rotAnti_not_mem_puncBox T true hp1
      (by rw [norm_smul, Real.norm_of_nonneg hd0, hv1, mul_one]; exact hd1) ht

lemma sub24_08F2_thinCollar_disj_puncBox
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (side : Bool) :
    Disjoint
      (T.torusMap '' (thinCollarModel4D d side ''
        (thinCollarBand ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4})))
      (sub24_08F2_donorPuncBox T) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z, ⟨⟨hu1, hu54, hw⟩, _⟩, rfl⟩, rfl⟩ hmem
  unfold thinCollarModel4D at hmem
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hdir : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have hr_ge : d ≤ 1 - 4 * (1 - d) * (‖(euc4ToEuc2Prod z).1‖ - 1) := by nlinarith
  have hr_le : 1 - 4 * (1 - d) * (‖(euc4ToEuc2Prod z).1‖ - 1) ≤ 1 := by nlinarith
  have hv_unit : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1)
      (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
    rw [norm_rotAngle2D]; cases side
    · exact norm_torusBaseE0
    · exact sub24_08F2_norm_torusAntiE0
  have hv : ‖(1 - 4 * (1 - d) * (‖(euc4ToEuc2Prod z).1‖ - 1)) •
      rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1)
        (if side then torusAntiE0 else torusBaseE0)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hv_unit, mul_one]; exact hr_le
  have ht : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans hw
  exact sub24_08F2_torusThick_rotAnti_not_mem_puncBox T side hdir hv ht hmem

end DonorPuncBox

/-! ## Section 2: Puncture-Box-Clear Radial-Collar Top-Cap Transport & Family Builder -/

section PuncClearTopCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'

/-- **Puncture-Box-Clear Top-Cap Transport (`sub24_08F2_donor_topCap_v3_transport_puncClear`)**:
Upgrades `Sub25BInj_08B.sub25BInj_donor_topCap_v3_transport_of_parSubCap` by excluding compact
`sub24_08F2_donorPuncBox T` from `V_seam`, yielding ALL `CdxUltra25TopCapGood` + `D_thin` + `Z_ext` +
`doublePoints.Finite` clauses PLUS **`Disjoint (Set.range C_ext.disc.framing) (sub24_08F2_donorPuncBox T)`**! -/
theorem sub24_08F2_donor_topCap_v3_transport_puncClear
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ
      (extra05_abs_le_16_of_le hα0 hα200) hρ0 (extra05_rho_le_32_of_le hα200 hρ8))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (side : Bool)
    {b_orig : FramedDiskBoundary M Kobs}
    (hb_orig : ∀ p : attachingRegion,
      b_orig.map p = T.torusMap (if side then torusBasisBMap p else torusBasisAMap p))
    (C_par : SmoothCap4D b_orig)
    (hC_inj_outer : Set.InjOn C_par.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hC_open_disj_tor : Disjoint
      (C_par.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (T.torusMap '' modelPuncturedTorus4D))
    (hC_open_disj_punc : Disjoint
      (C_par.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (sub24_08F2_donorPuncBox T))
    (hC_dp_inner : ∀ x y : ClosedD2, x ≠ y → C_par.disc.core x = C_par.disc.core y →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2)
    (hC_fin_dp : C_par.disc.doublePoints.Finite)
    (hPar_small : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range C_par.disc.framing))
    (hPar_inner_capBdy : ∀ m : Qv.Q.S.κ,
      Disjoint (C_par.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hPar_clear_neckSlab : ∀ m : Qv.Q.S.κ,
      Disjoint (Set.range C_par.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hPar_hit_inner : ∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
      C_par.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2)
    (hPar_hit_transv : ∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
      C_par.disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1)
    (hPar_pair : ∀ m : Qv.Q.S.κ,
      Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        C_par.disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | C_par.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)))
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hT_disj_Zext : Disjoint (T.torusMap '' modelPuncturedTorus4D) Z_ext)
    (hC_open_disj_Zext : Disjoint
      (C_par.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext) :
    let b_thin := sub25BInj_thinDonorBoundary T hd0 hd1 side
    let D_thin := (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D
    ∃ C_ext : SmoothCap4D b_thin,
      CdxUltra25TopCapGood (sep := sep) C_ext ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext ∧
      C_ext.disc.doublePoints.Finite ∧
      Disjoint (Set.range C_ext.disc.framing) (sub24_08F2_donorPuncBox T) := by
  classical
  intro b_thin D_thin
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hT_eq : T.torusMap = (SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα200) hρ0 (extra05_rho_le_32_of_le hα200 hρ8)).torusMap :=
    funext T.torusMap_eq
  have hT_clear_exact (m : Qv.Q.S.κ) :
      Disjoint (T.torusMap '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    have hd := SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift m l
      (sep.M_B1 m) (sep.validMB1.hCollar m) sgn hα0 hα200 hρ0 hρ8
      (sep.validMB1.hCoreDisjPar m l sgn hα0 hα200 hρ0 hρ8).symm
    rw [← hT_eq] at hd
    exact hd.mono_left (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)
  have hT_clear_MB (m : Qv.Q.S.κ) := (hT_clear_exact m).mono_right subset_union_right
  have hT_clear_neckSlab (m : Qv.Q.S.κ) :=
    (hT_clear_exact m).mono_right (extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m))
  have hT_cpt : IsCompact (T.torusMap '' modelPuncturedTorus4D) :=
    s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn (T.htor_cd.continuousOn.mono T.htor_dom)
  have hT_small : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (T.torusMap '' modelPuncturedTorus4D) :=
    (hasControlDiameter_mono_radius (fun t => stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t)
      T.small).mono (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)
  have hMeetCT : (Set.range C_par.disc.framing ∩ T.torusMap '' modelPuncturedTorus4D).Nonempty := by
    let p0 : attachingRegion := ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine ⟨b_orig.map p0, ⟨p0.1, C_par.disc.agrees_boundary p0⟩, ?_⟩
    rw [hb_orig p0]; cases side
    · exact ⟨_, (torusBasis_mem_and_not_bdry.1 p0).1, rfl⟩
    · exact ⟨_, (torusBasis_mem_and_not_bdry.2 p0).1, rfl⟩
  have hWhit_le_Cap (t : HalfLine) : extra05_r1WhitRadius η_fill t ≤ (1 / 2 : ℝ) * extra05_r1CapRadius η_fill t := by
    rw [extra05E_r1WhitRadius_eq_div, extra05E_r1CapRadius_eq_div]
    linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]
  have hEta_le_Cap (t : HalfLine) : stage4TwoRoundEta_v4 η_fill t ≤ (1 / 1000 : ℝ) * extra05_r1CapRadius η_fill t := by
    have h1 := extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t
    have h2 : extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t :=
      extra05_r1Whit_le_r1Cap η_fill t
    linarith
  obtain ⟨V_ctrl, hVctrl_open, hVctrl_sub, hVctrl_small⟩ :=
    s2b_exists_open_nhd_controlDiam P.continuous_r
      ((isCompact_range C_par.disc.framing.continuous).union hT_cpt)
      (extra05E_hasControlDiameter_union_weighted (extra05E_r1CapRadius_one_lipschitz η_fill)
        (by norm_num) (by norm_num) hWhit_le_Cap hEta_le_Cap (by norm_num) hPar_small hT_small hMeetCT)
  let Z_ns := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_MB := ⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core
  have hZns_cl : IsClosed Z_ns := (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hZMB_cl : IsClosed Z_MB :=
    ((s2b_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed
  let Z_forbid := ((Kobs ∪ Z_ext) ∪ (Z_ns ∪ Z_MB)) ∪ sub24_08F2_donorPuncBox T
  have hZforbid_cl : IsClosed Z_forbid :=
    ((Qv.Q.S.isClosed_obstacleW.union hZext_cl).union (hZns_cl.union hZMB_cl)).union
      (sub24_08F2_donorPuncBox_isCompact T).isClosed
  let V_seam := V_ctrl \ Z_forbid
  have hBorig_sub_tor : Set.range b_orig.map ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨p, rfl⟩; rw [hb_orig p]; cases side
    · exact ⟨_, (torusBasis_mem_and_not_bdry.1 p).1, rfl⟩
    · exact ⟨_, (torusBasis_mem_and_not_bdry.2 p).1, rfl⟩
  have hSeam_V : Set.range b_orig.map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    have hyT := hBorig_sub_tor ⟨p, rfl⟩
    refine ⟨hVctrl_sub (Or.inr hyT), ?_⟩
    rintro (((hK | hE) | (hN | hB)) | hP)
    · exact disjoint_left.mp T.disjoint_obstacle
        (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hyT) hK
    · exact disjoint_left.mp hT_disj_Zext hyT hE
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hN; exact disjoint_left.mp (hT_clear_neckSlab m) hyT hm
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hB; exact disjoint_left.mp (hT_clear_MB m) hyT hm
    · rw [hb_orig p] at hP
      have h1 : torusNormalScale 1 (if side then torusBasisBMap p else torusBasisAMap p) =
          (if side then torusBasisBMap p else torusBasisAMap p) := by
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
          rw [torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp p.2)
            (by rw [norm_rotAngle2D, sub24_08F2_norm_torusAntiE0])
            (by rw [norm_rotAngle2D, norm_torusBaseE0]), one_smul]
        · simp only [↓reduceIte, torusBasisBMap]
          rw [torusNormalScale_torusThickMap
            (by rw [norm_rotAngle2D, sub24_08F2_norm_torusAntiE0])
            (mem_sphere_zero_iff_norm.mp p.2)
            (by rw [norm_rotAngle2D, sub24_08F2_norm_torusAntiE0]), one_smul]
      rw [← h1] at hP
      exact sub24_08F2_scaledBasis_not_mem_puncBox T zero_le_one le_rfl side p hP
  obtain ⟨C_ext, hInner_eq, hInner_germ, hOuter_sub, hOpenDisjDthin, hDP_eq⟩ :=
    sub25BInj_donor_extendCapByRadialCollar_exactInner T hd0 hd1 side hb_orig C_par
      hC_inj_outer hC_open_disj_tor hC_dp_inner V_seam (hVctrl_open.sdiff hZforbid_cl)
      (disjoint_left.mpr fun _ h hK => h.2 (Or.inl (Or.inl (Or.inl hK)))) hSeam_V
  have hCollar_sub_tor :
      T.torusMap '' (thinCollarModel4D d side ''
        (thinCollarBand ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4})) ⊆
      T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, thinCollarModel4D_mem_torus hd0 hd1 side hw.1.1 hw.1.2.1 hw.1.2.2, rfl⟩
  have hDthin_sub_tor : D_thin ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨_, torusNormalScale_mem_torus hd0 hd1.le hw, rfl⟩
  have hFram_Vctrl : Set.range C_ext.disc.framing ⊆ V_ctrl := by
    rintro _ ⟨p, rfl⟩
    by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
    · rw [hInner_eq p h1]; exact hVctrl_sub (Or.inl ⟨p, rfl⟩)
    · push Not at h1
      by_cases h2 : (p.1 : Euc2) ∈ OpenD2
      · rcases hOuter_sub p h1.le h2 with ⟨u, _, _, hEq⟩ | (hT | hV)
        · rw [hEq]; exact hVctrl_sub (Or.inl ⟨(u, p.2), rfl⟩)
        · exact hVctrl_sub (Or.inr (hCollar_sub_tor hT))
        · exact hV.1
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => h2 (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        rw [C_ext.disc.agrees_boundary q]
        exact hVctrl_sub (Or.inr (hDthin_sub_tor (sub25BInj_thinDonorBoundary_range_subset T hd0 hd1 side ⟨q, rfl⟩)))
  have hCore_in_eq (u : ClosedD2) (hu : ‖(u : Euc2)‖ ≤ 1 / 2) : C_ext.disc.core u = C_par.disc.core u :=
    hInner_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu
  have hOuterCore_sub (u : ClosedD2) (hu : 1 / 2 ≤ ‖(u : Euc2)‖) :
      C_ext.disc.core u ∈ (C_par.disc.core '' {v : ClosedD2 | 1 / 2 ≤ ‖(v : Euc2)‖}) ∪
        (T.torusMap '' modelPuncturedTorus4D) ∪ V_seam := by
    by_cases hopen : (u : Euc2) ∈ OpenD2
    · let pu : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rcases hOuter_sub pu hu hopen with ⟨v, hv_ge, _, hEq⟩ | (hT | hV)
      · exact Or.inl (Or.inl ⟨v, hv_ge, hEq.symm⟩)
      · exact Or.inl (Or.inr (hCollar_sub_tor hT))
      · exact Or.inr hV
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
        (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      change C_ext.disc.framing q.1 ∈ _
      rw [C_ext.disc.agrees_boundary q]
      exact Or.inl (Or.inr (hDthin_sub_tor (sub25BInj_thinDonorBoundary_range_subset T hd0 hd1 side ⟨q, rfl⟩)))
  have hTop_hit_inner (m : Qv.Q.S.κ) (u v : ClosedD2)
      (hEq : C_ext.disc.core u = (sep.M_B1 m).disc.core v) :
      ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2 := by
    have hu_lt : ‖(u : Euc2)‖ < 1 / 2 := by
      by_contra hu_ge; push Not at hu_ge
      rcases hOuterCore_sub u hu_ge with (⟨u', hu'_ge, hu'Eq⟩ | hT) | hV
      · change 1 / 2 ≤ ‖(u' : Euc2)‖ at hu'_ge
        linarith [(hPar_hit_inner m u' v (hu'Eq.trans hEq)).1]
      · exact disjoint_left.mp (hT_clear_MB m) hT ⟨v, hEq.symm⟩
      · exact hV.2 (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m, v, hEq.symm⟩))))
    rw [hCore_in_eq u hu_lt.le] at hEq
    exact hPar_hit_inner m u v hEq
  have hSign_eq (m : Qv.Q.S.κ) (u v : ClosedD2) (hu : ‖(u : Euc2)‖ < 1 / 2) :
      manifoldTransverseSign4D P.orient (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 =
      manifoldTransverseSign4D P.orient (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 :=
    SwarmV5.swarm_sign_congr_germ P.orient (hInner_germ u hu) Filter.EventuallyEq.rfl
  refine ⟨C_ext, ⟨hVctrl_small.mono hFram_Vctrl, ?_, ?_, hTop_hit_inner, ?_, ?_⟩,
    hOpenDisjDthin, ?_, by rw [hDP_eq]; exact hC_fin_dp, ?_⟩
  · intro m; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hm
    rw [hCore_in_eq u hu.le] at hm; exact disjoint_left.mp (hPar_inner_capBdy m) ⟨u, hu, rfl⟩ hm
  · intro m; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
    by_cases hu : ‖(u : Euc2)‖ < 1 / 2
    · rw [hCore_in_eq u hu.le] at hm; exact disjoint_left.mp (hPar_clear_neckSlab m) ⟨u, rfl⟩ hm
    · rcases hOuterCore_sub u (not_lt.mp hu) with (⟨v, _, hEq⟩ | hT) | hV
      · exact disjoint_left.mp (hPar_clear_neckSlab m) ⟨v, hEq⟩ hm
      · exact disjoint_left.mp (hT_clear_neckSlab m) hT hm
      · exact hV.2 (Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨m, hm⟩))))
  · intro m u v hEq
    have hu_lt := (hTop_hit_inner m u v hEq).1
    have hPar_eq := (hCore_in_eq u hu_lt.le).symm.trans hEq
    have hPar_nz := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
      ((C_par.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hPar_eq.trans ((sep.M_B1 m).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mpr
      (hPar_hit_transv m u v hPar_eq)
    rw [← hSign_eq m u v hu_lt] at hPar_nz
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
      ((C_ext.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hEq.trans ((sep.M_B1 m).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mp hPar_nz
  · intro m
    obtain ⟨A_par⟩ := hPar_pair m
    let S_par : Set (ClosedD2 × ClosedD2) := {p | C_par.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
    let S_ext : Set (ClosedD2 × ClosedD2) := {p | C_ext.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
    have hSet_eq : S_par = S_ext := by
      ext p; constructor
      · intro hp; show C_ext.disc.core p.1 = (sep.M_B1 m).disc.core p.2
        rw [hCore_in_eq p.1 (hPar_hit_inner m p.1 p.2 hp).1.le]; exact hp
      · intro hp; show C_par.disc.core p.1 = (sep.M_B1 m).disc.core p.2
        rw [← hCore_in_eq p.1 (hTop_hit_inner m p.1 p.2 hp).1.le]; exact hp
    let e : S_par ≃ S_ext :=
      { toFun := fun p => ⟨p.1, hSet_eq ▸ p.2⟩, invFun := fun p => ⟨p.1, hSet_eq.symm ▸ p.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hsgn (p : S_par) :
        manifoldTransverseSign4D P.orient (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc)
          (e p).1.1.1 (e p).1.2.1 =
        manifoldTransverseSign4D P.orient (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc)
          p.1.1.1 p.1.2.1 :=
      hSign_eq m p.1.1 p.1.2 (hPar_hit_inner m p.1.1 p.1.2 p.2).1
    let B_fin : SwarmV5.SwarmFiniteOppositePairing S_ext
        (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D C_ext.disc)
          (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1) :=
      A_par.toSwarmFiniteOppositePairing.transport e hsgn
    refine ⟨{ toSwarmFiniteOppositePairing := B_fin, hit := fun p => p.2, fill := fun y => ?_ }⟩
    let p := e.symm y
    obtain ⟨F, hF, hFC, hFS⟩ := A_par.fill p
    obtain ⟨hx1, hy1⟩ := hTop_hit_inner m p.1.1 p.1.2 (e p).2
    obtain ⟨hx2, hy2⟩ := hTop_hit_inner m (A_par.inv p).1.1 (A_par.inv p).1.2 (e (A_par.inv p)).2
    have hloop := SwarmV5.swarm_whitneySegLoop_eq_of_central
      (fun u hu => (hCore_in_eq u hu).symm) (fun _ _ => rfl)
      hx1.le hx2.le hy1.le hy2.le (A_par.hit p) (A_par.hit (A_par.inv p)) (e p).2 (e (A_par.inv p)).2
    exact ⟨F, fun z => by rw [hF z, hloop]; rfl, hFC, hFS⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hZ
    by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
    · rw [hInner_eq p h1] at hZ; exact disjoint_left.mp hC_open_disj_Zext ⟨p, hp_open, rfl⟩ hZ
    · push Not at h1
      rcases hOuter_sub p h1.le hp_open with ⟨u, _, hu_open, hEq⟩ | (hT | hV)
      · rw [hEq] at hZ; exact disjoint_left.mp hC_open_disj_Zext ⟨(u, p.2), hu_open, rfl⟩ hZ
      · exact disjoint_left.mp hT_disj_Zext (hCollar_sub_tor hT) hZ
      · exact hV.2 (Or.inl (Or.inl (Or.inr hZ)))
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hP
    by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
    · rw [hInner_eq p h1] at hP
      exact disjoint_left.mp hC_open_disj_punc
        ⟨p, mem_ball_zero_iff.mpr (h1.trans_lt (by norm_num)), rfl⟩ hP
    · push Not at h1
      by_cases h2 : (p.1 : Euc2) ∈ OpenD2
      · rcases hOuter_sub p h1.le h2 with ⟨u, _, hu_open, hEq⟩ | (hT | hV)
        · rw [hEq] at hP; exact disjoint_left.mp hC_open_disj_punc ⟨(u, p.2), hu_open, rfl⟩ hP
        · exact disjoint_left.mp (sub24_08F2_thinCollar_disj_puncBox T hd0 hd1 side) hT hP
        · exact hV.2 (Or.inr hP)
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => h2 (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        rw [C_ext.disc.agrees_boundary q] at hP
        exact sub24_08F2_scaledBasis_not_mem_puncBox T hd0.le hd1.le side q hP

/-- Generalized family top-cap builder (`sub24_08F2_family_reservedDonor_topCaps_puncClear_all`):
exact upgrade of `SwPosGenus_01.swPosGenus_family_reservedDonor_topCaps_clear_all` ALSO guaranteeing
`Disjoint (Set.range C_ext.disc.framing) (sub24_08F2_donorPuncBox (T i))`! -/
theorem sub24_08F2_family_reservedDonor_topCaps_puncClear_all
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c)
    (hM1_inner_clear_narrowC : ∀ l : Qv.Q.S.κ,
      Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        (sub24NarrowClosedShellUnionC Qv c) ∧
      Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        (sub24NarrowClosedShellUnionC Qv c))
    (hMA1_dp_inner : ∀ (l : Qv.Q.S.κ) (u v : ClosedD2), u ≠ v →
      (sep.M_A1 l).disc.core u = (sep.M_A1 l).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2)
    (hMA1_self_transv : ∀ (l : Qv.Q.S.κ) (u v : ClosedD2), u ≠ v →
      (sep.M_A1 l).disc.core u = (sep.M_A1 l).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (sep.M_A1 l).disc) (discCoreMap4D (sep.M_A1 l).disc) u.1 v.1)
    {Z_bodies : Set M} (hZb_cl : IsClosed Z_bodies)
    (hM1_clear_Zb : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range (sep.M_A1 l).disc.core) Z_bodies ∧
      Disjoint (Set.range (sep.M_B1 l).disc.core) Z_bodies) :
    ∃ α_top : Qv.Q.S.κ → ℝ, (∀ l, 0 < α_top l ∧ α_top l ≤ 1 / 200) ∧
      ∀ {ι_d : Type}
        (l : ι_d → Qv.Q.S.κ) (sgn : ι_d → Bool) (α ρ d : ι_d → ℝ)
        (_hα0 : ∀ i, 0 < α i) (_hα_lt : ∀ i, α i < α_top (l i))
        (hρ0 : ∀ i, 0 < ρ i) (_hρ8 : ∀ i, ρ i ≤ α i / 8)
        (hα16 : ∀ i, |α i| ≤ 1 / 16) (hρ32 : ∀ i, ρ i ≤ 1 / 32)
        (hd0 : ∀ i, 0 < d i) (hd1 : ∀ i, d i < 1)
        (T : ∀ i, SwarmV5.SwarmLiftedParallelTorus Qv (l i) (sgn i) (α i) (ρ i) (hα16 i) (hρ0 i) (hρ32 i))
        (_hPW : Pairwise (Disjoint on fun i => (T i).torusMap '' swarmFullThickTorus4D))
        (_hLF : LocallyFinite (fun i => (T i).torusMap '' swarmFullThickTorus4D))
        (_hT_Zb : ∀ i, Disjoint ((T i).torusMap '' modelPuncturedTorus4D) Z_bodies),
        ∀ (i : ι_d) (side : Bool),
          let D_thin := ((T i).torusMap ∘ torusNormalScale (d i)) '' modelPuncturedTorus4D
          ∃ C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary (T i) (hd0 i) (hd1 i) side),
            CdxUltra25TopCapGood (sep := sep) C_ext ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_bodies ∧
            (∀ j : ι_d, j ≠ i →
              Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
                ((T j).torusMap '' swarmFullThickTorus4D)) ∧
            C_ext.disc.doublePoints.Finite ∧
            Disjoint (Set.range C_ext.disc.framing) (sub24_08F2_donorPuncBox (T i)) := by
  classical
  have hCorner_pw := hFull.cornerChart_imgBall_pairwise_disjoint
  obtain ⟨ε_tr, hεtr, hTransfer⟩ :=
    extra05E_parSubCap_simultaneous_transfer sep.M_A1 sep.M_B1 P.orient P.continuous_r P.proper_r
      (v0Stage4Obs_isClosed Qv hLift) (extra05_r1CapRadius η_fill)
      (s2b_sep_MA1_lf sep) (s2b_sep_MB1_lf sep) sep.hM1_hit_inner sep.hM1_hit_transv
      (fun l k isB => ⟨(sep.hM1_pair l k isB).choose⟩)
  choose δ_M1 hδM10 _ hδM1_half hδM1_Bns hδM1_Zb using
    swPosGenus_M1_half_offset_thresholds_clear_bodies (sep := sep) hFull c hM1_inner_clear_narrowC
      hZb_cl hM1_clear_Zb
  choose ε_dpA hεdpA0 _ hdpA using fun l => swPosGenus_parSubCap_dp_inner_and_fin P.orient (sep.M_A1 l)
    (hMA1_dp_inner l) (hMA1_self_transv l) (sep.hMA1_finDP l)
  choose ε_dpB hεdpB0 _ hdpB using fun l => swPosGenus_parSubCap_dp_inner_and_fin P.orient (sep.M_B1 l)
    (fun u v hne => sep.hM1_hit_inner l l true u v (by simp [hne]))
    (fun u v hne => sep.hM1_hit_transv l l true u v (by simp [hne]))
    ((sep.hM1_pair l l true).choose.finite.subset fun p hp => ⟨by simp [hp.1], hp.2⟩)
  let α_top (l : Qv.Q.S.κ) : ℝ :=
    min (1 / 200) (min (min (ε_tr l / 16) (δ_M1 l / 16))
      (min (outCaps.toF3S2.deltaInjA l / 16) (min (ε_dpA l / 16) (ε_dpB l / 16))))
  have hα_top_bounds (l : Qv.Q.S.κ) : 0 < α_top l ∧ α_top l ≤ 1 / 200 :=
    ⟨lt_min (by norm_num) (lt_min (lt_min (by linarith [(hεtr l).1]) (by linarith [hδM10 l]))
      (lt_min (by linarith [outCaps.toF3S2.deltaInjA_pos l]) (lt_min (by linarith [hεdpA0 l]) (by linarith [hεdpB0 l])))),
     min_le_left _ _⟩
  refine ⟨α_top, hα_top_bounds, fun l sgn α ρ d hα0 hα_lt hρ0 hρ8 hα16 hρ32 hd0 hd1 T hPW hLF hT_Zb i side => ?_⟩
  let Z_other : Set M := ⋃ j : {j : _ // j ≠ i}, (T j.1).torusMap '' swarmFullThickTorus4D
  have hZother_cl : IsClosed Z_other := by
    refine (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun j => ?_
    dsimp only [Function.comp_apply]
    exact (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      ((T j.1).htor_cd.continuousOn.mono (T j.1).htor_dom_full)).isClosed
  have hZother_sub : Z_other ⊆ sub24NarrowClosedShellUnionC Qv c := by
    rintro _ hy; rcases Set.mem_iUnion.mp hy with ⟨j, z, hz, rfl⟩
    rw [(T j.1).torusMap_eq]
    exact Set.mem_iUnion.mpr ⟨l j.1, swarmParTorusMap (sgn j.1) (α j.1) (ρ j.1) z,
      sub24_parTorus_subset_narrowClosedShellC hc (sgn j.1) (hα0 j.1)
        ((hα_lt j.1).le.trans (hα_top_bounds (l j.1)).2) (hρ0 j.1) (hρ8 j.1) ⟨z, hz, rfl⟩, rfl⟩
  let Z_obs := Z_bodies ∪ Z_other
  have hZobs_cl : IsClosed Z_obs := hZb_cl.union hZother_cl
  have hZobs_sub : Z_obs ⊆ Z_bodies ∪ sub24NarrowClosedShellUnionC Qv c := union_subset_union_right _ hZother_sub
  have hT_disj_Zobs : Disjoint ((T i).torusMap '' modelPuncturedTorus4D) Z_obs :=
    (hT_Zb i).union_right (disjoint_iUnion_right.mpr fun j =>
      (hPW j.2.symm).mono_left (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
  have hα200 : α i ≤ 1 / 200 := (hα_lt i).le.trans (hα_top_bounds (l i)).2
  have hA8 : |8 * α i| ≤ 1 / 2 := extra05E_abs_eight_le_half (hα16 i)
  have hB8 : |-(8 * α i)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half (hα16 i)
  have h8α_tr : |8 * α i| < ε_tr (l i) := by
    rw [abs_of_pos (by linarith [hα0 i])]
    have h1 : α_top (l i) ≤ ε_tr (l i) / 16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith [hα_lt i, (hεtr (l i)).1]
  have h9α_M1 : 8 * α i + ρ i < δ_M1 (l i) := by
    have h1 : α_top (l i) ≤ δ_M1 (l i) / 16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith [hα_lt i, hρ8 i, hδM10 (l i)]
  have h9α_injA : |8 * α i| + ρ i ≤ outCaps.toF3S2.deltaInjA (l i) := by
    rw [abs_of_pos (by linarith [hα0 i])]
    have h1 : α_top (l i) ≤ outCaps.toF3S2.deltaInjA (l i) / 16 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [hα_lt i, hρ8 i, outCaps.toF3S2.deltaInjA_pos (l i)]
  have h8α_dpA : |8 * α i| < ε_dpA (l i) := by
    rw [abs_of_pos (by linarith [hα0 i])]
    have h1 : α_top (l i) ≤ ε_dpA (l i) / 16 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [hα_lt i, hεdpA0 (l i)]
  have h8α_dpB : |-(8 * α i)| < ε_dpB (l i) := by
    rw [abs_neg, abs_of_pos (by linarith [hα0 i])]
    have h1 : α_top (l i) ≤ ε_dpB (l i) / 16 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [hα_lt i, hεdpB0 (l i)]
  have hT_full_sub_nar : (T i).torusMap '' swarmFullThickTorus4D ⊆ sub24NarrowClosedShellUnionC Qv c := by
    rintro _ ⟨z, hz, rfl⟩; rw [(T i).torusMap_eq]
    exact Set.mem_iUnion.mpr ⟨l i, swarmParTorusMap (sgn i) (α i) (ρ i) z,
      sub24_parTorus_subset_narrowClosedShellC hc (sgn i) (hα0 i) hα200 (hρ0 i) (hρ8 i) ⟨z, hz, rfl⟩, rfl⟩
  have hT_sub_nar : (T i).torusMap '' modelPuncturedTorus4D ⊆ sub24NarrowClosedShellUnionC Qv c :=
    (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D).trans hT_full_sub_nar
  have hPunc_sub_nar : sub24_08F2_donorPuncBox (T i) ⊆ sub24NarrowClosedShellUnionC Qv c :=
    (sub24_08F2_donorPuncBox_subset_full (T i)).trans hT_full_sub_nar
  have hCapA_outer_clear_nar : ∀ (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
      (outCaps.toF3S2.clean.capA (l i)).disc.framing p ∉ sub24NarrowClosedShellUnionC Qv c := by
    intro p hp_ge hp_open hmem
    rcases Set.mem_iUnion.mp (sub24_narrowClosedShellUnionC_sub_shell Qv c hmem) with ⟨m, z, hz, hzEq⟩
    by_cases hlm : l i = m
    · rw [← hlm] at hzEq
      rcases s24cParTorusShell_sub_carrier Qv hLift (l i) ⟨z, hz, hzEq⟩ with hB | hP
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body (l i)) ⟨p, hp_open, rfl⟩ hB
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc (l i) (l i)) ⟨p, rfl⟩ hP
    · exact disjoint_left.mp (hCorner_pw hlm) (outCaps.toF3S2.capA_outer_mem_imgBall (l i) p hp_ge)
        ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz)), hzEq⟩)
  have hCapB_outer_clear_nar : ∀ (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
      (outCaps.toF3S2.clean.capB (l i)).disc.framing p ∉ sub24NarrowClosedShellUnionC Qv c := by
    intro p hp_ge hp_open hmem
    rcases Set.mem_iUnion.mp (sub24_narrowClosedShellUnionC_sub_shell Qv c hmem) with ⟨m, z, hz, hzEq⟩
    by_cases hlm : l i = m
    · rw [← hlm] at hzEq
      rcases s24cParTorusShell_sub_carrier Qv hLift (l i) ⟨z, hz, hzEq⟩ with hB | hP
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body (l i)) ⟨p, hp_open, rfl⟩ hB
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc (l i) (l i)) ⟨p, rfl⟩ hP
    · have h1 : (outCaps.toF3S2.clean.capB (l i)).disc.framing p ∈ (Qv.Q.cornerChart (l i)).chart.imgBall := by
        rw [outCaps.toF3S2.clean.capB_outer_eq (l i) p hp_ge]
        exact (Qv.Q.cornerChart (l i)).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart (l i)).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩
      exact disjoint_left.mp (hCorner_pw hlm) h1
        ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz)), hzEq⟩)
  cases side
  · let CA := (sep.M_A1 (l i)).swarmParSubCap (sgn i) hA8 (hρ0 i) (hρ32 i)
    have hTrA (m : Qv.Q.S.κ) :=
      (hTransfer (l i) m (sgn i) hA8 (hρ0 i) (hρ32 i)
        (by rw [abs_of_pos (by linarith [hα0 i])]; linarith [hρ8 i, hα0 i, hα200]) h8α_tr).1
    have hCA_open_disj_nar : Disjoint
        (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (sub24NarrowClosedShellUnionC Qv c) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hnar
      obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_A1 (l i)) (sgn i) hA8 (hρ0 i) (hρ32 i) p
      rw [hF] at hnar
      by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
      · exact (hδM1_half (l i) u' (hn ▸ h1) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith [hα0 i])]; exact h9α_M1))).2.2.1 hnar
      · push Not at h1; rw [sep.hMA1_collar (l i) (u', w') (hn ▸ h1.le)] at hnar
        exact hCapA_outer_clear_nar (u', w') (hn ▸ h1.le) (mem_ball_zero_iff.mpr (hn.symm ▸ mem_ball_zero_iff.mp hp_open)) hnar
    obtain ⟨C_ext, hGood, hDthin, hObs, hFin, hPunc⟩ :=
      sub24_08F2_donor_topCap_v3_transport_puncClear (sep := sep) (hα0 i) hα200 (hρ0 i) (hρ8 i) (T i) (hd0 i) (hd1 i) false
        (fun p => by
          change ((preparedCapBoundary (Qv.Q.transverseSurface (l i)) (extra05_capAIdx Qv (l i))).swarmParSubDisc
            (sgn i) hA8 (hρ0 i) (hρ32 i)).map p = (T i).torusMap (torusBasisAMap p)
          rw [(T i).basisA_eq p]
          exact (((Qv.capSmooth (l i) (extra05_capAIdx Qv (l i))).swarmParSubCap (sgn i) hA8 (hρ0 i) (hρ32 i)).disc.agrees_boundary p).symm)
        CA
        (swPosGenus_parSubCap_injOn_outer (sep.M_A1 (l i)) (fun p₁ hp₁ p₂ hp₂ hEq => by
          rw [sep.hMA1_collar (l i) p₁ hp₁.1, sep.hMA1_collar (l i) p₂ hp₂.1] at hEq
          exact outCaps.toF3S2.capA_outer_injOn (l i) hp₁ hp₂ hEq) (sgn i) hA8 (hρ0 i) (hρ32 i) h9α_injA)
        (hCA_open_disj_nar.mono_right hT_sub_nar) (hCA_open_disj_nar.mono_right hPunc_sub_nar)
        (hdpA (l i) (sgn i) hA8 (hρ0 i) (hρ32 i) h8α_dpA).1 (hdpA (l i) (sgn i) hA8 (hρ0 i) (hρ32 i) h8α_dpA).2
        ((sep.hMA1_small (l i)).mono ((sep.M_A1 (l i)).swarmParSubCap_range_subset (sgn i) hA8 (hρ0 i) (hρ32 i)))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hbdy
          obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_A1 (l i)) (sgn i) hA8 (hρ0 i) (hρ32 i)
            (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          change ((sep.M_A1 (l i)).swarmParSubCap (sgn i) hA8 (hρ0 i) (hρ32 i)).disc.framing _ ∈ _ at hbdy
          rw [hF] at hbdy
          exact (hδM1_half (l i) u' (hn ▸ hu.le) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith [hα0 i])]; exact h9α_M1))).1
            (mem_iUnion.mpr ⟨m, hbdy⟩))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
          by_cases h1 : ‖(u : Euc2)‖ ≤ 1 / 2
          · obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_A1 (l i)) (sgn i) hA8 (hρ0 i) (hρ32 i)
              (u, ⟨0, mem_closedBall_self zero_le_one⟩)
            change ((sep.M_A1 (l i)).swarmParSubCap (sgn i) hA8 (hρ0 i) (hρ32 i)).disc.framing _ ∈ _ at hm
            rw [hF] at hm
            exact (hδM1_half (l i) u' (hn ▸ h1) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith [hα0 i])]; exact h9α_M1))).2.1
              (mem_iUnion.mpr ⟨m, hm⟩)
          · exact disjoint_left.mp (swPosGenus_MA_par_outer_clear_neckSlab (sep := sep)
              hCorner_pw (l i) m (sgn i) (hα0 i) hα200 (hρ0 i) (hρ8 i) (T i)) ⟨u, le_of_not_ge h1, rfl⟩ hm)
        (fun m => (hTrA m).1) (fun m => (hTrA m).2.1) (fun m => (hTrA m).2.2)
        hZobs_cl hT_disj_Zobs
        (Disjoint.mono_right hZobs_sub <| Disjoint.union_right
          (by rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ hZ
              obtain ⟨u', w', _, _, _, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_A1 (l i)) (sgn i) hA8 (hρ0 i) (hρ32 i) p
              rw [hF] at hZ
              exact (hδM1_Zb (l i) u' w' (hwn.trans_lt (by rw [abs_of_pos (by linarith [hα0 i])]; exact h9α_M1))).1 hZ)
          hCA_open_disj_nar)
    exact ⟨C_ext, hGood, hDthin, hObs.mono_right subset_union_left,
      fun j hji => (hObs.mono_right subset_union_right).mono_right
        (Set.subset_iUnion (fun q : {q : _ // q ≠ i} => (T q.1).torusMap '' swarmFullThickTorus4D) ⟨j, hji⟩),
      hFin, hPunc⟩
  · let CB := (sep.M_B1 (l i)).swarmParSubCap (sgn i) hB8 (hρ0 i) (hρ32 i)
    have hTrB (m : Qv.Q.S.κ) := (hTransfer (l i) m (sgn i) hB8 (hρ0 i) (hρ32 i)
      (by rw [abs_neg, abs_of_pos (by linarith [hα0 i])]; linarith [hρ8 i, hα0 i, hα200]) (by rw [abs_neg]; exact h8α_tr)).2
    have hCB_open_disj_nar : Disjoint
        (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (sub24NarrowClosedShellUnionC Qv c) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hnar
      obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_B1 (l i)) (sgn i) hB8 (hρ0 i) (hρ32 i) p
      rw [hF] at hnar
      by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
      · exact (hδM1_half (l i) u' (hn ▸ h1) w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith [hα0 i])]; exact h9α_M1))).2.2.2.2 hnar
      · push Not at h1
        rw [sep.validMB1.hCollar (l i) (u', w') (hn ▸ h1.le),
          ← outCaps.toF3S2.clean.capB_outer_eq (l i) (u', w') (hn ▸ h1.le)] at hnar
        exact hCapB_outer_clear_nar (u', w') (hn ▸ h1.le) (mem_ball_zero_iff.mpr (hn.symm ▸ mem_ball_zero_iff.mp hp_open)) hnar
    obtain ⟨C_ext, hGood, hDthin, hObs, hFin, hPunc⟩ :=
      sub24_08F2_donor_topCap_v3_transport_puncClear (sep := sep) (hα0 i) hα200 (hρ0 i) (hρ8 i) (T i) (hd0 i) (hd1 i) true
        (fun p => by
          change ((preparedCapBoundary (Qv.Q.transverseSurface (l i)) (extra05_capBIdx Qv (l i))).swarmParSubDisc
            (sgn i) hB8 (hρ0 i) (hρ32 i)).map p = (T i).torusMap (torusBasisBMap p)
          rw [(T i).basisB_eq p]
          exact (((Qv.capSmooth (l i) (extra05_capBIdx Qv (l i))).swarmParSubCap (sgn i) hB8 (hρ0 i) (hρ32 i)).disc.agrees_boundary p).symm)
        CB
        (swPosGenus_parSubCap_injOn_outer (sep.M_B1 (l i)) (δ_inj := 1) (fun p₁ hp₁ p₂ hp₂ hEq => by
          rw [sep.validMB1.hCollar (l i) p₁ hp₁.1, sep.validMB1.hCollar (l i) p₂ hp₂.1] at hEq
          exact swarmMeridianB_handle_injective <|
            (Qv.Q.cornerChart (l i)).chart.scaledEmbed_injOn (Qv.Q.cornerChart (l i)).scale_four.le
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))) hEq) (sgn i) hB8 (hρ0 i) (hρ32 i)
          (by rw [abs_neg, abs_of_pos (by linarith [hα0 i])]; linarith [hρ8 i]))
        (hCB_open_disj_nar.mono_right hT_sub_nar) (hCB_open_disj_nar.mono_right hPunc_sub_nar)
        (hdpB (l i) (sgn i) hB8 (hρ0 i) (hρ32 i) h8α_dpB).1 (hdpB (l i) (sgn i) hB8 (hρ0 i) (hρ32 i) h8α_dpB).2
        ((sep.validMB1.hSmall (l i)).mono ((sep.M_B1 (l i)).swarmParSubCap_range_subset (sgn i) hB8 (hρ0 i) (hρ32 i)))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hbdy
          obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_B1 (l i)) (sgn i) hB8 (hρ0 i) (hρ32 i)
            (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          change ((sep.M_B1 (l i)).swarmParSubCap (sgn i) hB8 (hρ0 i) (hρ32 i)).disc.framing _ ∈ _ at hbdy
          rw [hF] at hbdy
          exact (hδM1_half (l i) u' (hn ▸ hu.le) w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith [hα0 i])]; exact h9α_M1))).2.2.2.1
            (mem_iUnion.mpr ⟨m, hbdy⟩))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
          by_cases h1 : ‖(u : Euc2)‖ ≤ 1 / 2
          · have hCeq : ((sep.M_B1 (l i)).swarmParSubCap (sgn i) hB8 (hρ0 i) (hρ32 i)).disc.core u =
                (sep.M_B1 (l i)).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset (-(8 * α i)))) :=
              (sep.M_B1 (l i)).swarmParSubCap_core_central (sgn i) hB8 (hρ0 i) (hρ32 i) h1
            rw [hCeq] at hm
            exact hδM1_Bns (l i) (-(8 * α i)) (by linarith [h9α_M1, hρ0 i]) (by linarith [hα0 i]) u h1 (mem_iUnion.mpr ⟨m, hm⟩)
          · exact disjoint_left.mp (swPosGenus_MB_par_outer_clear_neckSlab (sep := sep)
              hCorner_pw (l i) m (sgn i) (hα0 i) hα200 (hρ0 i) (hρ8 i)) ⟨u, le_of_not_ge h1, rfl⟩ hm)
        (fun m => (hTrB m).1) (fun m => (hTrB m).2.1) (fun m => (hTrB m).2.2)
        hZobs_cl hT_disj_Zobs
        (Disjoint.mono_right hZobs_sub <| Disjoint.union_right
          (by rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ hZ
              obtain ⟨u', w', _, _, _, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_B1 (l i)) (sgn i) hB8 (hρ0 i) (hρ32 i) p
              rw [hF] at hZ
              exact (hδM1_Zb (l i) u' w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith [hα0 i])]; exact h9α_M1))).2 hZ)
          hCB_open_disj_nar)
    exact ⟨C_ext, hGood, hDthin, hObs.mono_right subset_union_left,
      fun j hji => (hObs.mono_right subset_union_right).mono_right
        (Set.subset_iUnion (fun q : {q : _ // q ≠ i} => (T q.1).torusMap '' swarmFullThickTorus4D) ⟨j, hji⟩),
      hFin, hPunc⟩

end PuncClearTopCaps

/-! ## Section 3: 1-Call Canonical `04A + Gap2 + Gap3` Package -/

section CanonicalMaster

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **1-Call Canonical `SwV3BSub32Canonical04AGood` + Gap 2 + Gap 3 Export**:
Unconditionally builds a single canonical `(oc, probe, ε, S1, sep, Z_res, G, Sel, R, CA_ext, CB_ext)`
for any `Qv`-chosen `(r_res, ρ_user, cut_extra)` satisfying:
1. Full `SwV3BSub32Canonical04AGood` (100% compatible with `SwV3BSub32_04B`, `SwRSplice_04`, `SwP1Wire_03`),
2. **Gap 2**: `b_clif l > 0` with `(R i.1).num.offset i.2 < b_clif l` so every thin full donor
   (`0 ≤ d < b_clif l`, `d ≤ 1`, including `0 ≤ ‖q‖ < r_res l` and `d = 0`!) clears ALL Stage-1 tori,
   `s24cLocalFillUnion S1`, and `outerCollar`, PLUS full `d = 1` foreign retained-base clearance,
3. **Gap 3**: every closed own top-cap framing `Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing`
   clears `sub24_08F2_donorPuncBox ((R i.1).torus i.2)` (hence `H_don i '' {‖q‖ ≤ 1/4, ‖v‖ ≤ 1}`)! -/
theorem sub24_08F2_canonical_clifClear_04A_and_puncClear_topCaps
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (r_res : Qv.Q.S.κ → ℝ) (hr_pos : ∀ l, 0 < r_res l) (hr_le : ∀ l, r_res l ≤ 1 / 4)
    (ρ_user : Qv.Q.S.κ → ℝ) (hρ_user : ∀ k, 0 < ρ_user k)
    (cut_extra : Qv.Q.S.κ → ℝ) (hcut : ∀ l, 0 < cut_extra l) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (Z_res : Set M)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G)
      (R : Bool → CdxAstraV3BDonorFamily Sel)
      (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
      (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
      (b_clif : Qv.Q.S.κ → ℝ),
      SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext ∧
      (∀ l, 0 < b_clif l) ∧
      (∀ i : Bool × S2BPuncIdx Sel, (R i.1).num.offset i.2 < b_clif (cdxAstra25_partnerBase Sel i.2)) ∧
      (∀ (i : Bool × S2BPuncIdx Sel) {d : ℝ}, 0 ≤ d → d < b_clif (cdxAstra25_partnerBase Sel i.2) → d ≤ 1 →
        Disjoint (((R i.1).torus i.2).torusMap '' (torusNormalScale d '' swarmFullThickTorus4D))
          ((⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D) ∪
            s24cLocalFillUnion S1 ∪
            (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap))) ∧
      (∀ (i : Bool × S2BPuncIdx Sel) (m : Qv.Q.S.κ), m ≠ cdxAstra25_partnerBase Sel i.2 →
        Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) (S1.B.swarmRetainedBase S1.ρ m)) ∧
      (∀ i : Bool × S2BPuncIdx Sel,
        Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
          (sub24_08F2_donorPuncBox ((R i.1).torus i.2))) := by
  classical
  have hFull := hEx.toFull
  obtain ⟨oc, probe, ε, hε, hεA, S1, sep, Z_res, b_clif, hZsub, hClear, hHalf, hExtra,
      hρ, hRet, hCont, hBalInit, hbclif0, hbclif_disj, hForRetCar⟩ :=
    sub24_08F1_clifClear_stage1_supply η_fill Qv hLift hEx r_res hr_pos hr_le ρ_user hρ_user
  obtain ⟨G, Sel, hGap⟩ :=
    swV3BSub32_04A_exists_balancedClear_generic_and_selection hFull sep hBalInit
  have hClearAng : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1 :=
    v0Stage1ClearV3_closedLoc_mono_Z (Set.union_subset_union_right _ hZsub) hClear
  let J := Bool × S2BPuncIdx Sel
  let AllCores : Set M := ⋃ x, Set.range (G.C x).disc.core
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hCoreCl : IsClosed AllCores :=
    (G.lf.subset fun x => (G.C x).disc.range_core_subset).isClosed_iUnion
      fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed
  let O : Set M := swM1Donor_staticObs Qv S1 ∪ AllCores
  have hOCl : IsClosed O := (swM1Donor_staticObs_isClosed Qv S1).union hCoreCl
  have hM (l : Qv.Q.S.κ) : Disjoint (Set.range (sep.M_A1 l).disc.core) O ∧
      Disjoint (Set.range (sep.M_B1 l).disc.core) O := by
    have hst := swM1Donor_M1_clear_staticObs sep l
    have hcore : Disjoint AllCores (Set.range (sep.M_A1 l).disc.core ∪ Set.range (sep.M_B1 l).disc.core) :=
      disjoint_iUnion_left.mpr fun x => (G.core_disj x).mono_right fun _ hm =>
        Or.inr (Set.mem_iUnion.mpr ⟨l, hm.imp_right Or.inr⟩)
    exact ⟨hst.1.union_right (hcore.symm.mono_left subset_union_left),
      hst.2.union_right (hcore.symm.mono_left subset_union_right)⟩
  obtain ⟨α_top, hαtop, build⟩ := sub24_08F2_family_reservedDonor_topCaps_puncClear_all (sep := sep)
    hFull (c := 1 / 512) (by norm_num) hExtra.hM1_inner_clear_narrow512_global
    hExtra.hMA1_dp_inner hExtra.hMA1_self_transv hOCl hM
  choose b_gap hbgap hmiss using fun l => cdxSolUltra_fullDonors_below_closed_balanced_gap
    (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four.le hCoreCl (hGap l)
  let c_cut (l : Qv.Q.S.κ) : ℝ := min (min (min (α_top l) (b_gap l)) (b_clif l) / 2) (cut_extra l)
  have hc_pos (l : Qv.Q.S.κ) : 0 < c_cut l :=
    lt_min (half_pos (lt_min (lt_min (hαtop l).1 (hbgap l)) (hbclif0 l))) (hcut l)
  obtain ⟨D, E, hD, hE, hDE⟩ := cdxAstraV3B_two_donor_families Sel hFull hClearAng c_cut hc_pos
  let R (b : Bool) : CdxAstraV3BDonorFamily Sel := if b then E else D
  let lOf (i : J) : Qv.Q.S.κ := cdxAstra25_partnerBase Sel i.2
  have hOff_le_cut (i : J) : (R i.1).num.offset i.2 ≤ c_cut (lOf i) := by
    rcases i with ⟨b, p⟩; cases b; exact hD p; exact hE p
  have hOff_lt_3 (i : J) : (R i.1).num.offset i.2 < min (min (α_top (lOf i)) (b_gap (lOf i))) (b_clif (lOf i)) :=
    ((hOff_le_cut i).trans (min_le_left _ _)).trans_lt
      (half_lt_self (lt_min (lt_min (hαtop _).1 (hbgap _)) (hbclif0 _)))
  have hOff_lt_top (i : J) : (R i.1).num.offset i.2 < α_top (lOf i) :=
    (hOff_lt_3 i).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hOff_lt_gap (i : J) : (R i.1).num.offset i.2 < b_gap (lOf i) :=
    (hOff_lt_3 i).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hOff_lt_clif (i : J) : (R i.1).num.offset i.2 < b_clif (lOf i) :=
    (hOff_lt_3 i).trans_le (min_le_right _ _)
  have hBox (i : J) : ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D ⊆
      (Qv.Q.cornerChart (lOf i)).chart.imgBall := by
    let D' := R i.1; rintro _ ⟨z, hz, rfl⟩; rw [(D'.torus i.2).torusMap_eq]
    exact (Qv.Q.cornerChart (lOf i)).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart (lOf i)).scale_four.le
      ⟨_, ball_subset_closedBall (swarmParTorusMap_mem_ball4 false (D'.num.offset_bd i.2)
        (D'.num.width_pos i.2) (D'.num.width_bd i.2) hz), rfl⟩
  have hDonorMissCore (i : J) :
      Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) AllCores := by
    let D' := R i.1
    refine (hmiss (lOf i) false (D'.num.offset i.2) (D'.num.width i.2) (D'.num.offset_pos i.2)
      (D'.num.offset_le i.2) (D'.num.width_pos i.2) (D'.num.width_le i.2) (hOff_lt_gap i)).mono_left ?_
    rintro _ ⟨z, hz, rfl⟩; rw [(D'.torus i.2).torusMap_eq]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hDonorClearStatic (i : J) :
      Disjoint (((R i.1).torus i.2).torusMap '' modelPuncturedTorus4D) (swM1Donor_staticObs Qv S1) :=
    swM1Donor_donor_disj_staticObs hFull hClearAng ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) ((R i.1).torus i.2) ((R i.1).properties.2.2.1 i.2)
  have hTClearO (i : J) : Disjoint (((R i.1).torus i.2).torusMap '' modelPuncturedTorus4D) O :=
    (hDonorClearStatic i).union_right
      ((hDonorMissCore i).mono_left (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
  have hPW : Pairwise (Disjoint on fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := by
    rintro ⟨s, p⟩ ⟨t, q⟩ hn; cases s <;> cases t
    · exact D.properties.1 (fun e => hn (congrArg (Prod.mk false) e))
    · exact hDE p q
    · exact (hDE q p).symm
    · exact E.properties.1 (fun e => hn (congrArg (Prod.mk true) e))
  have hLF : LocallyFinite (fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := fun x => by
    obtain ⟨U1, hU1, hF1⟩ := D.properties.2.1 x; obtain ⟨U2, hU2, hF2⟩ := E.properties.2.1 x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, ((hF1.image (Prod.mk false)).union (hF2.image (Prod.mk true))).subset ?_⟩
    rintro ⟨b, p⟩ ⟨y, hyT, hy1, hy2⟩; cases b
    · exact Or.inl ⟨p, ⟨y, hyT, hy1⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨y, hyT, hy2⟩, rfl⟩
  have allCaps := build lOf (fun _ => false) (fun i => (R i.1).num.offset i.2)
    (fun i => (R i.1).num.width i.2) (fun _ => 1 / 2)
    (fun i => (R i.1).num.offset_pos i.2) hOff_lt_top
    (fun i => (R i.1).num.width_pos i.2) (fun i => (R i.1).num.width_le i.2)
    (fun i => (R i.1).num.offset_bd i.2) (fun i => (R i.1).num.width_bd i.2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun i => (R i.1).torus i.2) hPW hLF hTClearO
  choose C hGood hOwn hExt hFor hFin hPunc using allCaps
  have hFib (k : Qv.Q.S.κ) : {i : J | lOf i = k}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel k)).subset
      fun _ h => ⟨Set.mem_univ _, h⟩
  have hCapLF (s : Bool) : LocallyFinite (fun i : J => Set.range (C i s).disc.framing) :=
    extra05E_lf_of_finite_fiber_and_control (η := extra05_r1CapRadius η_fill)
      P.continuous_r P.proper_r lOf hFib Qv.swarm_corner_balls_lf
      (fun i => ⟨(cdxAstra25_donorBasis (R i.1) i.2 s).map extra05E_baseAttPt,
        ⟨extra05E_baseAttPt.1, (C i s).disc.agrees_boundary extra05E_baseAttPt⟩,
        hBox i (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (basis_sub (R i.1) i.2 s ⟨extra05E_baseAttPt, rfl⟩))⟩)
      (fun i => (hGood i s).1)
  have hTopLF : LocallyFinite (fun i : J => Set.range (C i false).disc.framing ∪ Set.range (C i true).disc.framing) :=
    fun x => by
      obtain ⟨U1, hU1, hF1⟩ := hCapLF false x; obtain ⟨U2, hU2, hF2⟩ := hCapLF true x
      refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, (hF1.union hF2).subset ?_⟩
      rintro i ⟨y, hy | hy, hy1, hy2⟩
      · exact Or.inl ⟨y, hy, hy1⟩
      · exact Or.inr ⟨y, hy, hy2⟩
  refine ⟨oc, probe, ε, S1, sep, Z_res, G, Sel, R, fun i => C i false, fun i => C i true, b_clif,
    ⟨hε, hεA, hZsub, hClear, hHalf, hExtra, hρ, hRet, hCont, hGap,
      fun i => (hOff_le_cut i).trans (min_le_right _ _), hPW, hLF, hTopLF, fun i => ?_⟩,
    hbclif0, hOff_lt_clif, ?_, ?_, fun i => Disjoint.union_left (hPunc i false) (hPunc i true)⟩
  · have hDsub : (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆
        ((R i.1).torus i.2).torusMap '' modelPuncturedTorus4D := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨_, torusNormalScale_mem_torus (by norm_num) (by norm_num) hz, rfl⟩
    refine ⟨hGood i false, hGood i true, hFin i false, hFin i true,
      ((R i.1).properties.2.2.2.2.1 i.2).mono_right swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy,
      (hDonorClearStatic i).mono_left hDsub, hDonorMissCore i, hOwn i false, hOwn i true,
      Disjoint.union_left (full_clear (R i.1) i.2 false _ (hTClearO i) (hExt i false))
        (full_clear (R i.1) i.2 true _ (hTClearO i) (hExt i true)),
      fun j hji => Disjoint.union_left
        (full_clear (R i.1) i.2 false _
          ((hPW hji.symm).mono_left (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
          (hFor i false j hji))
        (full_clear (R i.1) i.2 true _
          ((hPW hji.symm).mono_left (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
          (hFor i true j hji))⟩
  · intro i d hd0 hdlt hd1
    exact hbclif_disj (lOf i) false ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) hd0 hd1 (hOff_lt_clif i) hdlt ((R i.1).torus i.2)
  · intro i m hm
    exact (hForRetCar m (lOf i) hm).symm.mono_left ((R i.1).torus i.2).subset_body_union_puncture

end CanonicalMaster

#print axioms Poincare4DModern.Core.sub24_08F2_donorPuncBox_isCompact
#print axioms Poincare4DModern.Core.sub24_08F2_thinCollar_disj_puncBox
#print axioms Poincare4DModern.Core.sub24_08F2_donor_topCap_v3_transport_puncClear
#print axioms Poincare4DModern.Core.sub24_08F2_family_reservedDonor_topCaps_puncClear_all
#print axioms Poincare4DModern.Core.sub24_08F2_canonical_clifClear_04A_and_puncClear_topCaps

end Poincare4DModern.Core
