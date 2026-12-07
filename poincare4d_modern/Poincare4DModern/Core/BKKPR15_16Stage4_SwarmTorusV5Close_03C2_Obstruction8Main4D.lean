import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_03C1_Obstruction8Maps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance

/-!
# AGY #63 — Frontier #3 `v5_canon` Obstruction 8 — Module 03C2: Clean 3-Chart Realization & Unconditional `IsEmpty` Proof
(`BKKPR15_16Stage4_SwarmTorusV5Close_03C2_Obstruction8Main4D`)

Completes the formal proof of **Obstruction 8** (Absolute Homological Slab-Linking Obstruction
inside `SwarmV5TorusResidual`), proving with 0 `sorry` and standard axioms:

1. **`v5c_obs8_geometry_clean`**:
   For our three explicit global `C^∞` diffeomorphism charts `v5cObs8Chart1, v5cObs8Chart2, v5cObs8Chart3`
   in `Euc4`, with literal `swarmModelStage`, `swarmModelPuncture`, `swarmModelMeridianA`, and
   `swarmModelMeridianB`:
   - All 3 lifted bodies+punctures (`Body_i ∪ Punc_i`) are **pairwise disjoint**.
   - **ALL** `cap_foreign_body_clear` and `cap_puncture_clear` disjointnesses hold across all 3 charts
     for BOTH `A` and `B` caps (`CapA_i` and `CapB_i` avoid `Body_j ∪ Punc_j` for all `i ≠ j`).
   - All 3 B-cap cores `CoreB_i` are pairwise disjoint, and `CoreA_1, CoreA_2` are disjoint from
     all other cores.
   - Both `swarmModelMeridianA` and `swarmModelMeridianB` satisfy **`cap_inner_disj_own_body`**
     and **`capA/B_matches_model_collar`**, demonstrating that **Obstruction 8 persists EVEN IF
     BOTH of peer `#62`'s proposed `v5_R2` fields are added!**
2. **`v5c_obs8_cancelSphere_disj_BPC_and_hits_coreB`**:
   Explicit smooth embedded 2-sphere `S²_A ⊂ Euc4 \ (Body₁ ∪ Punc₁ ∪ CapA₁)` intersecting `CoreB₁`
   at a point, witnessing that even `caps_alg_trivial_distinct_signed` (`algInt = 0`) is compatible
   with the linking configuration (only `cornerChart_pw` or `cap_inner_disj_outer_meridian` kills it!).
3. **`v5c_obs8_parTorus_basisA_twoSlit`** & **`v5c_obstruction8_no_round2ExactCoreUpdate`**:
   For ANY `(Qv, hLift, S1, S2_r1)` on `M = Euc4` whose `cornerChart`s at `k₁, k₂, k₃` realize
   `(v5cObs8Chart1, v5cObs8Chart2, v5cObs8Chart3)` and which has ANY `.parallelTorus k₃ sgn α ρ_par`
   puncture `j` in ANY stage `S1.T k_src`, **`IsEmpty (SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)`**
   holds unconditionally!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ModelNormBounds

private lemma v5c_euc4Fst_euc2Prod (w v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (w, v)) = w := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, v))).1 = w; simp

private lemma v5c_euc4Snd_euc2Prod (w v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (w, v)) = v := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, v))).2 = v; simp

private lemma v5c_euc4_fst_snd_norm_sq (z : Euc4) :
    ‖euc4FstCLM z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 ∧ ‖euc4SndCLM z‖ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
  constructor
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

private lemma v5c_modelBody_bounds {z : Euc4} (hz : z ∈ swarmModelStage.toThickened.thickening) :
    (62 / 64 : ℝ) ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 66 / 64 ∧
    (62 / 64 : ℝ) ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ 66 / 64 := by
  have hsq := swarm_oblig2B_modelStage_thickening_norm_sq_le hz
  have h1 : (‖euc4FstCLM z‖ - 1) ^ 2 ≤ (2 / 64 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (‖euc4SndCLM z‖ - 1)]
  have h2 : (‖euc4SndCLM z‖ - 1) ^ 2 ≤ (2 / 64 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (‖euc4FstCLM z‖ - 1)]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma v5c_modelPuncture_bounds (p : StandardHandle) :
    (62 / 64 : ℝ) ≤ ‖euc4FstCLM (swarmModelPuncture.framing p)‖ ∧
    ‖euc4FstCLM (swarmModelPuncture.framing p)‖ ≤ 66 / 64 ∧
    (62 / 64 : ℝ) ≤ ‖euc4SndCLM (swarmModelPuncture.framing p)‖ ∧
    ‖euc4SndCLM (swarmModelPuncture.framing p)‖ ≤ 66 / 64 := by
  have hu := mem_closedBall_zero_iff.mp p.1.2
  have hv := mem_closedBall_zero_iff.mp p.2.2
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hv)
  have hq0 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 0| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hu
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hq1 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 1| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hu
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hfp : swarmModelPuncture.framing p = euc2ProdToEuc4
      (swarmAngleShift2D ((1 + ((p.2 : Euc 2) 0 + (p.2 : Euc 2) 1) / 64) •
          (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 0)))),
       swarmAngleShift2D ((1 + ((p.2 : Euc 2) 0 - (p.2 : Euc 2) 1) / 64) •
          (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 1))))) := by
    change swarmModelPunctureExt (handleToEuc4 p) = _
    rw [swarmModelPunctureExt_eq_a4]
    have ha4 : a4ModelPuncture.framing p = euc2ProdToEuc4
        ((1 + ((p.2 : Euc 2) 0 + (p.2 : Euc 2) 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 0))),
         (1 + ((p.2 : Euc 2) 0 - (p.2 : Euc 2) 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 1)))) := by
      change a4ModelPunctureExt (handleToEuc4 p) = _
      rw [a4ModelPunctureExt_eq_twist p]
      unfold torusChordMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
      exact a4CliffordTwist_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1)
        (abs_le.mpr hv0 |>.trans_lt (by norm_num)) (abs_le.mpr hv1 |>.trans_lt (by norm_num))
    rw [ha4]; unfold swarmPsiShift
    rw [v5c_euc4Fst_euc2Prod, v5c_euc4Snd_euc2Prod]
  have hf1 : ‖euc4FstCLM (swarmModelPuncture.framing p)‖ =
      1 + ((p.2 : Euc 2) 0 + (p.2 : Euc 2) 1) / 64 := by
    rw [hfp, v5c_euc4Fst_euc2Prod, norm_swarmAngleShift2D, norm_smul, norm_neg, norm_chordS1 hq0,
      mul_one, Real.norm_of_nonneg (by linarith [hv0.1, hv1.1])]
  have hf2 : ‖euc4SndCLM (swarmModelPuncture.framing p)‖ =
      1 + ((p.2 : Euc 2) 0 - (p.2 : Euc 2) 1) / 64 := by
    rw [hfp, v5c_euc4Snd_euc2Prod, norm_swarmAngleShift2D, norm_smul, norm_neg, norm_chordS1 hq1,
      mul_one, Real.norm_of_nonneg (by linarith [hv0.1, hv1.2])]
  rw [hf1, hf2]
  exact ⟨by linarith [hv0.1, hv1.1], by linarith [hv0.2, hv1.2],
    by linarith [hv0.1, hv1.2], by linarith [hv0.2, hv1.1]⟩

private lemma v5c_modelCapA_bounds (p : StandardHandle) :
    ‖euc4FstCLM (swarmModelMeridianA.framing p)‖ ≤ (66 / 64 : ℝ) * ‖(p.1 : Euc 2)‖ ∧
    (62 / 64 : ℝ) ≤ ‖euc4SndCLM (swarmModelMeridianA.framing p)‖ ∧
    ‖euc4SndCLM (swarmModelMeridianA.framing p)‖ ≤ 66 / 64 := by
  have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
  have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
  have h1 : ‖euc4FstCLM (swarmModelMeridianA.framing p)‖ =
      (1 + (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) * ‖(p.1 : Euc 2)‖ := by
    change ‖euc4FstCLM (swarmMeridianAExt (handleToEuc4 p))‖ = _
    unfold swarmMeridianAExt handleToEuc4
    rw [v5c_euc4Fst_euc2Prod, v5c_euc4Fst_euc2Prod, v5c_euc4Snd_euc2Prod,
      norm_smul, norm_swarmDiskShift2D, norm_neg, Real.norm_of_nonneg (by linarith [hc.1, hs.1])]
  have h2 : ‖euc4SndCLM (swarmModelMeridianA.framing p)‖ =
      1 + (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    change ‖euc4SndCLM (swarmMeridianAExt (handleToEuc4 p))‖ = _
    unfold swarmMeridianAExt handleToEuc4
    rw [v5c_euc4Snd_euc2Prod, v5c_euc4Snd_euc2Prod,
      norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
      Real.norm_of_nonneg (by linarith [hc.1, hs.2])]
  rw [h1, h2]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [hc.2, hs.2]) (norm_nonneg _),
    by linarith [hc.1, hs.2], by linarith [hc.2, hs.1]⟩

private lemma v5c_modelCapB_rigid_bounds (p : StandardHandle) :
    (76 / 1000 : ℝ) ≤ v5cObs8Rigid (swarmModelMeridianB.framing p) 0 ∧
    v5cObs8Rigid (swarmModelMeridianB.framing p) 0 ≤ 83 / 1000 ∧
    |v5cObs8Rigid (swarmModelMeridianB.framing p) 3| ≤ 23 / 1000 ∧
    ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ ≤ 66 / 64 ∧
    ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ ≤ (66 / 64 : ℝ) * ‖(p.1 : Euc 2)‖ := by
  have hw := mem_closedBall_zero_iff.mp p.2.2
  have hw0 : |(p.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hw
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hw
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  set r1 : ℝ := 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64
  set θ : ℝ := swarmShiftAngle ((p.2 : Euc 2) 0 / 8)
  have hcos_w1 : (1 - (1 / 8 : ℝ) ^ 2 / 2) ≤ Real.cos ((p.2 : Euc 2) 1 / 8) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (p.2 : Euc 2) 1 / 8)
    have h2 : ((p.2 : Euc 2) 1 / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((p.2 : Euc 2) 1 / 8)]
    linarith
  have hcos_w1_le : Real.cos ((p.2 : Euc 2) 1 / 8) ≤ 1 := Real.cos_le_one _
  have hsin_w1 : |Real.sin ((p.2 : Euc 2) 1 / 8)| ≤ 1 / 8 :=
    Real.abs_sin_le_abs.trans hw1
  have hr1_lo : 982 / 1000 ≤ r1 := by
    dsimp only [r1]; linarith [(abs_le.mp hsin_w1).2]
  have hr1_hi : r1 ≤ 987 / 1000 := by
    dsimp only [r1]; linarith [(abs_le.mp hsin_w1).1]
  have hsin18_gt : (1 / 8 : ℝ) - (1 / 8 : ℝ) ^ 3 / 6 < Real.sin (1 / 8) :=
    Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 8)
  have hsin18_lt : Real.sin (1 / 8) < 1 / 8 := Real.sin_lt (by norm_num : (0 : ℝ) < 1 / 8)
  have hθ_lo : 46 / 1000 < θ := by
    have h1 := strictMono_swarmShiftAngle.monotone (abs_le.mp hw0).1
    have h2 : (46 / 1000 : ℝ) < swarmShiftAngle (-(1 / 8 : ℝ)) := by
      unfold swarmShiftAngle; rw [Real.sin_neg]; linarith
    linarith
  have hθ_hi : θ < 79 / 1000 := by
    have h1 := strictMono_swarmShiftAngle.monotone (abs_le.mp hw0).2
    have h2 : swarmShiftAngle (1 / 8 : ℝ) < 79 / 1000 := by
      unfold swarmShiftAngle; linarith
    linarith
  have hdth : |θ - v5cObs8ThetaStar| ≤ 23 / 1000 := by
    unfold v5cObs8ThetaStar; rw [abs_le]; constructor <;> linarith
  have hfpB : swarmModelMeridianB.framing p = euc2ProdToEuc4
      (r1 • rotAngle2D θ torusBaseE0,
       (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) •
         swarmDiskShift2D (-(p.1 : Euc 2))) := by
    change swarmMeridianBExt (handleToEuc4 p) = _
    unfold swarmMeridianBExt handleToEuc4
    rw [v5c_euc4Fst_euc2Prod, v5c_euc4Snd_euc2Prod]
  have h0B : (swarmModelMeridianB.framing p) 0 = r1 * Real.cos θ := by
    rw [hfpB]; simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
  have h1B : (swarmModelMeridianB.framing p) 1 = r1 * Real.sin θ := by
    rw [hfpB]; simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
  have ha0_eq : v5cObs8Rigid (swarmModelMeridianB.framing p) 0 =
      r1 * Real.cos (θ - v5cObs8ThetaStar) - v5cObs8RStar + v5cObs8L := by
    change Real.cos v5cObs8ThetaStar * (swarmModelMeridianB.framing p) 0 +
      Real.sin v5cObs8ThetaStar * (swarmModelMeridianB.framing p) 1 - v5cObs8RStar + v5cObs8L = _
    rw [h0B, h1B, Real.cos_sub]; ring
  have ha3_eq : v5cObs8Rigid (swarmModelMeridianB.framing p) 3 =
      r1 * Real.sin (θ - v5cObs8ThetaStar) := by
    change -Real.sin v5cObs8ThetaStar * (swarmModelMeridianB.framing p) 0 +
      Real.cos v5cObs8ThetaStar * (swarmModelMeridianB.framing p) 1 = _
    rw [h0B, h1B, Real.sin_sub]; ring
  have hcos_dth : 999 / 1000 ≤ Real.cos (θ - v5cObs8ThetaStar) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ - v5cObs8ThetaStar)
    have h2 : (θ - v5cObs8ThetaStar) ^ 2 ≤ (23 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (θ - v5cObs8ThetaStar)]
    linarith
  have hcos_dth_le : Real.cos (θ - v5cObs8ThetaStar) ≤ 1 := Real.cos_le_one _
  have hsin_dth : |Real.sin (θ - v5cObs8ThetaStar)| ≤ 23 / 1000 :=
    Real.abs_sin_le_abs.trans hdth
  have hfst_n : ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ = r1 := by
    rw [hfpB, v5c_euc4Fst_euc2Prod, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hsnd_n : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ =
      (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) * ‖(p.1 : Euc 2)‖ := by
    rw [hfpB, v5c_euc4Snd_euc2Prod, norm_smul, norm_swarmDiskShift2D, norm_neg,
      Real.norm_of_nonneg (by linarith [(abs_le.mp hsin_w1).1])]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ha0_eq]; unfold v5cObs8RStar v5cObs8L; nlinarith
  · rw [ha0_eq]; unfold v5cObs8RStar v5cObs8L; nlinarith
  · rw [ha3_eq, abs_mul, abs_of_nonneg (by linarith)]; nlinarith
  · rw [hfst_n]; linarith
  · rw [hsnd_n]; exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hsin_w1).2]) (norm_nonneg _)

/-! ## Section 1: Complete Clean Geometry Verification (`v5c_obs8_geometry_clean`) -/

private lemma v5c_phi1_BPC_y0_lt {z : Euc4}
    (h1 : ‖euc4FstCLM z‖ ≤ 66 / 64) (h2 : (62 / 64 : ℝ) ≤ ‖euc4SndCLM z‖) :
    v5cObs8Map1 z 0 < -(1 / 2 : ℝ) := by
  have ha0 : v5cObs8Rigid z 0 ≤ 66 / 64 - v5cObs8RStar + v5cObs8L := by
    have hcs : Real.cos v5cObs8ThetaStar ^ 2 + Real.sin v5cObs8ThetaStar ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hsq : (Real.cos v5cObs8ThetaStar * z 0 + Real.sin v5cObs8ThetaStar * z 1) ^ 2 ≤
        z 0 ^ 2 + z 1 ^ 2 := by
      nlinarith [sq_nonneg (Real.sin v5cObs8ThetaStar * z 0 - Real.cos v5cObs8ThetaStar * z 1)]
    have hz1 := (v5c_euc4_fst_snd_norm_sq z).1
    have hle : Real.cos v5cObs8ThetaStar * z 0 + Real.sin v5cObs8ThetaStar * z 1 ≤ 66 / 64 := by
      nlinarith [norm_nonneg (euc4FstCLM z)]
    change Real.cos v5cObs8ThetaStar * z 0 + Real.sin v5cObs8ThetaStar * z 1 -
        v5cObs8RStar + v5cObs8L ≤ _
    linarith
  have ha12 : (26 / 100 : ℝ) ^ 2 ≤ v5cObs8Rigid z 1 ^ 2 + v5cObs8Rigid z 2 ^ 2 := by
    have htri : ‖euc4SndCLM z‖ - v5cObs8C2 ≤
        ‖(WithLp.toLp 2 ![z 2 - v5cObs8C2, z 3] : Euc 2)‖ := by
      have h := norm_sub_norm_le (euc4SndCLM z) (WithLp.toLp 2 ![v5cObs8C2, 0] : Euc 2)
      have hn1 : ‖(WithLp.toLp 2 ![v5cObs8C2, 0] : Euc 2)‖ = v5cObs8C2 := by
        have hsq : ‖(WithLp.toLp 2 ![v5cObs8C2, 0] : Euc 2)‖ ^ 2 = v5cObs8C2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![v5cObs8C2, 0] : Euc 2),
          show (0 : ℝ) ≤ v5cObs8C2 by norm_num [v5cObs8C2]]
      have hsub : euc4SndCLM z - (WithLp.toLp 2 ![v5cObs8C2, 0] : Euc 2) =
          WithLp.toLp 2 ![z 2 - v5cObs8C2, z 3] := by
        ext i; fin_cases i <;> simp [euc4SndCLM, euc4ToEuc2Prod]
      rw [hn1, hsub] at h; exact h
    have hc2 : v5cObs8C2 = 7 / 10 := rfl
    have hge : (26 / 100 : ℝ) ≤ ‖(WithLp.toLp 2 ![z 2 - v5cObs8C2, z 3] : Euc 2)‖ := by linarith
    have hsq : ‖(WithLp.toLp 2 ![z 2 - v5cObs8C2, z 3] : Euc 2)‖ ^ 2 =
        v5cObs8Rigid z 1 ^ 2 + v5cObs8Rigid z 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v5cObs8Rigid, Real.norm_eq_abs, sq_abs]
    nlinarith
  change v5cObs8Rigid z 0 - v5cObs8Kappa * (v5cObs8Rigid z 1 ^ 2 + v5cObs8Rigid z 2 ^ 2) < _
  have hrst : v5cObs8RStar = 63 / 64 := rfl
  have hL : v5cObs8L = 2 / 25 := rfl
  have hkap : v5cObs8Kappa = 10 := rfl
  rw [hrst, hL] at ha0; rw [hkap]
  linarith

private lemma v5c_phi2_BPC_y0_gt {z : Euc4}
    (h1 : ‖euc4FstCLM z‖ ≤ 66 / 64) (h2 : (62 / 64 : ℝ) ≤ ‖euc4SndCLM z‖) :
    (1 / 2 : ℝ) < v5cObs8Map2 z 0 := by
  have h := v5c_phi1_BPC_y0_lt h1 h2
  change -(v5cObs8Rigid z 0) + v5cObs8Kappa * (v5cObs8Rigid z 1 ^ 2 + v5cObs8Rigid z 2 ^ 2) > _
  change v5cObs8Rigid z 0 - v5cObs8Kappa * (v5cObs8Rigid z 1 ^ 2 + v5cObs8Rigid z 2 ^ 2) < _ at h
  linarith

private lemma v5c_phi3_box_bounds {z : Euc4}
    (h1 : ‖euc4FstCLM z‖ ≤ 66 / 64) (h2 : ‖euc4SndCLM z‖ ≤ 66 / 64) :
    (4 / 100 : ℝ) < v5cObs8Map3 z 0 ∧ v5cObs8Map3 z 0 < 12 / 100 ∧
    v5cObs8Map3 z 1 ^ 2 + v5cObs8Map3 z 2 ^ 2 ≤ 14 / 10000 := by
  have hz0 : |z 0| ≤ 66 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM z) 0).trans h1
  have hz23 : z 2 ^ 2 + z 3 ^ 2 ≤ (66 / 64 : ℝ) ^ 2 := by
    rw [← (v5c_euc4_fst_snd_norm_sq z).2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  refine ⟨?_, ?_, ?_⟩
  · change (4 / 100 : ℝ) < v5cObs8L + v5cObs8S3 * z 0
    unfold v5cObs8L v5cObs8S3; linarith [(abs_le.mp hz0).1]
  · change v5cObs8L + v5cObs8S3 * z 0 < 12 / 100
    unfold v5cObs8L v5cObs8S3; linarith [(abs_le.mp hz0).2]
  · change (v5cObs8S3 * z 2) ^ 2 + (v5cObs8S3 * z 3) ^ 2 ≤ 14 / 10000
    unfold v5cObs8S3; nlinarith

/-- **Complete Clean Geometry of Obstruction 8 (`v5c_obs8_geometry_clean`)**:
For `(v5cObs8Chart1, v5cObs8Chart2, v5cObs8Chart3)` with literal `swarmModelStage`,
`swarmModelPuncture`, `swarmModelMeridianA`, and `swarmModelMeridianB`:
1. All 3 lifted `Body_i ∪ Punc_i` are pairwise disjoint;
2. `cap_foreign_body_clear` & `cap_puncture_clear` hold for ALL `i ≠ j` and BOTH `A` and `B` caps;
3. All 3 lifted B-cap cores `CoreB_i` are pairwise disjoint;
4. Both `swarmModelMeridianA` and `swarmModelMeridianB` satisfy `cap_inner_disj_own_body`! -/
theorem v5c_obs8_geometry_clean :
    let BP : Set Euc4 := swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing
    let CapA : Set Euc4 := Set.range swarmModelMeridianA.framing
    let CapB : Set Euc4 := Set.range swarmModelMeridianB.framing
    let CoreB : Set Euc4 := Set.range swarmModelMeridianB.core
    let φ1 := v5cObs8Chart1.scaledEmbed
    let φ2 := v5cObs8Chart2.scaledEmbed
    let φ3 := v5cObs8Chart3.scaledEmbed
    Disjoint (φ1 '' BP) (φ2 '' BP) ∧
    Disjoint (φ1 '' BP) (φ3 '' BP) ∧
    Disjoint (φ2 '' BP) (φ3 '' BP) ∧
    Disjoint (φ1 '' CapA) (φ2 '' BP ∪ φ3 '' BP) ∧
    Disjoint (φ2 '' CapA) (φ1 '' BP ∪ φ3 '' BP) ∧
    Disjoint (φ3 '' CapA) (φ1 '' BP ∪ φ2 '' BP) ∧
    Disjoint (φ1 '' CapB) (φ2 '' BP ∪ φ3 '' BP) ∧
    Disjoint (φ2 '' CapB) (φ1 '' BP ∪ φ3 '' BP) ∧
    Disjoint (φ3 '' CapB) (φ1 '' BP ∪ φ2 '' BP) ∧
    Disjoint (φ1 '' CoreB) (φ2 '' CoreB) ∧
    Disjoint (φ1 '' CoreB) (φ3 '' CoreB) ∧
    Disjoint (φ2 '' CoreB) (φ3 '' CoreB) ∧
    Disjoint (swarmModelMeridianA.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
      swarmModelStage.toThickened.thickening ∧
    Disjoint (swarmModelMeridianB.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
      swarmModelStage.toThickened.thickening := by
  intro BP CapA CapB CoreB φ1 φ2 φ3
  have hφ1_eq : φ1 = v5cObs8Map1 := funext v5cObs8Chart1_scaledEmbed
  have hφ2_eq : φ2 = v5cObs8Map2 := funext v5cObs8Chart2_scaledEmbed
  have hφ3_eq : φ3 = v5cObs8Map3 := funext v5cObs8Chart3_scaledEmbed
  have hBP_norm {z : Euc4} (hz : z ∈ BP) :
      (62 / 64 : ℝ) ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 66 / 64 ∧
      (62 / 64 : ℝ) ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ 66 / 64 := by
    rcases hz with hB | ⟨p, rfl⟩
    · exact v5c_modelBody_bounds hB
    · exact v5c_modelPuncture_bounds p
  have hCapA_norm {z : Euc4} (hz : z ∈ CapA) :
      ‖euc4FstCLM z‖ ≤ 66 / 64 ∧ (62 / 64 : ℝ) ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ 66 / 64 := by
    rcases hz with ⟨p, rfl⟩
    have h := v5c_modelCapA_bounds p
    have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    exact ⟨h.1.trans (by nlinarith), h.2.1, h.2.2⟩
  have hCapB_norm {z : Euc4} (hz : z ∈ CapB) :
      ‖euc4FstCLM z‖ ≤ 66 / 64 ∧ ‖euc4SndCLM z‖ ≤ 66 / 64 := by
    rcases hz with ⟨p, rfl⟩
    have h := v5c_modelCapB_rigid_bounds p
    have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    exact ⟨h.2.2.2.1, h.2.2.2.2.trans (by nlinarith)⟩
  have hφ1_BP {y : Euc4} (hy : y ∈ φ1 '' BP) : y 0 < -(1 / 2 : ℝ) := by
    rcases hy with ⟨z, hz, rfl⟩; rw [hφ1_eq]
    have hb := hBP_norm hz; exact v5c_phi1_BPC_y0_lt hb.2.1 hb.2.2.1
  have hφ2_BP {y : Euc4} (hy : y ∈ φ2 '' BP) : (1 / 2 : ℝ) < y 0 := by
    rcases hy with ⟨z, hz, rfl⟩; rw [hφ2_eq]
    have hb := hBP_norm hz; exact v5c_phi2_BPC_y0_gt hb.2.1 hb.2.2.1
  have hφ3_BP {y : Euc4} (hy : y ∈ φ3 '' BP) :
      (4 / 100 : ℝ) < y 0 ∧ y 0 < 12 / 100 ∧ y 1 ^ 2 + y 2 ^ 2 ≤ 14 / 10000 ∧
      (33 / 1000 : ℝ) ^ 2 ≤ (y 0 - v5cObs8L) ^ 2 + y 3 ^ 2 := by
    rcases hy with ⟨z, hz, rfl⟩; rw [hφ3_eq]
    have hb := hBP_norm hz
    have hbox := v5c_phi3_box_bounds hb.2.1 hb.2.2.2
    refine ⟨hbox.1, hbox.2.1, hbox.2.2, ?_⟩
    have hsq : (v5cObs8Map3 z 0 - v5cObs8L) ^ 2 + v5cObs8Map3 z 3 ^ 2 =
        v5cObs8S3 ^ 2 * ‖euc4FstCLM z‖ ^ 2 := by
      rw [(v5c_euc4_fst_snd_norm_sq z).1]
      change (v5cObs8L + v5cObs8S3 * z 0 - v5cObs8L) ^ 2 + (v5cObs8S3 * z 1) ^ 2 = _
      ring
    rw [hsq]; unfold v5cObs8S3; nlinarith [hb.1]
  have hφ1_CapB_y0 {y : Euc4} (hy : y ∈ φ1 '' CapB) : y 0 ≤ 83 / 1000 := by
    rcases hy with ⟨_, ⟨p, rfl⟩, rfl⟩; rw [hφ1_eq]
    have hb := v5c_modelCapB_rigid_bounds p
    change v5cObs8Rigid _ 0 - v5cObs8Kappa * (v5cObs8Rigid _ 1 ^ 2 + v5cObs8Rigid _ 2 ^ 2) ≤ _
    unfold v5cObs8Kappa; nlinarith [sq_nonneg (v5cObs8Rigid (swarmModelMeridianB.framing p) 1),
      sq_nonneg (v5cObs8Rigid (swarmModelMeridianB.framing p) 2)]
  have hφ2_CapB_y0 {y : Euc4} (hy : y ∈ φ2 '' CapB) : -(83 / 1000 : ℝ) ≤ y 0 := by
    rcases hy with ⟨_, ⟨p, rfl⟩, rfl⟩; rw [hφ2_eq]
    have hb := v5c_modelCapB_rigid_bounds p
    change -(v5cObs8Rigid _ 0) + v5cObs8Kappa * (v5cObs8Rigid _ 1 ^ 2 + v5cObs8Rigid _ 2 ^ 2) ≥ _
    unfold v5cObs8Kappa; nlinarith [sq_nonneg (v5cObs8Rigid (swarmModelMeridianB.framing p) 1),
      sq_nonneg (v5cObs8Rigid (swarmModelMeridianB.framing p) 2)]
  have hCoreB_01 (x : ClosedD2) :
      (swarmModelMeridianB.core x) 0 = v5cObs8RStar * Real.cos (1 / 16) ∧
      (swarmModelMeridianB.core x) 1 = v5cObs8RStar * Real.sin (1 / 16) := by
    rw [swarmModelMeridianB_core_apply]
    constructor
    · change swarmMeridianNormalB 0 = _
      simp only [swarmMeridianNormalB, PiLp.smul_apply, smul_eq_mul, rotAngle2D, torusBaseE0,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      norm_num [v5cObs8RStar]
    · change swarmMeridianNormalB 1 = _
      simp only [swarmMeridianNormalB, PiLp.smul_apply, smul_eq_mul, rotAngle2D, torusBaseE0,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      norm_num [v5cObs8RStar]
  have hCoreB_a3 (x : ClosedD2) : v5cObs8Rigid (swarmModelMeridianB.core x) 3 < -(5 / 1000 : ℝ) := by
    obtain ⟨h0, h1⟩ := hCoreB_01 x
    have ha3 : v5cObs8Rigid (swarmModelMeridianB.core x) 3 =
        -(v5cObs8RStar * Real.sin (1 / 160)) := by
      change -Real.sin v5cObs8ThetaStar * (swarmModelMeridianB.core x) 0 +
          Real.cos v5cObs8ThetaStar * (swarmModelMeridianB.core x) 1 = _
      rw [h0, h1]
      have hdiff : (1 / 16 : ℝ) - v5cObs8ThetaStar = -(1 / 160 : ℝ) := by norm_num [v5cObs8ThetaStar]
      have hsub := Real.sin_sub (1 / 16 : ℝ) v5cObs8ThetaStar
      rw [hdiff, Real.sin_neg] at hsub
      linear_combination -v5cObs8RStar * hsub
    rw [ha3]
    have hsg : (1 / 160 : ℝ) - (1 / 160 : ℝ) ^ 3 / 6 < Real.sin (1 / 160) :=
      Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 160)
    unfold v5cObs8RStar; linarith
  have hCoreB3_box {y : Euc4} (hy : y ∈ φ3 '' CoreB) :
      (11 / 100 : ℝ) < y 0 ∧ y 1 ^ 2 + y 2 ^ 2 ≤ 14 / 10000 := by
    rcases hy with ⟨_, ⟨x, rfl⟩, rfl⟩; rw [hφ3_eq]
    have hp : swarmModelMeridianB.core x = swarmModelMeridianB.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
    have hbn := hCapB_norm ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hp.symm⟩
    have hbox := v5c_phi3_box_bounds hbn.1 hbn.2
    refine ⟨?_, hbox.2.2⟩
    have h0 := (hCoreB_01 x).1
    have hc : (1 - (1 / 16 : ℝ) ^ 2 / 2) ≤ Real.cos (1 / 16) := Real.one_sub_sq_div_two_le_cos
    change (11 / 100 : ℝ) < v5cObs8L + v5cObs8S3 * (swarmModelMeridianB.core x) 0
    rw [h0]; unfold v5cObs8L v5cObs8S3 v5cObs8RStar; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun y h1 h2 => by linarith [hφ1_BP h1, hφ2_BP h2]
  · exact Set.disjoint_left.mpr fun y h1 h3 => by linarith [hφ1_BP h1, (hφ3_BP h3).1]
  · exact Set.disjoint_left.mpr fun y h2 h3 => by linarith [hφ2_BP h2, (hφ3_BP h3).2.1]
  · refine Set.disjoint_left.mpr fun y h1 h23 => ?_
    rcases h1 with ⟨z, hz, rfl⟩; rw [hφ1_eq] at h23
    have hb := hCapA_norm hz
    have hy0 := v5c_phi1_BPC_y0_lt hb.1 hb.2.1
    rcases h23 with h2 | h3
    · linarith [hφ2_BP h2]
    · linarith [(hφ3_BP h3).1]
  · refine Set.disjoint_left.mpr fun y h2 h13 => ?_
    rcases h2 with ⟨z, hz, rfl⟩; rw [hφ2_eq] at h13
    have hb := hCapA_norm hz
    have hy0 := v5c_phi2_BPC_y0_gt hb.1 hb.2.1
    rcases h13 with h1 | h3
    · linarith [hφ1_BP h1]
    · linarith [(hφ3_BP h3).2.1]
  · refine Set.disjoint_left.mpr fun y h3 h12 => ?_
    rcases h3 with ⟨z, hz, rfl⟩; rw [hφ3_eq] at h12
    have hb := hCapA_norm hz
    have hbox := v5c_phi3_box_bounds hb.1 hb.2.2
    rcases h12 with h1 | h2
    · linarith [hφ1_BP h1]
    · linarith [hφ2_BP h2]
  · refine Set.disjoint_left.mpr fun y h1 h23 => ?_
    rcases h23 with h2 | h3
    · linarith [hφ1_CapB_y0 h1, hφ2_BP h2]
    · rcases h1 with ⟨_, ⟨p, rfl⟩, rfl⟩; rw [hφ1_eq] at h3
      have hrb := v5c_modelCapB_rigid_bounds p
      have h3b := hφ3_BP h3
      have hy0_dev : |v5cObs8Map1 (swarmModelMeridianB.framing p) 0 - v5cObs8L| ≤ 18 / 1000 := by
        have h12 : v5cObs8Rigid (swarmModelMeridianB.framing p) 1 ^ 2 +
            v5cObs8Rigid (swarmModelMeridianB.framing p) 2 ^ 2 ≤ 14 / 10000 := h3b.2.2.1
        change |v5cObs8Rigid _ 0 - v5cObs8Kappa * (v5cObs8Rigid _ 1 ^ 2 + v5cObs8Rigid _ 2 ^ 2) - v5cObs8L| ≤ _
        unfold v5cObs8L v5cObs8Kappa at *
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v5cObs8Rigid (swarmModelMeridianB.framing p) 1),
          sq_nonneg (v5cObs8Rigid (swarmModelMeridianB.framing p) 2)]
      have hy3 : |v5cObs8Map1 (swarmModelMeridianB.framing p) 3| ≤ 23 / 1000 := hrb.2.2.1
      have hsq1 : (v5cObs8Map1 (swarmModelMeridianB.framing p) 0 - v5cObs8L) ^ 2 ≤ (18 / 1000 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (v5cObs8Map1 (swarmModelMeridianB.framing p) 0 - v5cObs8L)]
      have hsq3 : v5cObs8Map1 (swarmModelMeridianB.framing p) 3 ^ 2 ≤ (23 / 1000 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (v5cObs8Map1 (swarmModelMeridianB.framing p) 3)]
      linarith [h3b.2.2.2]
  · refine Set.disjoint_left.mpr fun y h2 h13 => ?_
    rcases h13 with h1 | h3
    · linarith [hφ2_CapB_y0 h2, hφ1_BP h1]
    · rcases h2 with ⟨_, ⟨p, rfl⟩, rfl⟩; rw [hφ2_eq] at h3
      have hrb := v5c_modelCapB_rigid_bounds p
      have h3b := hφ3_BP h3
      have h12 : v5cObs8Rigid (swarmModelMeridianB.framing p) 1 ^ 2 +
          v5cObs8Rigid (swarmModelMeridianB.framing p) 2 ^ 2 ≤ 14 / 10000 := h3b.2.2.1
      have hy0_lt : v5cObs8Map2 (swarmModelMeridianB.framing p) 0 < 0 := by
        change -(v5cObs8Rigid _ 0) + v5cObs8Kappa * (v5cObs8Rigid _ 1 ^ 2 + v5cObs8Rigid _ 2 ^ 2) < 0
        unfold v5cObs8Kappa; linarith [hrb.1]
      linarith [h3b.1]
  · refine Set.disjoint_left.mpr fun y h3 h12 => ?_
    rcases h3 with ⟨z, hz, rfl⟩; rw [hφ3_eq] at h12
    have hb := hCapB_norm hz
    have hbox := v5c_phi3_box_bounds hb.1 hb.2
    rcases h12 with h1 | h2
    · linarith [hφ1_BP h1]
    · linarith [hφ2_BP h2]
  · refine Set.disjoint_left.mpr fun y h1 h2 => ?_
    rcases h1 with ⟨_, ⟨x1, rfl⟩, rfl⟩
    rcases h2 with ⟨_, ⟨x2, rfl⟩, hEq⟩
    have h3a : (φ1 (swarmModelMeridianB.core x1)) 3 < -(5 / 1000 : ℝ) := by
      rw [hφ1_eq]; exact hCoreB_a3 x1
    have h3b : (5 / 1000 : ℝ) < (φ2 (swarmModelMeridianB.core x2)) 3 := by
      rw [hφ2_eq]
      change (5 / 1000 : ℝ) < -(v5cObs8Rigid (swarmModelMeridianB.core x2) 3)
      linarith [hCoreB_a3 x2]
    rw [hEq] at h3b; linarith
  · refine Set.disjoint_left.mpr fun y h1 h3 => ?_
    have h1_mem : y ∈ φ1 '' CapB := by
      rcases h1 with ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨swarmModelMeridianB.core x, ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, rfl⟩
    linarith [hφ1_CapB_y0 h1_mem, (hCoreB3_box h3).1]
  · refine Set.disjoint_left.mpr fun y h2 h3 => ?_
    rcases h2 with ⟨_, ⟨x, rfl⟩, rfl⟩
    have hp : swarmModelMeridianB.core x = swarmModelMeridianB.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
    have hrb := v5c_modelCapB_rigid_bounds (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← hp] at hrb
    have h3b := hCoreB3_box h3
    rw [hφ2_eq] at h3b
    have h12 : v5cObs8Rigid (swarmModelMeridianB.core x) 1 ^ 2 +
        v5cObs8Rigid (swarmModelMeridianB.core x) 2 ^ 2 ≤ 14 / 10000 := h3b.2
    have hy0_lt : v5cObs8Map2 (swarmModelMeridianB.core x) 0 < 0 := by
      change -(v5cObs8Rigid _ 0) + v5cObs8Kappa * (v5cObs8Rigid _ 1 ^ 2 + v5cObs8Rigid _ 2 ^ 2) < 0
      unfold v5cObs8Kappa; linarith [hrb.1]
    linarith [h3b.1]
  · refine Set.disjoint_left.mpr fun z hA hB => ?_
    rcases hA with ⟨p, hp, rfl⟩
    have h1 := (v5c_modelCapA_bounds p).1
    have h2 := (v5c_modelBody_bounds hB).1
    have hp' : ‖(p.1 : Euc 2)‖ ≤ 1 / 2 := hp
    nlinarith
  · refine Set.disjoint_left.mpr fun z hCap hB => ?_
    rcases hCap with ⟨p, hp, rfl⟩
    have h1 := (v5c_modelCapB_rigid_bounds p).2.2.2.2
    have h2 := (v5c_modelBody_bounds hB).2.2.1
    have hp' : ‖(p.1 : Euc 2)‖ ≤ 1 / 2 := hp
    nlinarith

/-! ## Section 2: Explicit Dual Cancellation 2-Sphere `S²_A ⊂ Euc4 \ (Body₁ ∪ Punc₁ ∪ CapA₁)` -/

/-- Explicit smooth 2-sphere `S²_A` in chart-1 model coordinates (`(s, φ) ∈ [0, π] × ℝ`):
`R₁(s) = 2 sin s`, `R₂(s) = 5/4 - (3/4) cos s`, completely avoiding `Body ∪ Punc ∪ CapA` while
intersecting `CoreB` transversely once (canceling `algInt(CoreA₃, CoreB₁)` to `0`)! -/
def v5cObs8CancelSphere (s φ : ℝ) : Euc4 :=
  euc2ProdToEuc4 ((2 * Real.sin s) • rotAngle2D φ torusBaseE0,
    WithLp.toLp 2 ![(5 / 4 : ℝ) - (3 / 4 : ℝ) * Real.cos s, 0])

theorem v5c_obs8_cancelSphere_disj_BPC_and_hits_coreB :
    (∀ s ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ : ℝ,
      v5cObs8CancelSphere s φ ∉
        swarmModelStage.toThickened.thickening ∪
        Set.range swarmModelPuncture.framing ∪
        Set.range swarmModelMeridianA.framing) ∧
    (∃ s ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ x : ClosedD2,
      v5cObs8CancelSphere s (1 / 16) = swarmModelMeridianB.core x) := by
  constructor
  · intro s hs φ hmem
    have hsin_nn : 0 ≤ Real.sin s := Real.sin_nonneg_of_mem_Icc hs
    have hR1 : ‖euc4FstCLM (v5cObs8CancelSphere s φ)‖ = 2 * Real.sin s := by
      unfold v5cObs8CancelSphere
      rw [v5c_euc4Fst_euc2Prod, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
        Real.norm_of_nonneg (by linarith)]
    have hR2 : ‖euc4SndCLM (v5cObs8CancelSphere s φ)‖ = (5 / 4 : ℝ) - (3 / 4 : ℝ) * Real.cos s := by
      have hc : (5 / 4 : ℝ) - (3 / 4 : ℝ) * Real.cos s ≥ 1 / 2 := by
        linarith [Real.cos_le_one s]
      have hsq : ‖euc4SndCLM (v5cObs8CancelSphere s φ)‖ ^ 2 =
          ((5 / 4 : ℝ) - (3 / 4 : ℝ) * Real.cos s) ^ 2 := by
        rw [(v5c_euc4_fst_snd_norm_sq _).2]
        simp [v5cObs8CancelSphere, euc2ProdToEuc4]
      nlinarith [norm_nonneg (euc4SndCLM (v5cObs8CancelSphere s φ))]
    have hbounds : ‖euc4FstCLM (v5cObs8CancelSphere s φ)‖ ≤ 66 / 64 ∧
        (62 / 64 : ℝ) ≤ ‖euc4SndCLM (v5cObs8CancelSphere s φ)‖ ∧
        ‖euc4SndCLM (v5cObs8CancelSphere s φ)‖ ≤ 66 / 64 := by
      rcases hmem with (hB | ⟨p, hp⟩) | ⟨p, hp⟩
      · have h := v5c_modelBody_bounds hB; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      · rw [← hp]; have h := v5c_modelPuncture_bounds p; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      · rw [← hp]; have h := v5c_modelCapA_bounds p
        have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
        exact ⟨h.1.trans (by nlinarith), h.2.1, h.2.2⟩
    rw [hR1, hR2] at hbounds
    have hcs : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
    nlinarith [hbounds.1, hbounds.2.1, hbounds.2.2]
  · set s0 : ℝ := Real.arcsin (63 / 128)
    have h63_pos : (0 : ℝ) < 63 / 128 := by norm_num
    have h63_lt : (63 / 128 : ℝ) < 1 := by norm_num
    have hs0_pos : 0 < s0 := Real.arcsin_pos.mpr h63_pos
    have hs0_lt : s0 < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr h63_lt
    have hs0_mem : s0 ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hs0_pos, by linarith [Real.pi_pos]⟩
    have hsin_s0 : Real.sin s0 = 63 / 128 := Real.sin_arcsin (by norm_num) (by norm_num)
    have hcos_s0_pos : 0 < Real.cos s0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hs0_lt⟩
    have hcos_s0_sq : Real.cos s0 ^ 2 = 1 - (63 / 128 : ℝ) ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq s0, hsin_s0]
    have hcos_s0_ge : (4 / 5 : ℝ) ≤ Real.cos s0 := by nlinarith
    have hcos_s0_le : Real.cos s0 ≤ 1 := Real.cos_le_one s0
    set r2 : ℝ := (5 / 4 : ℝ) - (3 / 4 : ℝ) * Real.cos s0
    have hr2_pos : 0 ≤ r2 := by dsimp only [r2]; linarith
    have hr2_le : r2 ≤ swarmMeridianRadiusB := by
      dsimp only [r2, swarmMeridianRadiusB]; linarith
    have hrad_pos : (0 : ℝ) < swarmMeridianRadiusB := by norm_num [swarmMeridianRadiusB]
    obtain ⟨w, hw⟩ := swarmDiskShift2D_bijective.2 (swarmMeridianRadiusB⁻¹ • (WithLp.toLp 2 ![r2, 0] : Euc 2))
    have hw_norm : ‖-w‖ ≤ 1 := by
      rw [norm_neg, ← norm_swarmDiskShift2D w, hw, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hrad_pos.le)]
      have hvn : ‖(WithLp.toLp 2 ![r2, 0] : Euc 2)‖ = r2 := by
        have hsq : ‖(WithLp.toLp 2 ![r2, 0] : Euc 2)‖ ^ 2 = r2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![r2, 0] : Euc 2)]
      rw [hvn, inv_mul_le_iff₀ hrad_pos, mul_one]; exact hr2_le
    refine ⟨s0, hs0_mem, ⟨-w, mem_closedBall_zero_iff.mpr hw_norm⟩, ?_⟩
    rw [swarmModelMeridianB_core_apply]
    unfold v5cObs8CancelSphere swarmMeridianNormalB
    congr 1; apply Prod.ext
    · rw [hsin_s0]
      have hrad_eq : (2 : ℝ) * (63 / 128) = (1 - 1 / 64 : ℝ) := by norm_num
      rw [hrad_eq]
    · simp only [neg_neg, hw, smul_smul, mul_inv_cancel₀ hrad_pos.ne', one_smul]; rfl

/-! ## Section 3: 2-Slit-Plane Winding Loop on `basisA(ParTorus)` & Main Obstruction 8 Theorem -/

/-- Piecewise-linear circle angle `ψ(t)` traversing `[-π/4, π/2]` on `[0, 1/2]` and
`[π/2, 7π/4]` on `[1/2, 1]`. -/
def v5cObs8Psi (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then -(Real.pi / 4) + (3 * Real.pi / 2) * t
  else (Real.pi / 2) + (5 * Real.pi / 2) * (t - 1 / 2)

private lemma v5cObs8Psi_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    v5cObs8Psi t = -(Real.pi / 4) + (3 * Real.pi / 2) * t := by
  unfold v5cObs8Psi; split_ifs; rfl; contradiction

private lemma v5cObs8Psi_of_gt {t : ℝ} (ht : ¬ t ≤ 1 / 2) :
    v5cObs8Psi t = (Real.pi / 2) + (5 * Real.pi / 2) * (t - 1 / 2) := by
  unfold v5cObs8Psi; split_ifs; contradiction; rfl

private lemma continuous_v5cObs8Psi : Continuous v5cObs8Psi := by
  have h1 : ContinuousOn (fun t : ℝ => -(Real.pi / 4) + (3 * Real.pi / 2) * t) (Set.Iic (1 / 2 : ℝ)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have h2 : ContinuousOn (fun t : ℝ => (Real.pi / 2) + (5 * Real.pi / 2) * (t - 1 / 2)) (Set.Ici (1 / 2 : ℝ)) :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  rw [← continuousOn_univ]
  have hu : (Set.univ : Set ℝ) = Set.Iic (1 / 2 : ℝ) ∪ Set.Ici (1 / 2 : ℝ) := by
    ext t; simp
  rw [hu]
  refine (h1.congr fun t ht => v5cObs8Psi_of_le (Set.mem_Iic.mp ht)).union_of_isClosed
    (h2.congr fun t ht => by
      unfold v5cObs8Psi; split_ifs with hle
      · have heq : t = 1 / 2 := le_antisymm hle ht
        rw [heq]; ring
      · rfl)
    isClosed_Iic isClosed_Ici

/-- Explicit continuous periodic `BoundaryS1` loop pulling back `basisA` of ANY parallel torus at `k₃`
into a 2-slit-plane winding-`+1` loop under `v5cObs8LinkMap`. -/
def v5cObs8Loop (t : ℝ) : BoundaryS1 :=
  ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (-rotAngle2D (v5cObs8Psi t) torusBaseE0),
    mem_sphere_zero_iff_norm.mpr (by
      have h := norm_swarmPuncDiskDiffeo2D
        (swarmPuncDiskDiffeo2D.toEquiv.symm (-rotAngle2D (v5cObs8Psi t) torusBaseE0))
      rw [Equiv.apply_symm_apply, norm_neg, norm_rotAngle2D, norm_torusBaseE0] at h
      exact h.symm)⟩

private lemma continuous_v5cObs8Loop : Continuous v5cObs8Loop := by
  refine Continuous.subtype_mk ?_ _
  have hrot : Continuous (fun t : ℝ => -rotAngle2D (v5cObs8Psi t) torusBaseE0) := by
    have hEq : (fun t : ℝ => -rotAngle2D (v5cObs8Psi t) torusBaseE0) =
        fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![-Real.cos (v5cObs8Psi t), -Real.sin (v5cObs8Psi t)] := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (Real.continuous_cos.comp continuous_v5cObs8Psi).neg
    · exact (Real.continuous_sin.comp continuous_v5cObs8Psi).neg
  exact swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp hrot

private lemma v5cObs8Loop_periodic : v5cObs8Loop 0 = v5cObs8Loop 1 := by
  apply Subtype.ext; change swarmPuncDiskDiffeo2D.toEquiv.symm _ = swarmPuncDiskDiffeo2D.toEquiv.symm _
  congr 2
  have h0 : v5cObs8Psi 0 = -(Real.pi / 4) := by unfold v5cObs8Psi; norm_num
  have h1 : v5cObs8Psi 1 = -(Real.pi / 4) + 2 * Real.pi := by
    rw [v5cObs8Psi_of_gt (by norm_num)]; ring
  rw [h0, h1]
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma v5c_swarmShiftAngle_psi_bounds :
    -(Real.pi / 2) < swarmShiftAngle (v5cObs8Psi 0) ∧
    swarmShiftAngle (v5cObs8Psi 0) < 0 ∧
    0 < swarmShiftAngle (v5cObs8Psi (1 / 2)) ∧
    swarmShiftAngle (v5cObs8Psi (1 / 2)) < Real.pi / 2 ∧
    swarmShiftAngle (v5cObs8Psi 1) < 2 * Real.pi := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hsq2_sq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsq2_lo : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have hsq2_hi : Real.sqrt 2 / 2 < 3 / 4 := by
    nlinarith [Real.sqrt_nonneg 2]
  have h0_eq : v5cObs8Psi 0 = -(Real.pi / 4) := by unfold v5cObs8Psi; norm_num
  have hhalf_eq : v5cObs8Psi (1 / 2) = Real.pi / 2 := by
    rw [v5cObs8Psi_of_le (le_refl _)]; ring
  have h1_eq : v5cObs8Psi 1 = -(Real.pi / 4) + 2 * Real.pi := by
    rw [v5cObs8Psi_of_gt (by norm_num)]; ring
  have hs0 : swarmShiftAngle (v5cObs8Psi 0) = -(Real.pi / 4) + 1 / 16 + (7 / 8) * (Real.sqrt 2 / 2) := by
    rw [h0_eq]; unfold swarmShiftAngle; rw [Real.sin_neg, Real.sin_pi_div_four]; ring
  have hsh : swarmShiftAngle (v5cObs8Psi (1 / 2)) = Real.pi / 2 + 1 / 16 - 7 / 8 := by
    rw [hhalf_eq]; unfold swarmShiftAngle; rw [Real.sin_pi_div_two]; ring
  have hs1 : swarmShiftAngle (v5cObs8Psi 1) = swarmShiftAngle (v5cObs8Psi 0) + 2 * Real.pi := by
    rw [h1_eq, ← h0_eq, swarmShiftAngle_add_two_pi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **2-Slit-Plane Winding Proof on Parallel-Torus `basisA` (`v5c_obs8_parTorus_basisA_twoSlit`)**. -/
theorem v5c_obs8_parTorus_basisA_twoSlit
    (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    let hoff : |8 * α| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    let pt (t : ℝ) : Euc4 := v5cObs8Map3 (swarmMeridianAExt (handleToEuc4
      (swarmParAttachingCoord sgn hoff hρ0 hρ
        ⟨(boundaryS1ToD2 (v5cObs8Loop t), ⟨0, mem_closedBall_self zero_le_one⟩), (v5cObs8Loop t).2⟩).1))
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < (v5cObs8LinkMap (pt t)).re) ∧
    (∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ¬ (0 ≤ (v5cObs8LinkMap (pt t)).re ∧ (v5cObs8LinkMap (pt t)).im = 0)) ∧
    (v5cObs8LinkMap (pt 0)).im < 0 ∧
    0 < (v5cObs8LinkMap (pt (1 / 2))).im := by
  intro hoff pt
  set R1 : ℝ := 1 + (Real.cos α + Real.sin α) / 64
  set R2 : ℝ := 1 + (Real.cos α - Real.sin α) / 64
  have hcos_α : (1 - (1 / 16 : ℝ) ^ 2 / 2) ≤ Real.cos α := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := α)
    have h2 : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
    linarith
  have hsin_α : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα
  have hR1_gt : 1 < R1 := by dsimp only [R1]; linarith [(abs_le.mp hsin_α).1]
  have hR1_le : R1 ≤ 66 / 64 := by dsimp only [R1]; linarith [Real.cos_le_one α, (abs_le.mp hsin_α).2]
  have hR2_le : R2 ≤ 66 / 64 := by dsimp only [R2]; linarith [Real.cos_le_one α, (abs_le.mp hsin_α).1]
  have hR2_pos : 0 < R2 := by dsimp only [R2]; linarith [(abs_le.mp hsin_α).2]
  have hpt_coords (t : ℝ) :
      let θ := swarmShiftAngle (v5cObs8Psi t)
      pt t 0 = v5cObs8L + v5cObs8S3 * (R1 * Real.cos θ) ∧
      pt t 3 = v5cObs8S3 * (R1 * Real.sin θ) ∧
      pt t 1 ^ 2 + pt t 2 ^ 2 = (v5cObs8S3 * R2) ^ 2 := by
    intro θ
    set z : Euc4 := swarmMeridianAExt (handleToEuc4
      (swarmParAttachingCoord sgn hoff hρ0 hρ
        ⟨(boundaryS1ToD2 (v5cObs8Loop t), ⟨0, mem_closedBall_self zero_le_one⟩), (v5cObs8Loop t).2⟩).1)
    have hz_eq : z = euc2ProdToEuc4 (R1 • rotAngle2D θ torusBaseE0,
        R2 • rotAngle2D (swarmShiftAngle 0) torusBaseE0) := by
      dsimp only [z, swarmMeridianAExt, handleToEuc4, swarmParAttachingCoord, boundaryS1ToD2, v5cObs8Loop]
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, Equiv.apply_symm_apply, neg_neg,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, mul_zero, add_zero, zero_div]
      have h8 : 8 * α / 8 = α := by ring
      rw [h8, swarmDiskShift2D_on_sphere (by rw [norm_rotAngle2D, norm_torusBaseE0]),
        swarmAngleShift2D_rotBase]
    have hz0 : z 0 = R1 * Real.cos θ := by rw [hz_eq]; simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
    have hz1 : z 1 = R1 * Real.sin θ := by rw [hz_eq]; simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
    have hz23 : z 2 ^ 2 + z 3 ^ 2 = R2 ^ 2 := by
      rw [← (v5c_euc4_fst_snd_norm_sq z).2, hz_eq, v5c_euc4Snd_euc2Prod,
        norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one, Real.norm_of_nonneg hR2_pos.le]
    refine ⟨?_, ?_, ?_⟩
    · change v5cObs8L + v5cObs8S3 * z 0 = _; rw [hz0]
    · change v5cObs8S3 * z 1 = _; rw [hz1]
    · change (v5cObs8S3 * z 2) ^ 2 + (v5cObs8S3 * z 3) ^ 2 = _; linear_combination v5cObs8S3 ^ 2 * hz23
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := v5c_swarmShiftAngle_psi_bounds
  have hs3_pos : (0 : ℝ) < v5cObs8S3 := by norm_num [v5cObs8S3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hpsi_lo : v5cObs8Psi 0 ≤ v5cObs8Psi t := by
      rw [v5cObs8Psi_of_le (by norm_num), v5cObs8Psi_of_le ht.2]
      nlinarith [Real.pi_pos, ht.1]
    have hpsi_hi : v5cObs8Psi t ≤ v5cObs8Psi (1 / 2) := by
      rw [v5cObs8Psi_of_le ht.2, v5cObs8Psi_of_le (le_refl _)]
      nlinarith [Real.pi_pos, ht.2]
    have hθ_lo : -(Real.pi / 2) < swarmShiftAngle (v5cObs8Psi t) :=
      lt_of_lt_of_le hb1 (strictMono_swarmShiftAngle.monotone hpsi_lo)
    have hθ_hi : swarmShiftAngle (v5cObs8Psi t) < Real.pi / 2 :=
      lt_of_le_of_lt (strictMono_swarmShiftAngle.monotone hpsi_hi) hb4
    have hcos_pos : 0 < Real.cos (swarmShiftAngle (v5cObs8Psi t)) :=
      Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
    obtain ⟨hc0, _, hc12⟩ := hpt_coords t
    have hpos : 0 < pt t 0 - v5cObs8FPlus (pt t 1) (pt t 2) := by
      unfold v5cObs8FPlus; rw [hc0, hc12]
      have h1 : 0 < v5cObs8S3 * (R1 * Real.cos (swarmShiftAngle (v5cObs8Psi t))) := by positivity
      have h2 : 0 ≤ v5cObs8Kappa * (v5cObs8S3 * R2) ^ 2 := by unfold v5cObs8Kappa; positivity
      linarith
    exact lt_of_lt_of_le hpos (le_max_left _ _)
  · intro t ht ⟨hre, him⟩
    have hpsi_lo : v5cObs8Psi (1 / 2) ≤ v5cObs8Psi t := by
      rw [v5cObs8Psi_of_le (le_refl _)]
      by_cases hle : t ≤ 1 / 2
      · rw [v5cObs8Psi_of_le hle, le_antisymm hle ht.1]
      · rw [v5cObs8Psi_of_gt hle]; nlinarith [Real.pi_pos, ht.1]
    have hpsi_hi : v5cObs8Psi t ≤ v5cObs8Psi 1 := by
      rw [v5cObs8Psi_of_gt (t := 1) (by norm_num)]
      by_cases hle : t ≤ 1 / 2
      · rw [v5cObs8Psi_of_le hle, le_antisymm hle ht.1]; nlinarith [Real.pi_pos]
      · rw [v5cObs8Psi_of_gt hle]; nlinarith [Real.pi_pos, ht.2]
    set θ := swarmShiftAngle (v5cObs8Psi t)
    have hθ_pos : 0 < θ := lt_of_lt_of_le hb3 (strictMono_swarmShiftAngle.monotone hpsi_lo)
    have hθ_lt : θ < 2 * Real.pi := lt_of_le_of_lt (strictMono_swarmShiftAngle.monotone hpsi_hi) hb5
    obtain ⟨hc0, hc3, hc12⟩ := hpt_coords t
    have hsin0 : Real.sin θ = 0 := by
      have him' : pt t 3 = 0 := him
      rw [hc3] at him'
      have hne : v5cObs8S3 * R1 ≠ 0 := mul_ne_zero hs3_pos.ne' (by linarith)
      exact (mul_eq_zero.mp (by linear_combination him')).resolve_left hne
    have hθ_pi : θ = Real.pi := by
      rcases lt_trichotomy θ Real.pi with hlt | heq | hgt
      · exfalso; linarith [Real.sin_pos_of_pos_of_lt_pi hθ_pos hlt]
      · exact heq
      · exfalso
        have hneg : Real.sin (θ - 2 * Real.pi) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
        rw [Real.sin_sub_two_pi] at hneg; linarith
    have hcos_neg : Real.cos θ = -1 := by rw [hθ_pi, Real.cos_pi]
    have h1 : pt t 0 - v5cObs8FPlus (pt t 1) (pt t 2) < 0 := by
      unfold v5cObs8FPlus; rw [hc0, hc12, hcos_neg]
      unfold v5cObs8Kappa v5cObs8S3; nlinarith
    have h2 : v5cObs8FMinus (pt t 1) (pt t 2) - pt t 0 < 0 := by
      unfold v5cObs8FMinus; rw [hc0, hc12, hcos_neg]
      unfold v5cObs8L v5cObs8Kappa v5cObs8S3; nlinarith
    have hmax : max (pt t 0 - v5cObs8FPlus (pt t 1) (pt t 2))
        (v5cObs8FMinus (pt t 1) (pt t 2) - pt t 0) < 0 := max_lt h1 h2
    exact not_lt.mpr hre hmax
  · obtain ⟨_, hc3, _⟩ := hpt_coords 0
    change pt 0 3 < 0; rw [hc3]
    have hs : Real.sin (swarmShiftAngle (v5cObs8Psi 0)) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt hb2 (by linarith [Real.pi_pos])
    exact mul_neg_of_pos_of_neg hs3_pos (mul_neg_of_pos_of_neg (by linarith) hs)
  · obtain ⟨_, hc3, _⟩ := hpt_coords (1 / 2)
    change 0 < pt (1 / 2) 3; rw [hc3]
    have hs : 0 < Real.sin (swarmShiftAngle (v5cObs8Psi (1 / 2))) :=
      Real.sin_pos_of_pos_of_lt_pi hb3 (by linarith [Real.pi_pos])
    exact mul_pos hs3_pos (mul_pos (by linarith) hs)

/-- **FLAGSHIP OBSTRUCTION 8 THEOREM (`v5c_obstruction8_no_round2ExactCoreUpdate`)**:
For ANY `Qv : P1APreparedStage3Output_v5 η P` on `M = Euc4`, `hLift : SwarmCliffordModelLiftEq_v5 Qv`,
`S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift`, and
`S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch`:
whenever three indices `k₁, k₂, k₃ : Qv.Q.S.κ` carry the three clean global `C^∞` charts
`(v5cObs8Chart1, v5cObs8Chart2, v5cObs8Chart3)` (which satisfy ALL body/puncture/cap-foreign
disjointnesses AND both of `#62`'s proposed `v5_R2` fields!) and ANY puncture `j` of ANY stage
`S1.T k_src` is a `.parallelTorus k₃ sgn α ρ_par` pointing to `k₃`, the Round-2 exact-contraction
target `SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1` is **UNCONDITIONALLY EMPTY**! -/
theorem v5c_obstruction8_no_round2ExactCoreUpdate
    {η η_branch η_capB : ControlRadius}
    {r : Euc4 → HalfLine} {K : Set Euc4} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (k₁ k₂ k₃ k_src : Qv.Q.S.κ)
    (hchart1 : (Qv.Q.cornerChart k₁).chart.scaledEmbed = v5cObs8Chart1.scaledEmbed)
    (hchart2 : (Qv.Q.cornerChart k₂).chart.scaledEmbed = v5cObs8Chart2.scaledEmbed)
    (hchart3 : (Qv.Q.cornerChart k₃).chart.scaledEmbed = v5cObs8Chart3.scaledEmbed)
    (j : Fin (S1.C k_src).g)
    (sgn : Bool) (α ρ_par : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (hbasisA : ∀ p : attachingRegion,
      (S1.t k_src).torusMap j (torusBasisAMap p) =
        ((Qv.capSmooth k₃ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k₃).symm))).swarmParSubCap
          sgn (show |8 * α| ≤ 1 / 2 by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
          hρ0 hρ).disc.framing p.1) :
    IsEmpty (SwarmV5.SwarmRound2ExactCoreUpdateData (η_branch := η_branch) (η_capB := η_capB) S2_r1) := by
  obtain ⟨hG, _, hstage_A, _⟩ := S1.stage1_basis_props k_src
  set j' : Fin (S1.T k_src).stage.toThickened.genus := j.cast hG.symm
  have hoff : |8 * α| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hbasis_eval (t : ℝ) :
      ((S1.T k_src).stage.toThickened.basisA j').map
        ⟨(boundaryS1ToD2 (v5cObs8Loop t), ⟨0, mem_closedBall_self zero_le_one⟩), (v5cObs8Loop t).2⟩ =
      v5cObs8Map3 (swarmMeridianAExt (handleToEuc4
        (swarmParAttachingCoord sgn hoff hρ0 hρ
          ⟨(boundaryS1ToD2 (v5cObs8Loop t), ⟨0, mem_closedBall_self zero_le_one⟩), (v5cObs8Loop t).2⟩).1)) := by
    let p0 : attachingRegion :=
      ⟨(boundaryS1ToD2 (v5cObs8Loop t), ⟨0, mem_closedBall_self zero_le_one⟩), (v5cObs8Loop t).2⟩
    rw [hstage_A j p0, hbasisA p0]
    have hsub := ((Qv.capSmooth k₃ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k₃).symm))).swarmParSubCap
      sgn hoff hρ0 hρ).disc.agrees_boundary p0
    rw [hsub]
    change (preparedCapBoundary (Qv.Q.transverseSurface k₃)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k₃).symm))).map (swarmParAttachingCoord sgn hoff hρ0 hρ p0) = _
    rw [hLift.basisA_map_eq k₃, hchart3, v5cObs8Chart3_scaledEmbed]
    congr 1
    exact (swarmModelMeridianA.agrees_boundary (swarmParAttachingCoord sgn hoff hρ0 hρ p0)).symm
  obtain ⟨hFirst, hSecond, h0_im, hHalf_im⟩ := v5c_obs8_parTorus_basisA_twoSlit sgn hα hρ0 hρ
  refine v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs S2_r1 k₁ k₂ k_src j'
    continuous_v5cObs8LinkMap ?_ v5cObs8Loop continuous_v5cObs8Loop.continuousOn v5cObs8Loop_periodic
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [hchart1, hchart2]
    exact v5c_obs8_zero_set_subset_slabs x hx
  · intro t ht; rw [hbasis_eval t]; exact hFirst t ht
  · intro t ht; rw [hbasis_eval t]; exact hSecond t ht
  · rw [hbasis_eval 0]; exact h0_im
  · rw [hbasis_eval (1 / 2)]; exact hHalf_im

end ModelNormBounds

#print axioms v5c_obs8_geometry_clean
#print axioms v5c_obs8_cancelSphere_disj_BPC_and_hits_coreB
#print axioms v5c_obs8_parTorus_basisA_twoSlit
#print axioms v5c_obstruction8_no_round2ExactCoreUpdate

end SwarmV5Close

end Poincare4DModern.Core
