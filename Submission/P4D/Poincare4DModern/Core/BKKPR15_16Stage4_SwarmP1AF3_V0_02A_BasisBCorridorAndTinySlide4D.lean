import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01C1_ModelCollectAndNotch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01C_Sub31V2Close4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C & `Sub3.1` V2 Helper — Module 02A: `basisB` Commutator Corridor & Tiny Boundary-Slide Diffeomorphism
(`BKKPR15_16Stage4_SwarmP1AF3_V0_02A_BasisBCorridorAndTinySlide4D`)

Provides the two exact geometric building blocks that discharge `hDisc_open_slope_off_capBdy`
(`c = 0`) in `Sub3.2` Step C WITHOUT `hDisj_MB` (resolving Obstruction 13 `#69` and the
`v0Scale1 δ '' exactNeck ∩ b_B` latitude-circle obstruction simultaneously):

1. **Section 1 (`basisB` Commutator Corridor — Algebraic `cliffRhoSq` Clearance)**:
   - `v0_cliffRhoSq_meridianB_attaching` & `v0_cliffRhoSq_meridianA_attaching`: proves
     `cliffRhoSq = cliffR0 ^ 2` identically on ALL of `swarmModelMeridianB.framing '' attachingRegion`
     and `swarmModelMeridianA.framing '' attachingRegion`.
   - `v0_cliffRhoSq_swarmParTorusMap`: proves the exact identity
     `cliffRhoSq (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)) =`
     `cliffR0 ^ 2 * ‖normalStripMap α ρ (swarmParFlipV1 sgnV1 v)‖ ^ 2` on `|v 0| < 5/4, |v 1| < 5/4`.
   - `v0_exists_parTorus_corridor_disj_capBdy`: proves that for EVERY `0 < ε ≤ 1/8`,
     `|α| ≤ 1/16`, `0 < ρ ≤ 1/32`, there exists `δ_x > 0` such that on BOTH the vertical
     corridor `|x| ≤ δ_x` (`v ≈ (-(1 + ε), 0)`) AND the back line `v = (+(1 + ε), 0)` of
     `S32C_03.s32c_stage2_basisB_commutator_cap` (and `s32c_stage2_basisA_commutator_cap`),
     `cliffRhoSq > cliffR0 ^ 2` strictly — hence **100% disjoint from `⋃ k, b_A k ∪ b_B k`**!

2. **Section 2 (Arbitrarily-Tiny `K_bdy_slab`-Supported Angular Slide Diffeomorphism `v0_exists_tinyBdySlide_diffeo`)**:
   - Let `v0ModelBdySlab := swarmModelMeridianB.framing '' {p : StandardHandle | ‖p.1‖ = 1 ∧ p.2 1 = 0} ⊆ v0ModelOuterSlab`.
   - For ANY `η_0 > 0` and sufficiently small `δ > 0`, constructs a norm-preserving
     `φ_ang : SmoothEucDiffeo 4` supported strictly inside `Metric.thickening η_0 v0ModelBdySlab`
     (hence fixing ALL obstacles disjoint from `exactNeckAndSlab m` — ZERO `sub24_Ksup_model`
     assumption needed!) that preserves `‖euc4FstCLM z‖` and `‖euc4SndCLM z‖` identically,
     keeps `φ_ang (v0Scale1 δ z) ∉ v0ModelNeckAndSlab` for all `z ∈ v0ModelNeckAndSlab`,
     and maps EVERY `z ∈ v0ModelExactNeck ∪ v0ModelOuterSlab_contractionSheets` strictly OUT of
     `swarmModelMeridianB.framing '' attachingRegion` (`b_B m`) and `b_A m`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Exact `cliffRhoSq` Identities & `basisB` Commutator Corridor Clearance -/

section BasisBCorridor

/-- Every point of `swarmModelMeridianB.framing` on `attachingRegion` (`‖u‖ = 1, ‖w‖ ≤ 1`)
lies strictly on the 3-hypersurface `cliffRhoSq = cliffR0 ^ 2` (`= 2 / 64 ^ 2`), with
`‖euc4SndCLM‖ ≤ 8081 / 8192`. -/
lemma v0_meridianB_attaching_bounds (p : attachingRegion) :
    cliffRhoSq (swarmModelMeridianB.framing p.1) = cliffR0 ^ 2 ∧
    ‖euc4SndCLM (swarmModelMeridianB.framing p.1)‖ ≤ 8081 / 8192 ∧
    ‖euc4FstCLM (swarmModelMeridianB.framing p.1)‖ =
      1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by
  set t : ℝ := (p.1.2 : Euc 2) 1 / 8
  have ht_le : |t| ≤ 1 / 8 := by
    have hw := mem_closedBall_zero_iff.mp p.1.2.2
    have hw1 : |(p.1.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans hw
    dsimp only [t]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hc_abs : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have hs_abs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have hr1_pos : 0 < 1 - (Real.cos t + Real.sin t) / 64 := by
    linarith [(abs_le.mp hc_abs).2, (abs_le.mp hs_abs).2]
  have hr2_pos : 0 < 1 - (Real.cos t - Real.sin t) / 64 := by
    linarith [(abs_le.mp hc_abs).2, (abs_le.mp hs_abs).1]
  have hu_norm : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hfst : ‖euc4FstCLM (swarmModelMeridianB.framing p.1)‖ = 1 - (Real.cos t + Real.sin t) / 64 := by
    change ‖euc4FstCLM (swarmMeridianBExt (handleToEuc4 p.1))‖ = _
    unfold swarmMeridianBExt
    have h1 : euc4FstCLM (euc2ProdToEuc4
        ((1 - (Real.cos ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8) +
            Real.sin ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle ((euc4SndCLM (handleToEuc4 p.1)) 0 / 8)) torusBaseE0,
         (1 - (Real.cos ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8) -
            Real.sin ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8)) / 64) •
          swarmDiskShift2D (-euc4FstCLM (handleToEuc4 p.1)))) =
        (1 - (Real.cos t + Real.sin t) / 64) •
          rotAngle2D (swarmShiftAngle ((p.1.2 : Euc 2) 0 / 8)) torusBaseE0 := by
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, t]
    rw [h1, norm_smul, Real.norm_of_nonneg hr1_pos.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hsnd : ‖euc4SndCLM (swarmModelMeridianB.framing p.1)‖ = 1 - (Real.cos t - Real.sin t) / 64 := by
    change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p.1))‖ = _
    unfold swarmMeridianBExt
    have h2 : euc4SndCLM (euc2ProdToEuc4
        ((1 - (Real.cos ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8) +
            Real.sin ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle ((euc4SndCLM (handleToEuc4 p.1)) 0 / 8)) torusBaseE0,
         (1 - (Real.cos ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8) -
            Real.sin ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8)) / 64) •
          swarmDiskShift2D (-euc4FstCLM (handleToEuc4 p.1)))) =
        (1 - (Real.cos t - Real.sin t) / 64) • swarmDiskShift2D (-(p.1.1 : Euc 2)) := by
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, t]
    rw [h2, norm_smul, Real.norm_of_nonneg hr2_pos.le, norm_swarmDiskShift2D, norm_neg, hu_norm, mul_one]
  have hrho : cliffRhoSq (swarmModelMeridianB.framing p.1) = cliffR0 ^ 2 := by
    unfold cliffRhoSq cliffR0
    rw [hfst, hsnd, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith
  have hr2_ub : 1 - (Real.cos t - Real.sin t) / 64 ≤ 8081 / 8192 := by
    have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
    have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht_le)).2
    have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht_le, abs_nonneg t]
    linarith
  exact ⟨hrho, by rw [hsnd]; exact hr2_ub, hfst⟩

/-- Every point of `swarmModelMeridianA.framing` on `attachingRegion` (`‖u‖ = 1, ‖w‖ ≤ 1`)
also lies strictly on `cliffRhoSq = cliffR0 ^ 2` with `‖euc4SndCLM‖ > 1`. -/
lemma v0_meridianA_attaching_bounds (p : attachingRegion) :
    cliffRhoSq (swarmModelMeridianA.framing p.1) = cliffR0 ^ 2 ∧
    (1 : ℝ) < ‖euc4SndCLM (swarmModelMeridianA.framing p.1)‖ := by
  set t : ℝ := (p.1.2 : Euc 2) 1 / 8
  have ht_le : |t| ≤ 1 / 8 := by
    have hw := mem_closedBall_zero_iff.mp p.1.2.2
    have hw1 : |(p.1.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans hw
    dsimp only [t]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hc_abs : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have hs_abs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have hr1_pos : 0 < 1 + (Real.cos t + Real.sin t) / 64 := by
    linarith [(abs_le.mp hc_abs).1, (abs_le.mp hs_abs).1]
  have hr2_gt : (1 : ℝ) < 1 + (Real.cos t - Real.sin t) / 64 := by
    have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
    have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht_le)).2
    have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht_le, abs_nonneg t]
    linarith
  have hu_norm : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hfst : ‖euc4FstCLM (swarmModelMeridianA.framing p.1)‖ = 1 + (Real.cos t + Real.sin t) / 64 := by
    change ‖euc4FstCLM (swarmMeridianAExt (handleToEuc4 p.1))‖ = _
    unfold swarmMeridianAExt
    have h1 : euc4FstCLM (euc2ProdToEuc4
        ((1 + (Real.cos ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8) +
            Real.sin ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8)) / 64) •
          swarmDiskShift2D (-euc4FstCLM (handleToEuc4 p.1)),
         (1 + (Real.cos ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8) -
            Real.sin ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle ((euc4SndCLM (handleToEuc4 p.1)) 0 / 8)) torusBaseE0)) =
        (1 + (Real.cos t + Real.sin t) / 64) • swarmDiskShift2D (-(p.1.1 : Euc 2)) := by
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, t]
    rw [h1, norm_smul, Real.norm_of_nonneg hr1_pos.le, norm_swarmDiskShift2D, norm_neg, hu_norm, mul_one]
  have hsnd : ‖euc4SndCLM (swarmModelMeridianA.framing p.1)‖ = 1 + (Real.cos t - Real.sin t) / 64 := by
    change ‖euc4SndCLM (swarmMeridianAExt (handleToEuc4 p.1))‖ = _
    unfold swarmMeridianAExt
    have h2 : euc4SndCLM (euc2ProdToEuc4
        ((1 + (Real.cos ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8) +
            Real.sin ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8)) / 64) •
          swarmDiskShift2D (-euc4FstCLM (handleToEuc4 p.1)),
         (1 + (Real.cos ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8) -
            Real.sin ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle ((euc4SndCLM (handleToEuc4 p.1)) 0 / 8)) torusBaseE0)) =
        (1 + (Real.cos t - Real.sin t) / 64) •
          rotAngle2D (swarmShiftAngle ((p.1.2 : Euc 2) 0 / 8)) torusBaseE0 := by
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, t]
    rw [h2, norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  refine ⟨?_, by rw [hsnd]; exact hr2_gt⟩
  unfold cliffRhoSq cliffR0
  rw [hfst, hsnd, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcs := Real.cos_sq_add_sin_sq t
  nlinarith

/-- Exact `cliffRhoSq` formula for `swarmParTorusMap` on the entire open shell
`|v 0| < 5 / 4 ∧ |v 1| < 5 / 4` (including `‖v‖ = 1 + ε > 1`!):
`cliffRhoSq (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)) =`
`cliffR0 ^ 2 * ‖normalStripMap α ρ (swarmParFlipV1 sgnV1 v)‖ ^ 2`. -/
lemma v0_cliffRhoSq_swarmParTorusMap (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1)
    (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    cliffRhoSq (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)) =
      cliffR0 ^ 2 * ‖normalStripMap α ρ (swarmParFlipV1 sgnV1 v)‖ ^ 2 ∧
    swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v) ∈ Metric.ball (0 : Euc4) 2 := by
  have hv0_lt2 : |v 0| < 2 := hv0.trans (by norm_num)
  have hv1_lt2 : |v 1| < 2 := hv1.trans (by norm_num)
  obtain ⟨h1, h2, h3, hz_dom⟩ := torusThickInv_leftInverse_open hθ hφ hv0_lt2 hv1_lt2
  have hθ' : ‖swarmPuncDiskDiffeo2D.toEquiv θ‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖swarmPuncDiskDiffeo2D.toEquiv φ‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D, hφ]
  have hv0' : |(swarmParFlipV1 sgnV1 v) 0| < 5 / 4 := by rwa [swarmParFlipV1_apply0]
  have hv1' : |(swarmParFlipV1 sgnV1 v) 1| < 5 / 4 := by
    rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv1]
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open hθ' hφ'
    (hv0'.trans (by norm_num)) (hv1'.trans (by norm_num))
  set w : Euc 2 := normalStripMap α ρ (swarmParFlipV1 sgnV1 v)
  set θ'' : Euc 2 := swarmNarrowPinchMap (thetaPinchScale ρ (swarmParFlipV1 sgnV1 v))
      (swarmPuncDiskDiffeo2D.toEquiv θ)
  set φ'' : Euc 2 := swarmNarrowPinchMap (phiPinchScale ρ (swarmParFlipV1 sgnV1 v))
      (swarmPuncDiskDiffeo2D.toEquiv φ)
  have hstrip : swarmParStrip4D sgnV1 α ρ (torusThickMap θ φ v) = torusThickMap θ'' φ'' w := by
    unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap
    rw [h1, h2, h3, k1, k2, k3]
  have hmem_a4 : torusThickMap θ'' φ'' w ∈ a4TorusAnnulusDom := by
    rw [← hstrip]
    exact swarmParStrip4D_mem_a4Dom sgnV1 hα hρ0 hρ hz_dom (by rw [h3]; exact hv0) (by rw [h3]; exact hv1)
  have hθ''_norm : ‖θ''‖ = 1 := by
    dsimp only [θ'']; rw [norm_swarmNarrowPinchMap, hθ']
  have hφ''_norm : ‖φ''‖ = 1 := by
    dsimp only [φ'']; rw [norm_swarmNarrowPinchMap, hφ']
  have hw0_abs : |w 0| < 2 := by
    dsimp only [w, normalStripMap]
    simp only [Matrix.cons_val_zero]
    have hsd := stripDeriv_bounds ((swarmParFlipV1 sgnV1 v) 1)
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hcs : |Real.cos (α + ρ * stripAngle ((swarmParFlipV1 sgnV1 v) 1))| ≤ 1 := Real.abs_cos_le_one _
    have habs : |(swarmParFlipV1 sgnV1 v) 0 *
        Real.cos (α + ρ * stripAngle ((swarmParFlipV1 sgnV1 v) 1)) *
        stripDeriv ((swarmParFlipV1 sgnV1 v) 1)| =
        |(swarmParFlipV1 sgnV1 v) 0| *
        |Real.cos (α + ρ * stripAngle ((swarmParFlipV1 sgnV1 v) 1))| *
        stripDeriv ((swarmParFlipV1 sgnV1 v) 1) := by
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < stripDeriv ((swarmParFlipV1 sgnV1 v) 1) by linarith [hsd.1])]
    rw [habs]
    have h12 : |(swarmParFlipV1 sgnV1 v) 0| *
        |Real.cos (α + ρ * stripAngle ((swarmParFlipV1 sgnV1 v) 1))| ≤ |(swarmParFlipV1 sgnV1 v) 0| :=
      mul_le_of_le_one_right (abs_nonneg _) hcs
    nlinarith [hsd.1, hsd.2]
  have hw1_abs : |w 1| ≤ 1 := by
    dsimp only [w, normalStripMap]
    simp only [Matrix.cons_val_one]
    exact Real.abs_sin_le_one _
  have htw_fst : ‖euc4FstCLM (torusThickMap θ'' φ'' w)‖ = 1 + (1 / 4 : ℝ) * w 0 := by
    have hpos : 0 < 1 + (1 / 4 : ℝ) * w 0 := by linarith [(abs_lt.mp hw0_abs).1]
    unfold torusThickMap
    simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hpos.le, hθ''_norm, mul_one]
  have htw_snd : ‖euc4SndCLM (torusThickMap θ'' φ'' w)‖ = 1 + (1 / 4 : ℝ) * w 1 := by
    have hpos : 0 < 1 + (1 / 4 : ℝ) * w 1 := by linarith [(abs_le.mp hw1_abs).1]
    unfold torusThickMap
    simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hpos.le, hφ''_norm, mul_one]
  have ha4_norms := a4CliffordTwist_norms hmem_a4
  have hpsi_fst : ‖euc4FstCLM (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v))‖ =
      1 + (1 / 64 : ℝ) * (w 0 + w 1) := by
    unfold swarmParTorusMap
    rw [hstrip]
    have hfn : ‖euc4FstCLM (swarmPsiShift (a4CliffordTwist (torusThickMap θ'' φ'' w)))‖ =
        ‖euc4FstCLM (a4CliffordTwist (torusThickMap θ'' φ'' w))‖ := by
      unfold swarmPsiShift
      change ‖swarmAngleShift2D (euc4FstCLM (a4CliffordTwist (torusThickMap θ'' φ'' w)))‖ = _
      exact norm_swarmAngleShift2D _
    rw [hfn, ha4_norms.1]
    unfold a4CliffordTwistR1
    rw [htw_fst, htw_snd]; ring
  have hpsi_snd : ‖euc4SndCLM (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v))‖ =
      1 + (1 / 64 : ℝ) * (w 0 - w 1) := by
    unfold swarmParTorusMap
    rw [hstrip]
    have hsn : ‖euc4SndCLM (swarmPsiShift (a4CliffordTwist (torusThickMap θ'' φ'' w)))‖ =
        ‖euc4SndCLM (a4CliffordTwist (torusThickMap θ'' φ'' w))‖ := by
      unfold swarmPsiShift
      change ‖swarmAngleShift2D (euc4SndCLM (a4CliffordTwist (torusThickMap θ'' φ'' w)))‖ = _
      exact norm_swarmAngleShift2D _
    rw [hsn, ha4_norms.2]
    unfold a4CliffordTwistR2
    rw [htw_fst, htw_snd]; ring
  have hw_sq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  constructor
  · unfold cliffRhoSq cliffR0
    rw [hpsi_fst, hpsi_snd, hw_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · rw [mem_ball_zero_iff]
    have hsq : ‖swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)‖ ^ 2 < 4 := by
      rw [v0_euc4_norm_sq_split, hpsi_fst, hpsi_snd]
      nlinarith [(abs_lt.mp hw0_abs).1, (abs_lt.mp hw0_abs).2, (abs_le.mp hw1_abs).1, (abs_le.mp hw1_abs).2]
    nlinarith [norm_nonneg (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v))]

/-- **Algebraic Corridor Clearance on `swarmParTorusMap` (`v0_exists_parTorus_corridor_cliffRhoSq_gt`)**:
For EVERY `0 < ε ≤ 1 / 8`, `|α| ≤ 1 / 16`, `0 < ρ ≤ 1 / 32`, there exists `δ_x > 0` such that
on the vertical corridor `|x| ≤ δ_x` (`v ≈ (-(1 + ε), 0)`) AND on the antipodal back line
`x = Real.pi` (`v = (+(1 + ε), 0)`) of `S32C_03.s32c_stage2_basisB_commutator_cap` (and
`s32c_stage2_basisA_commutator_cap`), `cliffRhoSq > cliffR0 ^ 2` STRICTLY for ALL `θ, φ ∈ S¹`! -/
theorem v0_exists_parTorus_corridor_cliffRhoSq_gt (sgnV1 : Bool) {α ρ ε : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    ∃ δ_x : ℝ, 0 < δ_x ∧
      (∀ (θ φ : BoundaryS1) (x : ℝ), (|x| ≤ δ_x ∨ x = Real.pi) →
        cliffR0 ^ 2 < cliffRhoSq (swarmParTorusMap sgnV1 α ρ
          (torusThickMap θ.1 φ.1 ((1 + ε) • (-(WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2))))) ∧
        swarmParTorusMap sgnV1 α ρ
          (torusThickMap θ.1 φ.1 ((1 + ε) • (-(WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2)))) ∈
          Metric.ball (0 : Euc4) 2) := by
  let f : ℝ → ℝ := fun x =>
    ‖normalStripMap α ρ (swarmParFlipV1 sgnV1
      ((1 + ε) • (-(WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2))))‖ ^ 2
  have hf_cont : Continuous f := by
    have hv_base : Continuous (fun x : ℝ => (WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2)) := by
      have hpi : Continuous (fun x : ℝ => fun i : Fin 2 => (![Real.cos x, Real.sin x] : Fin 2 → ℝ) i) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact Real.continuous_cos
        · exact Real.continuous_sin
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
    have hv_cont : Continuous (fun x : ℝ =>
        (1 + ε) • (-(WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2))) :=
      hv_base.neg.const_smul (1 + ε)
    have hflip_cont : Continuous (swarmParFlipV1 sgnV1) := by
      have hEq : swarmParFlipV1 sgnV1 = if sgnV1 then
          (fun a : Euc 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a 0, -a 1]) else id := by
        funext a; cases sgnV1 <;> ext i <;> fin_cases i <;> simp [swarmParFlipV1]
      rw [hEq]
      cases sgnV1
      · simp [continuous_id]
      · simp only [↓reduceIte]
        have hpi : Continuous (fun a : Euc 2 => fun i : Fin 2 => (![a 0, -a 1] : Fin 2 → ℝ) i) := by
          refine continuous_pi fun i => ?_
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
    exact ((contDiff_normalStripMap α ρ).continuous.comp (hflip_cont.comp hv_cont)).norm.pow 2
  have hsd0 : stripDeriv 0 = 1 := by
    unfold stripDeriv; simp [Real.smoothTransition.zero_of_nonpos]
  have hcos_pos : (1 / 2 : ℝ) < Real.cos α := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := α)
    have hα2 : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hα, abs_nonneg α]
    linarith
  have hf_at_zero_or_pi : ∀ x : ℝ, (x = 0 ∨ x = Real.pi) → (1 : ℝ) < f x := fun x hx => by
    have hsin0 : Real.sin x = 0 := by rcases hx with rfl | rfl <;> simp
    have hcos_sq : Real.cos x ^ 2 = 1 := by rcases hx with rfl | rfl <;> simp
    have hv1_zero : (swarmParFlipV1 sgnV1
        ((1 + ε) • (-(WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2)))) 1 = 0 := by
      rw [swarmParFlipV1_apply1]; simp [hsin0]
    have hv0_eq : (swarmParFlipV1 sgnV1
        ((1 + ε) • (-(WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2)))) 0 = -(1 + ε) * Real.cos x := by
      rw [swarmParFlipV1_apply0]; simp; ring
    have hf_val : f x = (1 + ε) ^ 2 * Real.cos α ^ 2 + Real.sin α ^ 2 := by
      dsimp only [f]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      unfold normalStripMap
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, hv0_eq, hv1_zero, stripAngle_zero, hsd0,
        mul_zero, add_zero, mul_one]
      have : (-(1 + ε) * Real.cos x * Real.cos α) ^ 2 = (1 + ε) ^ 2 * Real.cos x ^ 2 * Real.cos α ^ 2 := by ring
      rw [this, hcos_sq, mul_one]
    rw [hf_val]
    have hcs := Real.cos_sq_add_sin_sq α
    have hcos2 : (1 / 4 : ℝ) < Real.cos α ^ 2 := by nlinarith
    have hident : (1 + ε) ^ 2 * Real.cos α ^ 2 + Real.sin α ^ 2 =
        1 + (2 * ε + ε ^ 2) * Real.cos α ^ 2 := by nlinarith [hcs]
    rw [hident]
    nlinarith [sq_nonneg ε]
  have hopen : IsOpen {x : ℝ | (1 : ℝ) < f x} := isOpen_lt continuous_const hf_cont
  have hmem0 : (0 : ℝ) ∈ {x : ℝ | (1 : ℝ) < f x} := hf_at_zero_or_pi 0 (Or.inl rfl)
  obtain ⟨r_x, hr_x_pos, hr_x_sub⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  refine ⟨r_x / 2, by linarith, fun θ φ x hx => ?_⟩
  have hfx_gt : (1 : ℝ) < f x := by
    rcases hx with hle | rfl
    · exact hr_x_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
    · exact hf_at_zero_or_pi Real.pi (Or.inr rfl)
  set v : Euc 2 := (1 + ε) • (-(WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2))
  have hv0 : |v 0| < 5 / 4 := by
    have h0 : v 0 = -(1 + ε) * Real.cos x := by
      dsimp only [v]; simp [PiLp.smul_apply, PiLp.neg_apply]; ring
    rw [h0, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
    have hc := Real.abs_cos_le_one x
    nlinarith
  have hv1 : |v 1| < 5 / 4 := by
    have h1 : v 1 = -(1 + ε) * Real.sin x := by
      dsimp only [v]; simp [PiLp.smul_apply, PiLp.neg_apply]; ring
    rw [h1, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
    have hs := Real.abs_sin_le_one x
    nlinarith
  obtain ⟨hrho_eq, hball2⟩ := v0_cliffRhoSq_swarmParTorusMap sgnV1 hα hρ0 hρ
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  refine ⟨?_, hball2⟩
  rw [hrho_eq]
  have hr0_pos : (0 : ℝ) < cliffR0 ^ 2 := by
    unfold cliffR0; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hfx_eq : ‖normalStripMap α ρ (swarmParFlipV1 sgnV1 v)‖ ^ 2 = f x := rfl
  rw [hfx_eq]
  nlinarith

/-- **Manifold-Level Corridor Clearance off ALL `b_A k ∪ b_B k` (`v0_parTorus_corridor_disj_capBdy`)**:
Any point `(Qv.Q.cornerChart m).chart.scaledEmbed z` with `z ∈ ball 0 2` and `cliffRhoSq z ≠ cliffR0 ^ 2`
avoids `Set.range (b_A k).map ∪ Set.range (b_B k).map` for **EVERY** `k : Qv.Q.S.κ`!
Combined with `v0_exists_parTorus_corridor_cliffRhoSq_gt`, the vertical corridor `|x| ≤ δ_x` AND
the back line `x = π` of `S32C_03.s32c_stage2_basisB_commutator_cap` are 100% disjoint from
`⋃ k, Set.range (b_A k).map ∪ Set.range (b_B k).map`! -/
theorem v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (m : Qv.Q.S.κ) {z : Euc4} (hz2 : z ∈ Metric.ball (0 : Euc4) 2)
    (hrho_ne : cliffRhoSq z ≠ cliffR0 ^ 2) :
    ∀ k : Qv.Q.S.κ,
      (Qv.Q.cornerChart m).chart.scaledEmbed z ∉
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map := by
  intro k hmem
  have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2)
  have hzm_img : (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ (Qv.Q.cornerChart m).chart.imgBall :=
    (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨z, hz4, rfl⟩
  have hAtt_ball2 : ∀ (bA : Bool) (p : attachingRegion),
      (if bA then swarmModelMeridianA.framing p.1 else swarmModelMeridianB.framing p.1) ∈ Metric.ball (0 : Euc4) 2 := by
    intro bA p
    cases bA
    · exact swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩
    · exact swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩
  rcases hmem with ⟨p, hp⟩ | ⟨p, hp⟩
  · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p.1) := by
      rw [hLift.basisA_map_eq k p]; exact congrArg _ (swarmModelMeridianA.agrees_boundary p).symm
    have hp4 : swarmModelMeridianA.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hAtt_ball2 true p))
    by_cases hkm : k = m
    · subst hkm
      have hEq := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
        hz4 hp4 (hp.symm.trans hp_eq)
      exact hrho_ne (hEq ▸ (v0_meridianA_attaching_bounds p).1)
    · have hk_img : (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ (Qv.Q.cornerChart k).chart.imgBall := by
        rw [← hp, hp_eq]
        exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
          ⟨_, hp4, rfl⟩
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hkm)) hzm_img hk_img
  · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
      rw [hLift.basisB_map_eq k p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
    have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hAtt_ball2 false p))
    by_cases hkm : k = m
    · subst hkm
      have hEq := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
        hz4 hp4 (hp.symm.trans hp_eq)
      exact hrho_ne (hEq ▸ (v0_meridianB_attaching_bounds p).1)
    · have hk_img : (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ (Qv.Q.cornerChart k).chart.imgBall := by
        rw [← hp, hp_eq]
        exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
          ⟨_, hp4, rfl⟩
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hkm)) hzm_img hk_img

end BasisBCorridor

/-! ## Section 2: Arbitrarily-Tiny `v0ModelBdySlab`-Supported Norm-Preserving Angular Slide -/

section TinyBdySlideDiffeo

/-- The compact 2D×S¹ boundary slab `r₁ = 63/64, r₂ = 63/64, |w₀| ≤ 1, w₁ = 0` inside
`v0ModelOuterSlab ⊆ v0ModelNeckAndSlab`. -/
def v0ModelBdySlab : Set Euc4 :=
  swarmModelMeridianB.framing ''
    {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ (p.2 : Euc 2) 1 = 0}

lemma v0ModelBdySlab_subset_outerSlab : v0ModelBdySlab ⊆ v0ModelOuterSlab := by
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  exact ⟨p, ⟨by linarith, hp2⟩, rfl⟩

lemma v0ModelBdySlab_subset_neckAndSlab : v0ModelBdySlab ⊆ v0ModelNeckAndSlab :=
  v0ModelBdySlab_subset_outerSlab.trans Set.subset_union_right

lemma isCompact_v0ModelBdySlab : IsCompact v0ModelBdySlab := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ (p.2 : Euc 2) 1 = 0} :=
    (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)
  exact hcl.isCompact.image swarmModelMeridianB.framing.continuous

/-- Center direction `e_c = rotAngle2D (1/16) torusBaseE0` of `b_B` in the `z₁`-plane. -/
def v0CenterDir : Euc 2 := rotAngle2D (1 / 16) torusBaseE0

/-- Orthogonal unit direction `e_c⊥ = (-e_c 1, e_c 0)` to `v0CenterDir`. -/
def v0CenterPerp : Euc 2 := rotAngle2D (1 / 16) (WithLp.toLp 2 ![(0 : ℝ), 1])

lemma norm_v0CenterDir : ‖v0CenterDir‖ = 1 := by
  unfold v0CenterDir; rw [norm_rotAngle2D, norm_torusBaseE0]

lemma norm_v0CenterPerp : ‖v0CenterPerp‖ = 1 := by
  unfold v0CenterPerp; rw [norm_rotAngle2D]
  have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2)]

lemma v0_inner_rotAngle2D_centerDir (t : ℝ) :
    inner ℝ (rotAngle2D t torusBaseE0) v0CenterDir = Real.cos (t - 1 / 16) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, rotAngle2D, v0CenterDir, torusBaseE0,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    sub_zero, add_zero, Real.cos_sub]
  ring

lemma v0_inner_rotAngle2D_centerPerp (t : ℝ) :
    inner ℝ (rotAngle2D t torusBaseE0) v0CenterPerp = Real.sin (t - 1 / 16) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, rotAngle2D, v0CenterPerp, torusBaseE0,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    sub_zero, add_zero, zero_sub, zero_add, Real.sin_sub]
  ring

lemma v0_rotAngle2D_inner_center (α : ℝ) (v : Euc 2) :
    inner ℝ (rotAngle2D α v) v0CenterDir =
      Real.cos α * inner ℝ v v0CenterDir - Real.sin α * inner ℝ v v0CenterPerp ∧
    inner ℝ (rotAngle2D α v) v0CenterPerp =
      Real.sin α * inner ℝ v v0CenterDir + Real.cos α * inner ℝ v v0CenterPerp := by
  constructor <;>
  · rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, rotAngle2D, v0CenterDir, v0CenterPerp, torusBaseE0,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      sub_zero, add_zero, zero_sub, zero_add]
    ring

/-- Reference angular deviations `s_16 = sin(swarmShiftAngle (1/16) - 1/16)` and
`s_8 = sin(swarmShiftAngle (1/8) - 1/16)`. -/
def v0SinDev16 : ℝ := Real.sin (swarmShiftAngle (1 / 16) - 1 / 16)
def v0SinDev8 : ℝ := Real.sin (swarmShiftAngle (1 / 8) - 1 / 16)

lemma v0SinDev_bounds :
    (0 : ℝ) < v0SinDev16 ∧ v0SinDev16 < v0SinDev8 ∧ v0SinDev8 < 1 / 32 := by
  have hd16_pos : (0 : ℝ) < swarmShiftAngle (1 / 16) - 1 / 16 := by
    unfold swarmShiftAngle
    have hsin : Real.sin (1 / 16) < 1 / 16 := Real.sin_lt (by norm_num)
    linarith
  have hd16_lt_d8 : swarmShiftAngle (1 / 16) - 1 / 16 < swarmShiftAngle (1 / 8) - 1 / 16 := by
    have h := strictMono_swarmShiftAngle (by norm_num : (1 / 16 : ℝ) < 1 / 8)
    linarith
  have hd8_lt : swarmShiftAngle (1 / 8) - 1 / 16 < 1 / 32 := by
    unfold swarmShiftAngle
    have hsin : (1 / 8 : ℝ) - (1 / 8 : ℝ) ^ 3 / 6 < Real.sin (1 / 8) :=
      Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 8)
    linarith
  have hpi : (1 / 32 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hd16_pos (by linarith), ?_, ?_⟩
  · exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hd16_lt_d8
  · exact (Real.sin_lt (by linarith)).trans hd8_lt

/-- Exact `s`-cutoff on `v0ModelExactNeck`: for `|s| ≤ 495 / 1000`, `r₂ > 8081 / 8192`,
strictly above ALL of `b_B`! -/
lemma v0_exactNeck_r2_gt_8081_of_abs_le {s : ℝ} (hs : |s| ≤ 495 / 1000) :
    (8081 / 8192 : ℝ) < 1 - swarmBeta s * (1 - swarmG s) := by
  have hs_sq : s ^ 2 ≤ (495 / 1000 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hg_nn : 0 ≤ swarmG s := by unfold swarmG; positivity
  have h23 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hg_sq : (8081 / 8192 : ℝ) ^ 2 < swarmG s ^ 2 := by
    unfold swarmG
    rw [mul_pow, mul_pow, h23, Real.sq_sqrt (by nlinarith)]
    nlinarith
  have hg_gt : (8081 / 8192 : ℝ) < swarmG s := by nlinarith
  have hbb := swarmBeta_bounds s
  by_cases hlo : (235 / 1000 : ℝ) < s ^ 2
  · have hlt := swarmG_lt_one_of_sq_gt hlo (by nlinarith)
    nlinarith
  · rw [swarmBeta_eq_zero (not_lt.mp hlo)]; norm_num

/-- Any point `z` of `v0ModelExactNeck` whose `v0Scale1 δ z` hits `b_B` (`cliffRhoSq = cliffR0 ^ 2`)
MUST have `r₁ = 63 / 64`, `r₂ ∈ [63 / 64, 63 / 64 + 3 * δ]`, and
`|inner (euc4FstCLM z / ‖euc4FstCLM z‖) v0CenterPerp| = v0SinDev16`! -/
lemma v0_exactNeck_hit_bdyB_loc {δ : ℝ} (hδ0 : 0 < δ) (hδ_sm : δ ≤ 1 / 512)
    {u : SphereS2} (hu : u ∈ swarmContractionNeck)
    (hB : ∃ p : attachingRegion,
      v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0)) = swarmModelMeridianB.framing p.1) :
    let z := swarmBlendNeckShifted (1 / 16) (u.1, 0)
    let z' := v0Scale1 δ z
    ‖euc4FstCLM z‖ = 63 / 64 ∧
    ‖euc4FstCLM z'‖ = (1 - δ) * (63 / 64) ∧
    (63 / 64 : ℝ) ≤ ‖euc4SndCLM z'‖ ∧ ‖euc4SndCLM z'‖ ≤ 63 / 64 + 3 * δ ∧
    inner ℝ (euc4FstCLM z') v0CenterDir / ‖euc4FstCLM z'‖ ≥ 15 / 16 ∧
    |inner ℝ (euc4FstCLM z') v0CenterPerp / ‖euc4FstCLM z'‖| = v0SinDev16 := by
  intro z z'
  obtain ⟨p, hp⟩ := hB
  obtain ⟨hfst_eq, hfst_n, hsnd_n, hr2_ge, hr2_le, hball2⟩ := v0ModelExactNeck_fst_snd hu
  have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp hball2).le
  have hz'_fst : euc4FstCLM z' = (1 - δ) • euc4FstCLM z := v0Scale1_fst_of_le2 δ hz2
  have hz'_snd : euc4SndCLM z' = euc4SndCLM z := v0Scale1_snd δ z
  have hz'_snd_n : ‖euc4SndCLM z'‖ = 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) := by
    rw [hz'_snd]; exact hsnd_n
  obtain ⟨hp_rho, hp_r2, _⟩ := v0_meridianB_attaching_bounds p
  have hp' : z' = swarmModelMeridianB.framing p.1 := hp
  have hr2_ub : 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) ≤ 8081 / 8192 := by
    rw [← hz'_snd_n, hp']; exact hp_r2
  have hs_gt : (495 / 1000 : ℝ) < |u.1 2| := by
    by_contra hle; push Not at hle
    linarith [v0_exactNeck_r2_gt_8081_of_abs_le hle]
  have hr1_eq : swarmR1 (u.1 2) = 63 / 64 := by
    apply swarmR1_eq_63_64
    rw [← sq_abs]; nlinarith [abs_nonneg (u.1 2)]
  have hfst_63 : ‖euc4FstCLM z‖ = 63 / 64 := by rw [hfst_n, hr1_eq]
  have hz'_fst_n : ‖euc4FstCLM z'‖ = (1 - δ) * (63 / 64) := by
    rw [hz'_fst, norm_smul, Real.norm_of_nonneg (by linarith), hfst_63]
  have hz'_rho : cliffRhoSq z' = cliffR0 ^ 2 := by rw [hp']; exact hp_rho
  have hr2_3d : ‖euc4SndCLM z'‖ ≤ 63 / 64 + 3 * δ := by
    unfold cliffRhoSq cliffR0 at hz'_rho
    rw [hz'_fst_n, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hz'_rho
    have hr2_ge' : (63 / 64 : ℝ) ≤ ‖euc4SndCLM z'‖ := by rw [hz'_snd_n]; exact hr2_ge
    nlinarith
  have hrot_cases :
      rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 =
        rotAngle2D (swarmShiftAngle (1 / 16)) torusBaseE0 ∨
      rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 =
        rotAngle2D (swarmShiftAngle (-(1 / 16))) torusBaseE0 := by
    rcases lt_abs.mp hs_gt with hpos | hneg
    · left
      rw [swarmThetaPreLong_eq_pos hpos.le]
      have hper : swarmShiftAngle (1 / 16 - 2 * Real.pi) = swarmShiftAngle (1 / 16) - 2 * Real.pi := by
        have h := swarmShiftAngle_add_two_pi (1 / 16 - 2 * Real.pi)
        rw [sub_add_cancel] at h; linarith
      rw [hper]
      ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    · right
      rw [swarmThetaPreLong_eq_neg (by linarith)]
  have hpos_sc : 0 < (1 - δ) * (63 / 64 : ℝ) := by linarith
  have hz'_fst_rot : euc4FstCLM z' =
      ((1 - δ) * (63 / 64 : ℝ)) • rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 := by
    rw [hz'_fst, hfst_eq, hr1_eq, smul_smul]
  have hunit_div : ∀ (w : Euc 2),
      inner ℝ (euc4FstCLM z') w / ‖euc4FstCLM z'‖ =
        inner ℝ (rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0) w := fun w => by
    rw [hz'_fst_n, hz'_fst_rot, inner_smul_left]
    simp only [conj_trivial]
    exact mul_div_cancel_left₀ _ hpos_sc.ne'
  have hd16_lt : |swarmShiftAngle (1 / 16) - 1 / 16| ≤ 1 / 16 := by
    unfold swarmShiftAngle
    have h1 : 0 ≤ Real.sin (1 / 16) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.two_le_pi])
    have h2 : Real.sin (1 / 16) ≤ 1 / 16 := (Real.sin_lt (by norm_num)).le
    rw [abs_le]; constructor <;> linarith
  have hneg_dev : swarmShiftAngle (-(1 / 16)) - 1 / 16 = -(swarmShiftAngle (1 / 16) - 1 / 16) := by
    unfold swarmShiftAngle; rw [Real.sin_neg]; ring
  have huc : (15 / 16 : ℝ) ≤ inner ℝ (euc4FstCLM z') v0CenterDir / ‖euc4FstCLM z'‖ := by
    rw [hunit_div]
    rcases hrot_cases with hrot | hrot
    · rw [hrot, v0_inner_rotAngle2D_centerDir]
      have hc := Real.one_sub_sq_div_two_le_cos (x := swarmShiftAngle (1 / 16) - 1 / 16)
      have hsq : (swarmShiftAngle (1 / 16) - 1 / 16) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [hd16_lt, abs_nonneg (swarmShiftAngle (1 / 16) - 1 / 16)]
      linarith
    · rw [hrot, v0_inner_rotAngle2D_centerDir, hneg_dev, Real.cos_neg]
      have hc := Real.one_sub_sq_div_two_le_cos (x := swarmShiftAngle (1 / 16) - 1 / 16)
      have hsq : (swarmShiftAngle (1 / 16) - 1 / 16) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [hd16_lt, abs_nonneg (swarmShiftAngle (1 / 16) - 1 / 16)]
      linarith
  have hsc : |inner ℝ (euc4FstCLM z') v0CenterPerp / ‖euc4FstCLM z'‖| = v0SinDev16 := by
    rw [hunit_div]
    have hpos16 := v0SinDev_bounds.1
    rcases hrot_cases with hrot | hrot
    · rw [hrot, v0_inner_rotAngle2D_centerPerp]; exact abs_of_pos hpos16
    · rw [hrot, v0_inner_rotAngle2D_centerPerp, hneg_dev, Real.sin_neg, abs_neg]
      exact abs_of_pos hpos16
  exact ⟨hfst_63, hz'_fst_n, by rw [hz'_snd_n]; exact hr2_ge, hr2_3d, huc, hsc⟩

/-- Every point of `swarmModelMeridianB.framing p.1` (`p : attachingRegion`) has
`|inner (euc4FstCLM z) v0CenterPerp / ‖euc4FstCLM z‖| ≤ v0SinDev8`. -/
lemma v0_meridianB_attaching_sinDev_le (p : attachingRegion) :
    |inner ℝ (euc4FstCLM (swarmModelMeridianB.framing p.1)) v0CenterPerp /
      ‖euc4FstCLM (swarmModelMeridianB.framing p.1)‖| ≤ v0SinDev8 := by
  set t1 : ℝ := (p.1.2 : Euc 2) 1 / 8
  set t0 : ℝ := (p.1.2 : Euc 2) 0 / 8
  have hw := mem_closedBall_zero_iff.mp p.1.2.2
  have ht0_le : |t0| ≤ 1 / 8 := by
    have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans hw
    dsimp only [t0]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have ht1_le : |t1| ≤ 1 / 8 := by
    have hw1 : |(p.1.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans hw
    dsimp only [t1]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hr1_pos : 0 < 1 - (Real.cos t1 + Real.sin t1) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one t1)).2, (abs_le.mp (Real.abs_sin_le_one t1)).2]
  have hfst : euc4FstCLM (swarmModelMeridianB.framing p.1) =
      (1 - (Real.cos t1 + Real.sin t1) / 64) • rotAngle2D (swarmShiftAngle t0) torusBaseE0 := by
    change euc4FstCLM (swarmMeridianBExt (handleToEuc4 p.1)) = _
    unfold swarmMeridianBExt
    simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, t0, t1]
  have hfst_n : ‖euc4FstCLM (swarmModelMeridianB.framing p.1)‖ = 1 - (Real.cos t1 + Real.sin t1) / 64 :=
    (v0_meridianB_attaching_bounds p).2.2
  have hdiv : inner ℝ (euc4FstCLM (swarmModelMeridianB.framing p.1)) v0CenterPerp /
      ‖euc4FstCLM (swarmModelMeridianB.framing p.1)‖ = Real.sin (swarmShiftAngle t0 - 1 / 16) := by
    rw [hfst_n, hfst, inner_smul_left]
    simp only [conj_trivial]
    rw [mul_div_cancel_left₀ _ hr1_pos.ne', v0_inner_rotAngle2D_centerPerp]
  rw [hdiv]
  have hneg8 : swarmShiftAngle (-(1 / 8)) - 1 / 16 = -(swarmShiftAngle (1 / 8) - 1 / 16) := by
    unfold swarmShiftAngle; rw [Real.sin_neg]; ring
  have hlo : -(swarmShiftAngle (1 / 8) - 1 / 16) ≤ swarmShiftAngle t0 - 1 / 16 := by
    rw [← hneg8]
    linarith [strictMono_swarmShiftAngle.monotone (abs_le.mp ht0_le).1]
  have hhi : swarmShiftAngle t0 - 1 / 16 ≤ swarmShiftAngle (1 / 8) - 1 / 16 := by
    linarith [strictMono_swarmShiftAngle.monotone (abs_le.mp ht0_le).2]
  have hd8_lt : swarmShiftAngle (1 / 8) - 1 / 16 < Real.pi / 2 := by
    have hb := swarmShiftAngle_bounds_on_eighth (by norm_num : |(1 / 8 : ℝ)| ≤ 1 / 8)
    linarith [Real.two_le_pi]
  have hmon := Real.strictMonoOn_sin.monotoneOn
  have h1 : Real.sin (swarmShiftAngle t0 - 1 / 16) ≤ v0SinDev8 :=
    hmon ⟨by linarith, by linarith⟩ ⟨by linarith [v0SinDev_bounds.1, hd8_lt], by linarith⟩ hhi
  have h2 : -v0SinDev8 ≤ Real.sin (swarmShiftAngle t0 - 1 / 16) := by
    have : -v0SinDev8 = Real.sin (-(swarmShiftAngle (1 / 8) - 1 / 16)) := by
      unfold v0SinDev8; rw [Real.sin_neg]
    rw [this]
    exact hmon ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlo
  exact abs_le.mpr ⟨h2, h1⟩

private def v0RotMap (g : Euc4 → ℝ) (p : ℝ × Euc4) : Euc4 :=
  euc2ProdToEuc4 (rotAngle2D (p.1 * g p.2) (euc4FstCLM p.2), euc4SndCLM p.2) - p.2

set_option maxHeartbeats 400000 in
/-- Helper: `z ↦ euc2ProdToEuc4 (rotAngle2D (α z) (euc4FstCLM z), euc4SndCLM z)` is a global
`SmoothEucDiffeo 4` for all sufficiently small `c > 0` when `α z = c * g z` with `g` smooth
and supported in `Metric.ball 0 2`. -/
private lemma v0_exists_small_rotFst_diffeo (g : Euc4 → ℝ) (hg_cd : ContDiff ℝ ∞ g)
    (hg_zero : ∀ z : Euc4, (2 : ℝ) ≤ ‖z‖ → g z = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 ≤ c → c ≤ c₀ →
      ∃ ψ : SmoothEucDiffeo 4, ∀ z : Euc4,
        ψ.toEquiv z = euc2ProdToEuc4 (rotAngle2D (c * g z) (euc4FstCLM z), euc4SndCLM z) := by
  have hrot_cd : ContDiff ℝ ∞ (v0RotMap g) := by
    have hα : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => p.1 * g p.2) :=
      contDiff_fst.mul (hg_cd.comp contDiff_snd)
    have hz0 : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd
    have hz1 : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd
    have hfst : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => rotAngle2D (p.1 * g p.2) (euc4FstCLM p.2)) := by
      have hEq : (fun p : ℝ × Euc4 => rotAngle2D (p.1 * g p.2) (euc4FstCLM p.2)) =
          fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm
            ![Real.cos (p.1 * g p.2) * p.2 0 - Real.sin (p.1 * g p.2) * p.2 1,
              Real.sin (p.1 * g p.2) * p.2 0 + Real.cos (p.1 * g p.2) * p.2 1] := by
        funext p; ext i; fin_cases i <;> simp [rotAngle2D, euc4FstCLM, euc4ToEuc2Prod]
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact ((Real.contDiff_cos.comp hα).mul hz0).sub ((Real.contDiff_sin.comp hα).mul hz1)
      · exact ((Real.contDiff_sin.comp hα).mul hz0).add ((Real.contDiff_cos.comp hα).mul hz1)
    exact (euc2ProdToEuc4CLM.contDiff.comp (hfst.prodMk (euc4SndCLM.contDiff.comp contDiff_snd))).sub contDiff_snd
  have hrot_cd_z : ∀ c : ℝ, ContDiff ℝ ∞ (fun z : Euc4 => v0RotMap g (c, z)) := fun c =>
    hrot_cd.comp (contDiff_const.prodMk contDiff_id)
  have hrot_zero_c0 : ∀ z : Euc4, v0RotMap g (0, z) = 0 := fun z => by
    unfold v0RotMap; rw [zero_mul, rotAngle2D_zero]
    have hrec : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := by
      ext i; fin_cases i <;> rfl
    rw [hrec, sub_self]
  have hrot_zero_out : ∀ c : ℝ, ∀ z : Euc4, (2 : ℝ) ≤ ‖z‖ → v0RotMap g (c, z) = 0 := fun c z hz => by
    unfold v0RotMap; rw [hg_zero z hz, mul_zero, rotAngle2D_zero]
    have hrec : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := by
      ext i; fin_cases i <;> rfl
    rw [hrec, sub_self]
  let F_fd : ℝ × Euc4 → ℝ := fun p => ‖fderiv ℝ (fun w => v0RotMap g (p.1, w)) p.2‖
  have hfd_cont : Continuous F_fd := by
    have hEq : (fun p : ℝ × Euc4 => fderiv ℝ (fun w => v0RotMap g (p.1, w)) p.2) =
        fun p => (fderiv ℝ (v0RotMap g) p).comp (ContinuousLinearMap.inr ℝ ℝ Euc4) := by
      funext ⟨c, z⟩
      have hhas : HasFDerivAt (fun w : Euc4 => v0RotMap g (c, w))
          ((fderiv ℝ (v0RotMap g) (c, z)).comp (ContinuousLinearMap.inr ℝ ℝ Euc4)) z := by
        have h1 : HasFDerivAt (fun w : Euc4 => (c, w)) (ContinuousLinearMap.inr ℝ ℝ Euc4) z := by
          have hprod := (hasFDerivAt_const (𝕜 := ℝ) c z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
          have heq : ContinuousLinearMap.prod (0 : Euc4 →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ Euc4) =
              ContinuousLinearMap.inr ℝ ℝ Euc4 := by
            ext w <;> simp
          rwa [heq] at hprod
        exact ((hrot_cd.differentiable (by simp) (c, z)).hasFDerivAt).comp z h1
      exact hhas.fderiv
    have hcomp_cont : Continuous (fun L : (ℝ × Euc4) →L[ℝ] Euc4 => L.comp (ContinuousLinearMap.inr ℝ ℝ Euc4)) :=
      (ContinuousLinearMap.compL ℝ Euc4 (ℝ × Euc4) Euc4).flip (ContinuousLinearMap.inr ℝ ℝ Euc4) |>.continuous
    have h2 : Continuous (fun p : ℝ × Euc4 => fderiv ℝ (fun w => v0RotMap g (p.1, w)) p.2) := by
      rw [hEq]; exact hcomp_cont.comp (hrot_cd.continuous_fderiv (by simp))
    exact h2.norm
  have hfd_zero_c0 : ∀ z : Euc4, F_fd (0, z) = 0 := fun z => by
    dsimp only [F_fd]
    have hfun : (fun w : Euc4 => v0RotMap g (0, w)) = fun _ => (0 : Euc4) := funext hrot_zero_c0
    rw [hfun, (hasFDerivAt_const (0 : Euc4) z).fderiv, norm_zero]
  have hopen : IsOpen {p : ℝ × Euc4 | F_fd p < 1 / 2} :=
    isOpen_lt hfd_cont continuous_const
  have hSlice : ({(0 : ℝ)} : Set ℝ) ×ˢ Metric.closedBall (0 : Euc4) 2 ⊆
      {p : ℝ × Euc4 | F_fd p < 1 / 2} := by
    rintro ⟨c, z⟩ ⟨hc, _⟩
    rcases Set.mem_singleton_iff.mp hc with rfl
    change F_fd (0, z) < 1 / 2
    rw [hfd_zero_c0 z]; norm_num
  obtain ⟨U_c, V_z, hUc_open, _, h0_Uc, hB2_Vz, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : Euc4) 2) hopen hSlice
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hUc_open 0 (h0_Uc rfl)
  refine ⟨r₀ / 2, half_pos hr₀_pos, fun c hc0 hcle => ?_⟩
  have hc_Uc : c ∈ U_c := hr₀_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hc0]; linarith)
  have hbd : ∀ z : Euc4, ‖fderiv ℝ (fun w => v0RotMap g (c, w)) z‖ ≤ 1 / 2 := fun z => by
    by_cases hz2 : ‖z‖ ≤ 2
    · have hlt : F_fd (c, z) < 1 / 2 :=
        hProd (Set.mk_mem_prod hc_Uc (hB2_Vz (mem_closedBall_zero_iff.mpr hz2)))
      exact hlt.le
    · push Not at hz2
      have hev : (fun w : Euc4 => v0RotMap g (c, w)) =ᶠ[𝓝 z] fun _ => (0 : Euc4) :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hz2)
          fun w hw => hrot_zero_out c w hw.le
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : Euc4) z).fderiv, norm_zero]
      norm_num
  refine ⟨banachContractionDiffeoEuc (fun z => v0RotMap g (c, z)) (hrot_cd_z c) hbd, fun z => ?_⟩
  rw [banachContractionDiffeoEuc_apply]
  unfold v0RotMap
  abel

/-- Helper: any `z : Euc4` in the tiny radial/angular box around `v0ModelBdySlab` lies inside
`Metric.thickening η_0 v0ModelBdySlab`. -/
private lemma v0_bdySlide_mem_thickening {η_0 δ η_ang : ℝ}
    (_hη0 : 0 < η_0) (hδ0 : 0 < δ) (hδ_512 : δ ≤ 1 / 512) (hδ_η : δ ≤ η_0 / 64)
    (hηa_pos : 0 < η_ang) (hηa_64 : η_ang ≤ 1 / 64) (hηa_η : η_ang ≤ η_0 / 4)
    {z : Euc4}
    (hr1_lo : 63 / 64 - 4 * δ < ‖euc4FstCLM z‖) (hr1_hi : ‖euc4FstCLM z‖ < 63 / 64 + 2 * δ)
    (hr2_lo : 63 / 64 - 2 * δ < ‖euc4SndCLM z‖) (hr2_hi : ‖euc4SndCLM z‖ < 63 / 64 + 8 * δ)
    (huc_lo : (7 / 8 : ℝ) < inner ℝ (euc4FstCLM z) v0CenterDir / ‖euc4FstCLM z‖)
    (hsc_hi : |inner ℝ (euc4FstCLM z) v0CenterPerp / ‖euc4FstCLM z‖| < v0SinDev8 + η_ang / 2) :
    z ∈ Metric.thickening η_0 v0ModelBdySlab := by
  obtain ⟨hs16_pos, hs16_lt8, hs8_lt⟩ := v0SinDev_bounds
  have hr1_pos : (0 : ℝ) < ‖euc4FstCLM z‖ := by linarith
  have hr2_pos : (0 : ℝ) < ‖euc4SndCLM z‖ := by linarith
  set sc : ℝ := inner ℝ (euc4FstCLM z) v0CenterPerp / ‖euc4FstCLM z‖
  set uc : ℝ := inner ℝ (euc4FstCLM z) v0CenterDir / ‖euc4FstCLM z‖
  set v1 : Euc 2 := ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z
  set v2 : Euc 2 := ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z
  have hv1_n : ‖v1‖ = 1 := by
    dsimp only [v1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_cancel₀ hr1_pos.ne']
  have hv2_n : ‖v2‖ = 1 := by
    dsimp only [v2]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr2_pos.le), inv_mul_cancel₀ hr2_pos.ne']
  obtain ⟨u_neg, hu_neg⟩ := swarmDiskShift2D_bijective.2 v2
  have hu_neg_n : ‖u_neg‖ = 1 := by rw [← norm_swarmDiskShift2D, hu_neg]; exact hv2_n
  let u_bdy : ClosedD2 := ⟨-u_neg, mem_closedBall_zero_iff.mpr (by rw [norm_neg, hu_neg_n])⟩
  have hub_n : ‖(u_bdy : Euc 2)‖ = 1 := by simp [u_bdy, hu_neg_n]
  let s_cl : ℝ := max (-v0SinDev8) (min v0SinDev8 sc)
  have hscl_mem : s_cl ∈ Set.Icc (-v0SinDev8) v0SinDev8 :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcont_sin : Continuous (fun w0 : ℝ => Real.sin (swarmShiftAngle (w0 / 8) - 1 / 16)) :=
    Real.continuous_sin.comp ((contDiff_swarmShiftAngle.continuous.comp (continuous_id.div_const 8)).sub continuous_const)
  have hval_neg : Real.sin (swarmShiftAngle (-(1 : ℝ) / 8) - 1 / 16) = -v0SinDev8 := by
    unfold v0SinDev8 swarmShiftAngle
    have harg : -(1 : ℝ) / 8 + 1 / 16 - 7 / 8 * Real.sin (-(1 : ℝ) / 8) - 1 / 16 =
        -(1 / 8 + 1 / 16 - 7 / 8 * Real.sin (1 / 8) - 1 / 16) := by
      rw [show -(1 : ℝ) / 8 = -(1 / 8 : ℝ) by ring, Real.sin_neg]; ring
    rw [harg, Real.sin_neg]
  have hval_pos : Real.sin (swarmShiftAngle ((1 : ℝ) / 8) - 1 / 16) = v0SinDev8 := rfl
  have hmem_iv : s_cl ∈ Set.Icc (Real.sin (swarmShiftAngle (-(1 : ℝ) / 8) - 1 / 16))
      (Real.sin (swarmShiftAngle ((1 : ℝ) / 8) - 1 / 16)) := by
    rw [hval_neg, hval_pos]; exact hscl_mem
  obtain ⟨w0, hw0_Icc, hw0_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    hcont_sin.continuousOn hmem_iv
  dsimp only at hw0_eq
  let w_bdy : ClosedD2 := ⟨WithLp.toLp 2 ![w0, 0], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![w0, 0] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [hw0_Icc.1, hw0_Icc.2]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![w0, 0] : Euc 2)]⟩
  let p_bdy : StandardHandle := (u_bdy, w_bdy)
  let z0 : Euc4 := swarmModelMeridianB.framing p_bdy
  have hz0_mem : z0 ∈ v0ModelBdySlab := ⟨p_bdy, ⟨hub_n, rfl⟩, rfl⟩
  have hz0_fst : euc4FstCLM z0 = (63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle (w0 / 8)) torusBaseE0 := by
    change euc4FstCLM (swarmMeridianBExt (handleToEuc4 p_bdy)) = _
    unfold swarmMeridianBExt
    simp [p_bdy, w_bdy, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    norm_num
  have hz0_snd : euc4SndCLM z0 = (63 / 64 : ℝ) • v2 := by
    change euc4SndCLM (swarmMeridianBExt (handleToEuc4 p_bdy)) = _
    unfold swarmMeridianBExt
    have hw1z : (euc4ToEuc2Prod (handleToEuc4 p_bdy)).2 1 = 0 := by
      simp [p_bdy, w_bdy, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have huf : euc4FstCLM (handleToEuc4 p_bdy) = -u_neg := by
      simp [p_bdy, u_bdy, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hw1z, huf, neg_neg, hu_neg, zero_div, Real.cos_zero, Real.sin_zero]
    norm_num
  set v10 : Euc 2 := rotAngle2D (swarmShiftAngle (w0 / 8)) torusBaseE0
  have hv10_n : ‖v10‖ = 1 := by dsimp only [v10]; rw [norm_rotAngle2D, norm_torusBaseE0]
  have hdiff_s : |inner ℝ v1 v0CenterPerp - inner ℝ v10 v0CenterPerp| ≤ η_ang / 2 := by
    have h1 : inner ℝ v1 v0CenterPerp = sc := by
      dsimp only [v1, sc]; rw [inner_smul_left]; simp [conj_trivial, div_eq_inv_mul]
    have h2 : inner ℝ v10 v0CenterPerp = s_cl := by
      dsimp only [v10]; rw [v0_inner_rotAngle2D_centerPerp, hw0_eq]
    rw [h1, h2]
    have habs := abs_lt.mp hsc_hi
    dsimp only [s_cl]
    rcases le_total sc v0SinDev8 with hle8 | hge8
    · rw [min_eq_right hle8]
      rcases le_total (-v0SinDev8) sc with hge_n8 | hle_n8
      · rw [max_eq_right hge_n8, sub_self, abs_zero]; linarith
      · rw [max_eq_left hle_n8, abs_le]; constructor <;> linarith
    · rw [min_eq_left hge8, max_eq_right (by linarith : -v0SinDev8 ≤ v0SinDev8), abs_le]
      constructor <;> linarith
  have huc_v1 : inner ℝ v1 v0CenterDir = uc := by
    dsimp only [v1, uc]; rw [inner_smul_left]; simp [conj_trivial, div_eq_inv_mul]
  have huc_v10_pos : (7 / 8 : ℝ) < inner ℝ v10 v0CenterDir := by
    dsimp only [v10]; rw [v0_inner_rotAngle2D_centerDir]
    have hw0_abs : |w0 / 8| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      exact div_le_div_of_nonneg_right (abs_le.mpr hw0_Icc) (by norm_num)
    have hb := swarmShiftAngle_bounds_on_eighth hw0_abs
    have hc := Real.one_sub_sq_div_two_le_cos (x := swarmShiftAngle (w0 / 8) - 1 / 16)
    have hdev_abs : |swarmShiftAngle (w0 / 8) - 1 / 16| ≤ 1 / 16 := by
      rw [abs_le]; constructor <;> linarith
    have hsq : (swarmShiftAngle (w0 / 8) - 1 / 16) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdev_abs 2
    linarith
  have hortho : ∀ w : Euc 2, ‖w‖ ^ 2 = (inner ℝ w v0CenterDir) ^ 2 + (inner ℝ w v0CenterPerp) ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, v0CenterDir, v0CenterPerp, rotAngle2D, torusBaseE0,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      mul_one, mul_zero, sub_zero, add_zero, zero_sub, zero_add]
    have hcs := Real.cos_sq_add_sin_sq (1 / 16 : ℝ)
    nlinarith only [sq_nonneg (w 0), sq_nonneg (w 1), hcs]
  have hdiff_u : |inner ℝ v1 v0CenterDir - inner ℝ v10 v0CenterDir| ≤ η_ang / 2 := by
    have hsq1 := hortho v1; rw [hv1_n, one_pow] at hsq1
    have hsq2 := hortho v10; rw [hv10_n, one_pow] at hsq2
    have hprod : (inner ℝ v1 v0CenterDir - inner ℝ v10 v0CenterDir) *
        (inner ℝ v1 v0CenterDir + inner ℝ v10 v0CenterDir) =
        -(inner ℝ v1 v0CenterPerp - inner ℝ v10 v0CenterPerp) *
        (inner ℝ v1 v0CenterPerp + inner ℝ v10 v0CenterPerp) := by linarith
    have hsum_u : (7 / 4 : ℝ) < inner ℝ v1 v0CenterDir + inner ℝ v10 v0CenterDir := by
      rw [huc_v1]; linarith
    have hs1_le : |inner ℝ v1 v0CenterPerp| ≤ 1 / 16 := by
      have h : inner ℝ v1 v0CenterPerp = sc := by
        dsimp only [v1, sc]; rw [inner_smul_left]; simp [conj_trivial, div_eq_inv_mul]
      rw [h]; linarith
    have hs2_le : |inner ℝ v10 v0CenterPerp| ≤ 1 / 16 := by
      dsimp only [v10]; rw [v0_inner_rotAngle2D_centerPerp, hw0_eq]
      have hsc_abs : |s_cl| ≤ v0SinDev8 := abs_le.mpr hscl_mem
      linarith
    have hsum_s : |inner ℝ v1 v0CenterPerp + inner ℝ v10 v0CenterPerp| ≤ 1 / 8 :=
      (abs_add_le _ _).trans (by linarith)
    have habs_prod := congrArg abs hprod
    rw [abs_mul, abs_mul, abs_neg,
      abs_of_pos (by linarith : (0 : ℝ) < inner ℝ v1 v0CenterDir + inner ℝ v10 v0CenterDir)] at habs_prod
    have h1 : |inner ℝ v1 v0CenterDir - inner ℝ v10 v0CenterDir| * (7 / 4) ≤
        |inner ℝ v1 v0CenterPerp - inner ℝ v10 v0CenterPerp| * (1 / 8) := by
      have ha : |inner ℝ v1 v0CenterDir - inner ℝ v10 v0CenterDir| * (7 / 4) ≤
          |inner ℝ v1 v0CenterDir - inner ℝ v10 v0CenterDir| * (inner ℝ v1 v0CenterDir + inner ℝ v10 v0CenterDir) :=
        mul_le_mul_of_nonneg_left hsum_u.le (abs_nonneg _)
      have hb : |inner ℝ v1 v0CenterPerp - inner ℝ v10 v0CenterPerp| *
          |inner ℝ v1 v0CenterPerp + inner ℝ v10 v0CenterPerp| ≤
          |inner ℝ v1 v0CenterPerp - inner ℝ v10 v0CenterPerp| * (1 / 8) :=
        mul_le_mul_of_nonneg_left hsum_s (abs_nonneg _)
      linarith
    linarith
  have hv1_dist : ‖v1 - v10‖ ≤ η_ang := by
    have hsq := hortho (v1 - v10)
    rw [inner_sub_left, inner_sub_left] at hsq
    have h1 : (inner ℝ v1 v0CenterDir - inner ℝ v10 v0CenterDir) ^ 2 ≤ (η_ang / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hdiff_u, abs_nonneg (inner ℝ v1 v0CenterDir - inner ℝ v10 v0CenterDir)]
    have h2 : (inner ℝ v1 v0CenterPerp - inner ℝ v10 v0CenterPerp) ^ 2 ≤ (η_ang / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hdiff_s, abs_nonneg (inner ℝ v1 v0CenterPerp - inner ℝ v10 v0CenterPerp)]
    nlinarith only [hsq, h1, h2, hηa_pos, norm_nonneg (v1 - v10)]
  have hfst_dist : ‖euc4FstCLM (z - z0)‖ ≤ 4 * δ + η_ang := by
    rw [map_sub, hz0_fst]
    have hrew : euc4FstCLM z - (63 / 64 : ℝ) • v10 =
        (‖euc4FstCLM z‖ - 63 / 64) • v1 + (63 / 64 : ℝ) • (v1 - v10) := by
      rw [sub_smul, smul_sub]
      have hsm : ‖euc4FstCLM z‖ • v1 = euc4FstCLM z := by
        dsimp only [v1]; rw [smul_smul, mul_inv_cancel₀ hr1_pos.ne', one_smul]
      rw [hsm]; abel
    rw [hrew]
    have h1 : ‖(‖euc4FstCLM z‖ - 63 / 64) • v1‖ = |‖euc4FstCLM z‖ - 63 / 64| := by
      rw [norm_smul, hv1_n, mul_one, Real.norm_eq_abs]
    have h2 : ‖(63 / 64 : ℝ) • (v1 - v10)‖ = (63 / 64 : ℝ) * ‖v1 - v10‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 63 / 64)]
    have htri := norm_add_le ((‖euc4FstCLM z‖ - 63 / 64) • v1) ((63 / 64 : ℝ) • (v1 - v10))
    rw [h1, h2] at htri
    have hrad : |‖euc4FstCLM z‖ - 63 / 64| ≤ 4 * δ := by rw [abs_le]; constructor <;> linarith
    nlinarith only [htri, hrad, hv1_dist, hηa_pos]
  have hsnd_dist : ‖euc4SndCLM (z - z0)‖ ≤ 8 * δ := by
    rw [map_sub, hz0_snd]
    have hrew : euc4SndCLM z - (63 / 64 : ℝ) • v2 = (‖euc4SndCLM z‖ - 63 / 64) • v2 := by
      rw [sub_smul]
      have hsm : ‖euc4SndCLM z‖ • v2 = euc4SndCLM z := by
        dsimp only [v2]; rw [smul_smul, mul_inv_cancel₀ hr2_pos.ne', one_smul]
      rw [hsm]
    rw [hrew, norm_smul, hv2_n, mul_one, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith
  rw [Metric.mem_thickening_iff]
  refine ⟨z0, hz0_mem, ?_⟩
  rw [dist_eq_norm]
  have hsq := v0_euc4_norm_sq_split (z - z0)
  have htot : ‖z - z0‖ ≤ ‖euc4FstCLM (z - z0)‖ + ‖euc4SndCLM (z - z0)‖ := by
    nlinarith only [hsq, norm_nonneg (z - z0), norm_nonneg (euc4FstCLM (z - z0)), norm_nonneg (euc4SndCLM (z - z0))]
  linarith

set_option maxHeartbeats 1600000 in
/-- **Arbitrarily-Tiny `v0ModelBdySlab`-Supported Norm-Preserving Angular Slide (`v0_exists_tinyBdySlide_diffeo`)**:
For ANY `η_0 > 0` and ANY `δ > 0` with `δ ≤ min (1 / 4096) (η_0 / 64)`, constructs a smooth
diffeomorphism `φ_ang : SmoothEucDiffeo 4` such that:
1. `φ_ang` preserves `‖euc4FstCLM z‖` AND `‖euc4SndCLM z‖` **IDENTICALLY** on ALL of `Euc4`!
2. `φ_ang z = z` for EVERY `z ∉ Metric.thickening η_0 v0ModelBdySlab` (and in particular outside
   `Metric.ball 0 2` and on all of `DiffTop.ModelWhitneyQuarter`!)!
3. For EVERY `z ∈ v0ModelExactNeck ∪ v0ModelOuterSlab`,
   `φ_ang (v0Scale1 δ z) ∉ v0ModelNeckAndSlab` AND
   `φ_ang (v0Scale1 δ z) ∉ swarmModelMeridianB.framing '' {p.1 | p : attachingRegion}` AND
   `φ_ang (v0Scale1 δ z) ∉ swarmModelMeridianA.framing '' {p.1 | p : attachingRegion}`! -/
theorem v0_exists_tinyBdySlide_diffeo {η_0 δ : ℝ}
    (hη0 : 0 < η_0) (hδ0 : 0 < δ) (hδ_le : δ ≤ min (1 / 4096) (η_0 / 64)) :
    ∃ φ_ang : SmoothEucDiffeo 4,
      (∀ z : Euc4, ‖euc4FstCLM (φ_ang.toEquiv z)‖ = ‖euc4FstCLM z‖ ∧
        ‖euc4SndCLM (φ_ang.toEquiv z)‖ = ‖euc4SndCLM z‖) ∧
      (∀ z : Euc4, z ∉ Metric.thickening η_0 v0ModelBdySlab → φ_ang.toEquiv z = z) ∧
      (∀ z : Euc4, (2 : ℝ) ≤ ‖z‖ → φ_ang.toEquiv z = z) ∧
      (∀ z ∈ v0ModelNeckAndSlab, φ_ang.toEquiv (v0Scale1 δ z) ∉ v0ModelNeckAndSlab) ∧
      (∀ z ∈ v0ModelNeckAndSlab, ∀ p : attachingRegion,
        φ_ang.toEquiv (v0Scale1 δ z) ≠ swarmModelMeridianB.framing p.1 ∧
        φ_ang.toEquiv (v0Scale1 δ z) ≠ swarmModelMeridianA.framing p.1) := by
  have hδ_4096 : δ ≤ 1 / 4096 := hδ_le.trans (min_le_left _ _)
  have hδ_512 : δ ≤ 1 / 512 := by linarith [hδ_4096]
  have hδ_η : δ ≤ η_0 / 64 := hδ_le.trans (min_le_right _ _)
  let η_ang : ℝ := min (1 / 64) (η_0 / 4)
  have hηa_pos : 0 < η_ang := lt_min (by norm_num) (by linarith)
  have hηa_64 : η_ang ≤ 1 / 64 := min_le_left _ _
  have hηa_η : η_ang ≤ η_0 / 4 := min_le_right _ _
  obtain ⟨hs16_pos, hs16_lt8, hs8_lt⟩ := v0SinDev_bounds
  let s_hi : ℝ := v0SinDev8 + η_ang / 4
  let s_out : ℝ := v0SinDev8 + η_ang / 2
  have hshi_gt : v0SinDev8 < s_hi := by dsimp only [s_hi]; linarith
  have hsout_gt : s_hi < s_out := by dsimp only [s_hi, s_out]; linarith
  have hsout_lt : s_out < 1 / 16 := by dsimp only [s_out]; linarith
  -- Globally `C^∞` safe norm of `euc4FstCLM z` matching `‖euc4FstCLM z‖` for `‖euc4FstCLM z‖ ≥ 1/2`:
  let r1_safe : Euc4 → ℝ := fun z =>
    Real.sqrt (‖euc4FstCLM z‖ ^ 2 + (1 / 16 : ℝ) * (1 - v0Bump1D (1 / 16) (1 / 4) (‖euc4FstCLM z‖ ^ 2)))
  have hr1s_arg_pos : ∀ z : Euc4,
      (1 / 16 : ℝ) ≤ ‖euc4FstCLM z‖ ^ 2 + (1 / 16 : ℝ) * (1 - v0Bump1D (1 / 16) (1 / 4) (‖euc4FstCLM z‖ ^ 2)) := fun z => by
    by_cases h : ‖euc4FstCLM z‖ ^ 2 ≤ 1 / 16
    · rw [v0Bump1D_zero (by norm_num : (1 / 16 : ℝ) < 1 / 4) h]; nlinarith [sq_nonneg ‖euc4FstCLM z‖]
    · push Not at h
      have hb := v0Bump1D_bounds (1 / 16) (1 / 4) (‖euc4FstCLM z‖ ^ 2)
      nlinarith
  have hr1s_cd : ContDiff ℝ ∞ r1_safe := by
    have hnf : ContDiff ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖ ^ 2) :=
      (contDiff_norm_sq_euc 2).comp euc4FstCLM.contDiff
    have harg : ContDiff ℝ ∞ (fun z : Euc4 =>
        ‖euc4FstCLM z‖ ^ 2 + (1 / 16 : ℝ) * (1 - v0Bump1D (1 / 16) (1 / 4) (‖euc4FstCLM z‖ ^ 2))) :=
      hnf.add (contDiff_const.mul (contDiff_const.sub ((contDiff_v0Bump1D _ _).comp hnf)))
    exact harg.sqrt fun z => by linarith [hr1s_arg_pos z]
  have hr1s_pos : ∀ z : Euc4, (0 : ℝ) < r1_safe z := fun z =>
    Real.sqrt_pos.mpr (by linarith [hr1s_arg_pos z])
  have hr1s_eq : ∀ z : Euc4, (1 / 2 : ℝ) ≤ ‖euc4FstCLM z‖ → r1_safe z = ‖euc4FstCLM z‖ := fun z hz => by
    have hsq : (1 / 4 : ℝ) ≤ ‖euc4FstCLM z‖ ^ 2 := by nlinarith
    dsimp only [r1_safe]
    rw [v0Bump1D_one (by norm_num : (1 / 16 : ℝ) < 1 / 4) hsq, sub_self, mul_zero, add_zero,
      Real.sqrt_sq (norm_nonneg _)]
  let u_c : Euc4 → ℝ := fun z => inner ℝ (euc4FstCLM z) v0CenterDir / r1_safe z
  let s_c : Euc4 → ℝ := fun z => inner ℝ (euc4FstCLM z) v0CenterPerp / r1_safe z
  have huc_cd : ContDiff ℝ ∞ u_c := by
    have hnum : ContDiff ℝ ∞ (fun z : Euc4 => inner ℝ (euc4FstCLM z) v0CenterDir) := by
      convert (innerSL ℝ v0CenterDir).contDiff.comp euc4FstCLM.contDiff using 1
      funext z; exact (real_inner_comm (euc4FstCLM z) v0CenterDir).symm
    exact hnum.div hr1s_cd fun z => (hr1s_pos z).ne'
  have hsc_cd : ContDiff ℝ ∞ s_c := by
    have hnum : ContDiff ℝ ∞ (fun z : Euc4 => inner ℝ (euc4FstCLM z) v0CenterPerp) := by
      convert (innerSL ℝ v0CenterPerp).contDiff.comp euc4FstCLM.contDiff using 1
      funext z; exact (real_inner_comm (euc4FstCLM z) v0CenterPerp).symm
    exact hnum.div hr1s_cd fun z => (hr1s_pos z).ne'
  -- Smooth cutoff `g(z)` supported strictly inside `Metric.thickening η_0 v0ModelBdySlab`:
  let χ_1 : Euc4 → ℝ := fun z =>
    v0BumpBox1D ((63 / 64 - 4 * δ) ^ 2) ((63 / 64 - 2 * δ) ^ 2)
      ((63 / 64 + δ) ^ 2) ((63 / 64 + 2 * δ) ^ 2) (‖euc4FstCLM z‖ ^ 2)
  let χ_2 : Euc4 → ℝ := fun z =>
    v0BumpBox1D ((63 / 64 - 2 * δ) ^ 2) ((63 / 64 - δ) ^ 2)
      ((63 / 64 + 4 * δ) ^ 2) ((63 / 64 + 8 * δ) ^ 2) (‖euc4SndCLM z‖ ^ 2)
  let χ_uc : Euc4 → ℝ := fun z => v0Bump1D (7 / 8) (15 / 16) (u_c z)
  let χ_sc : Euc4 → ℝ := fun z => 1 - v0Bump1D (s_hi ^ 2) (s_out ^ 2) (s_c z ^ 2)
  let g : Euc4 → ℝ := fun z => s_c z * χ_1 z * χ_2 z * χ_uc z * χ_sc z
  have hχ1_cd : ContDiff ℝ ∞ χ_1 :=
    (contDiff_v0BumpBox1D _ _ _ _).comp ((contDiff_norm_sq_euc 2).comp euc4FstCLM.contDiff)
  have hχ2_cd : ContDiff ℝ ∞ χ_2 :=
    (contDiff_v0BumpBox1D _ _ _ _).comp ((contDiff_norm_sq_euc 2).comp euc4SndCLM.contDiff)
  have hχuc_cd : ContDiff ℝ ∞ χ_uc := (contDiff_v0Bump1D _ _).comp huc_cd
  have hχsc_cd : ContDiff ℝ ∞ χ_sc := contDiff_const.sub ((contDiff_v0Bump1D _ _).comp (hsc_cd.pow 2))
  have hg_cd : ContDiff ℝ ∞ g := (((hsc_cd.mul hχ1_cd).mul hχ2_cd).mul hχuc_cd).mul hχsc_cd
  -- Support of `g` lies strictly inside `Metric.thickening η_0 v0ModelBdySlab` AND `ball 0 2`!
  have hg_supp_bounds : ∀ z : Euc4, g z ≠ 0 →
      (63 / 64 - 4 * δ) < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 63 / 64 + 2 * δ ∧
      (63 / 64 - 2 * δ) < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < 63 / 64 + 8 * δ ∧
      (7 / 8 : ℝ) < u_c z ∧ |s_c z| < s_out := fun z hgz => by
    have h1 : χ_1 z ≠ 0 := fun h => hgz (by simp [g, h])
    have h2 : χ_2 z ≠ 0 := fun h => hgz (by simp [g, h])
    have h3 : χ_uc z ≠ 0 := fun h => hgz (by simp [g, h])
    have h4 : χ_sc z ≠ 0 := fun h => hgz (by simp [g, h])
    have hr1_lo : 63 / 64 - 4 * δ < ‖euc4FstCLM z‖ := by
      by_contra hle; push Not at hle
      have hsq : ‖euc4FstCLM z‖ ^ 2 ≤ (63 / 64 - 4 * δ) ^ 2 := by nlinarith [norm_nonneg (euc4FstCLM z)]
      exact h1 (v0BumpBox1D_zero_left (by nlinarith) hsq)
    have hr1_hi : ‖euc4FstCLM z‖ < 63 / 64 + 2 * δ := by
      by_contra hge; push Not at hge
      have hsq : (63 / 64 + 2 * δ) ^ 2 ≤ ‖euc4FstCLM z‖ ^ 2 := by nlinarith [norm_nonneg (euc4FstCLM z)]
      exact h1 (v0BumpBox1D_zero_right (by nlinarith) hsq)
    have hr2_lo : 63 / 64 - 2 * δ < ‖euc4SndCLM z‖ := by
      by_contra hle; push Not at hle
      have hsq : ‖euc4SndCLM z‖ ^ 2 ≤ (63 / 64 - 2 * δ) ^ 2 := by nlinarith [norm_nonneg (euc4SndCLM z)]
      exact h2 (v0BumpBox1D_zero_left (by nlinarith) hsq)
    have hr2_hi : ‖euc4SndCLM z‖ < 63 / 64 + 8 * δ := by
      by_contra hge; push Not at hge
      have hsq : (63 / 64 + 8 * δ) ^ 2 ≤ ‖euc4SndCLM z‖ ^ 2 := by nlinarith [norm_nonneg (euc4SndCLM z)]
      exact h2 (v0BumpBox1D_zero_right (by nlinarith) hsq)
    have huc_lo : (7 / 8 : ℝ) < u_c z := by
      by_contra hle; push Not at hle
      exact h3 (v0Bump1D_zero (by norm_num : (7 / 8 : ℝ) < 15 / 16) hle)
    have hsc_hi : |s_c z| < s_out := by
      by_contra hge; push Not at hge
      have hsq : s_out ^ 2 ≤ s_c z ^ 2 := by
        rw [← sq_abs (s_c z)]; nlinarith only [hge, abs_nonneg (s_c z), hs16_pos, hs16_lt8, hshi_gt, hsout_gt]
      have h1' : v0Bump1D (s_hi ^ 2) (s_out ^ 2) (s_c z ^ 2) = 1 :=
        v0Bump1D_one (by nlinarith) hsq
      exact h4 (by dsimp only [χ_sc]; linarith)
    exact ⟨hr1_lo, hr1_hi, hr2_lo, hr2_hi, huc_lo, hsc_hi⟩
  have hg_zero_ball2 : ∀ z : Euc4, (2 : ℝ) ≤ ‖z‖ → g z = 0 := fun z hz => by
    by_contra hne
    obtain ⟨_, hr1_hi, _, hr2_hi, _, _⟩ := hg_supp_bounds z hne
    have hsq := v0_euc4_norm_sq_split z
    nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  have hg_supp_thick : ∀ z : Euc4, g z ≠ 0 → z ∈ Metric.thickening η_0 v0ModelBdySlab := fun z hgz => by
    obtain ⟨hr1_lo, hr1_hi, hr2_lo, hr2_hi, huc_lo, hsc_hi⟩ := hg_supp_bounds z hgz
    have hr1s : r1_safe z = ‖euc4FstCLM z‖ := hr1s_eq z (by linarith)
    exact v0_bdySlide_mem_thickening hη0 hδ0 hδ_512 hδ_η hηa_pos hηa_64 hηa_η
      hr1_lo hr1_hi hr2_lo hr2_hi
      (by simpa only [u_c, hr1s] using huc_lo)
      (by simpa only [s_c, s_out, hr1s] using hsc_hi)
  -- Step diffeomorphism `ψ` and iterate `φ_ang := v0_diffeo_iterate ψ N`:
  obtain ⟨c₀, hc₀_pos, hmk⟩ := v0_exists_small_rotFst_diffeo g hg_cd hg_zero_ball2
  let c : ℝ := min c₀ (1 / 16)
  have hc_pos : 0 < c := lt_min hc₀_pos (by norm_num)
  have hc_le16 : c ≤ 1 / 16 := min_le_right _ _
  obtain ⟨ψ, hψ⟩ := hmk c hc_pos.le (min_le_left _ _)
  have hψ_norms : ∀ z : Euc4, ‖euc4FstCLM (ψ.toEquiv z)‖ = ‖euc4FstCLM z‖ ∧
      ‖euc4SndCLM (ψ.toEquiv z)‖ = ‖euc4SndCLM z‖ := fun z => by
    rw [hψ z]
    constructor
    · simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
    · simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4]
  have hψ_fix_of_g0 : ∀ z : Euc4, g z = 0 → ψ.toEquiv z = z := fun z hgz => by
    rw [hψ z, hgz, mul_zero, rotAngle2D_zero]
    ext i; fin_cases i <;> rfl
  obtain ⟨N, hN⟩ := exists_nat_gt ((s_hi - v0SinDev16) / ((1 / 2 : ℝ) * c * v0SinDev16))
  let φ_ang : SmoothEucDiffeo 4 := v0_diffeo_iterate ψ N
  have hIter_norms : ∀ k (z : Euc4), ‖euc4FstCLM ((ψ.toEquiv)^[k] z)‖ = ‖euc4FstCLM z‖ ∧
      ‖euc4SndCLM ((ψ.toEquiv)^[k] z)‖ = ‖euc4SndCLM z‖ := fun k z => by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hψ_norms _).1.trans ih.1, (hψ_norms _).2.trans ih.2⟩
  have hφ_norms : ∀ z : Euc4, ‖euc4FstCLM (φ_ang.toEquiv z)‖ = ‖euc4FstCLM z‖ ∧
      ‖euc4SndCLM (φ_ang.toEquiv z)‖ = ‖euc4SndCLM z‖ := fun z => by
    rw [v0_diffeo_iterate_apply]; exact hIter_norms N z
  have hφ_fix_thick : ∀ z : Euc4, z ∉ Metric.thickening η_0 v0ModelBdySlab → φ_ang.toEquiv z = z := fun z hz =>
    v0_diffeo_iterate_fix ψ N (hψ_fix_of_g0 z (by_contra fun hne => hz (hg_supp_thick z hne)))
  have hφ_fix_ball2 : ∀ z : Euc4, (2 : ℝ) ≤ ‖z‖ → φ_ang.toEquiv z = z := fun z hz =>
    v0_diffeo_iterate_fix ψ N (hψ_fix_of_g0 z (hg_zero_ball2 z hz))
  -- Key 1-step angular monotonicity on the radial plateau `r₁ ∈ [63/64 - 2δ, 63/64 + δ], r₂ ∈ [63/64 - δ, 63/64 + 4δ]`:
  have hψ_step_ang : ∀ z : Euc4,
      63 / 64 - 2 * δ ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 63 / 64 + δ →
      63 / 64 - δ ≤ ‖euc4SndCLM z‖ → ‖euc4SndCLM z‖ ≤ 63 / 64 + 4 * δ →
      (15 / 16 : ℝ) ≤ u_c z →
      (v0SinDev16 ≤ s_c z →
        (15 / 16 : ℝ) ≤ u_c (ψ.toEquiv z) ∧
        (s_c z ≤ s_hi → s_c z + (1 / 2 : ℝ) * c * v0SinDev16 ≤ s_c (ψ.toEquiv z)) ∧
        (v0SinDev8 < s_c z → v0SinDev8 < s_c (ψ.toEquiv z))) ∧
      (s_c z ≤ -v0SinDev16 →
        (15 / 16 : ℝ) ≤ u_c (ψ.toEquiv z) ∧
        (-s_hi ≤ s_c z → s_c (ψ.toEquiv z) ≤ s_c z - (1 / 2 : ℝ) * c * v0SinDev16) ∧
        (s_c z < -v0SinDev8 → s_c (ψ.toEquiv z) < -v0SinDev8)) := by
    intro z hr1_lo hr1_hi hr2_lo hr2_hi huc
    have hr1_ge_half : (1 / 2 : ℝ) ≤ ‖euc4FstCLM z‖ := by linarith
    have hr1s : r1_safe z = ‖euc4FstCLM z‖ := hr1s_eq z hr1_ge_half
    have hr1s' : r1_safe (ψ.toEquiv z) = ‖euc4FstCLM z‖ := by
      rw [hr1s_eq (ψ.toEquiv z) (by rw [(hψ_norms z).1]; exact hr1_ge_half), (hψ_norms z).1]
    have hχ1_one : χ_1 z = 1 :=
      v0BumpBox1D_one (by nlinarith only [hδ0, hδ_512]) (by nlinarith only [hδ0, hδ_512])
        (by nlinarith only [hδ0, hδ_512, hr1_lo]) (by nlinarith only [hδ0, hδ_512, hr1_lo, hr1_hi])
    have hχ2_one : χ_2 z = 1 :=
      v0BumpBox1D_one (by nlinarith only [hδ0, hδ_512]) (by nlinarith only [hδ0, hδ_512])
        (by nlinarith only [hδ0, hδ_512, hr2_lo]) (by nlinarith only [hδ0, hδ_512, hr2_lo, hr2_hi])
    have hχuc_one : χ_uc z = 1 := v0Bump1D_one (by norm_num : (7 / 8 : ℝ) < 15 / 16) huc
    have hχsc_bd : 0 ≤ χ_sc z ∧ χ_sc z ≤ 1 := by
      have hb := v0Bump1D_bounds (s_hi ^ 2) (s_out ^ 2) (s_c z ^ 2)
      dsimp only [χ_sc]; constructor <;> linarith
    have hg_eq : g z = s_c z * χ_sc z := by
      dsimp only [g]; rw [hχ1_one, hχ2_one, hχuc_one]; ring
    set α : ℝ := c * g z
    have huc_sc_next :
        u_c (ψ.toEquiv z) = Real.cos α * u_c z - Real.sin α * s_c z ∧
        s_c (ψ.toEquiv z) = Real.sin α * u_c z + Real.cos α * s_c z := by
      have hf_eq : euc4FstCLM (ψ.toEquiv z) = rotAngle2D α (euc4FstCLM z) := by
        rw [hψ z]; simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, α]
      have hin := v0_rotAngle2D_inner_center α (euc4FstCLM z)
      constructor
      · dsimp only [u_c, s_c]; rw [hf_eq, hr1s', ← hr1s, hin.1]; ring
      · dsimp only [u_c, s_c]; rw [hf_eq, hr1s', ← hr1s, hin.2]; ring
    have hsc_le1 : |s_c z| ≤ 1 := by
      dsimp only [s_c]; rw [hr1s, abs_div, abs_of_pos (by linarith : (0 : ℝ) < ‖euc4FstCLM z‖)]
      rw [div_le_one (by linarith : (0 : ℝ) < ‖euc4FstCLM z‖)]
      calc |inner ℝ (euc4FstCLM z) v0CenterPerp|
          ≤ ‖euc4FstCLM z‖ * ‖v0CenterPerp‖ := abs_real_inner_le_norm _ _
        _ = ‖euc4FstCLM z‖ := by rw [norm_v0CenterPerp, mul_one]
    have hα_abs_le : |α| ≤ 1 / 16 := by
      dsimp only [α]; rw [hg_eq, abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_nonneg hχsc_bd.1]
      have h1 : |s_c z| * χ_sc z ≤ 1 := by nlinarith only [hsc_le1, hχsc_bd.1, hχsc_bd.2, abs_nonneg (s_c z)]
      nlinarith only [h1, hc_pos, hc_le16, hχsc_bd.1, abs_nonneg (s_c z)]
    have huc_sq_sc_sq : u_c z ^ 2 + s_c z ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (euc4FstCLM z)
      have hortho : ‖euc4FstCLM z‖ ^ 2 =
          (inner ℝ (euc4FstCLM z) v0CenterDir) ^ 2 + (inner ℝ (euc4FstCLM z) v0CenterPerp) ^ 2 := by
        rw [h, Fin.sum_univ_two, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, v0CenterDir, v0CenterPerp, rotAngle2D, torusBaseE0,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
          mul_one, mul_zero, sub_zero, add_zero, zero_sub, zero_add]
        have hcs := Real.cos_sq_add_sin_sq (1 / 16 : ℝ)
        nlinarith only [sq_nonneg ((euc4FstCLM z) 0), sq_nonneg ((euc4FstCLM z) 1), hcs]
      dsimp only [u_c, s_c]; rw [hr1s]
      have hr0 : ‖euc4FstCLM z‖ ≠ 0 := by linarith
      field_simp [hr0]; linarith
    have hsc_lt_sout_or_zero : g z = 0 ∨ |s_c z| < s_out := by
      by_cases hgz : g z = 0
      · exact Or.inl hgz
      · exact Or.inr (hg_supp_bounds z hgz).2.2.2.2.2
    have huc_next : (15 / 16 : ℝ) ≤ u_c (ψ.toEquiv z) := by
      rcases hsc_lt_sout_or_zero with hgz | hsc_lt
      · rw [hψ_fix_of_g0 z hgz]; exact huc
      · have habs_s : |s_c z| < 1 / 16 := hsc_lt.trans hsout_lt
        have hs2 : s_c z ^ 2 < (1 / 16 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith only [habs_s, abs_nonneg (s_c z)]
        have huc_big : (99 / 100 : ℝ) < u_c z := by nlinarith only [huc, huc_sq_sc_sq, hs2]
        have hcos := Real.one_sub_sq_div_two_le_cos (x := α)
        have hsin_abs : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα_abs_le
        have hα2 : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hα_abs_le, abs_nonneg α]
        have hprod_le : |Real.sin α * s_c z| ≤ (1 / 16) * (1 / 16) := by
          rw [abs_mul]; nlinarith only [hsin_abs, habs_s, abs_nonneg (Real.sin α), abs_nonneg (s_c z)]
        rw [huc_sc_next.1]
        nlinarith only [huc_big, hcos, hα2, (abs_le.mp hprod_le).2]
    constructor
    · intro hpos
      refine ⟨huc_next, ?_, ?_⟩
      · intro hle_hi
        have hχsc_one : χ_sc z = 1 := by
          dsimp only [χ_sc]
          rw [v0Bump1D_zero (by nlinarith only [hs16_pos, hs16_lt8, hshi_gt, hsout_gt])
            (by nlinarith only [hpos, hle_hi, hs16_pos, hs16_lt8, hshi_gt]), sub_zero]
        have hα_eq : α = c * s_c z := by dsimp only [α]; rw [hg_eq, hχsc_one, mul_one]
        have hα_pos : 0 < α := by rw [hα_eq]; exact mul_pos hc_pos (by linarith only [hpos, hs16_pos])
        have hsin_lb : α - α ^ 3 / 6 < Real.sin α := Real.sin_gt_sub_cube hα_pos
        have hcos_lb : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
        rw [huc_sc_next.2]
        have hα_le : α ≤ 1 / 16 := (abs_le.mp hα_abs_le).2
        have hα_ge : c * v0SinDev16 ≤ α := by rw [hα_eq]; nlinarith only [hc_pos, hpos]
        have hα2 : α ^ 2 ≤ 1 / 256 := by nlinarith only [hα_pos, hα_le]
        have hα3 : α ^ 3 ≤ (1 / 256 : ℝ) * α := by
          rw [show α ^ 3 = α ^ 2 * α by ring]; exact mul_le_mul_of_nonneg_right hα2 hα_pos.le
        have hsc_le16 : s_c z ≤ 1 / 16 := by linarith only [hle_hi, hsout_gt, hsout_lt]
        have hα2s : α ^ 2 * s_c z ≤ (1 / 256 : ℝ) * α := by
          have h1 : α ^ 2 ≤ (1 / 16 : ℝ) * α := by nlinarith only [hα_pos, hα_le]
          nlinarith only [h1, hsc_le16, hpos, hs16_pos, hα_pos]
        have h1 : (15 / 16 : ℝ) * (α - α ^ 3 / 6) ≤ Real.sin α * u_c z := by
          nlinarith only [huc, hsin_lb, hα_pos, hα_le, hα3]
        have h2 : s_c z - (1 / 512 : ℝ) * α ≤ Real.cos α * s_c z := by
          nlinarith only [hcos_lb, hpos, hs16_pos, hα2s]
        nlinarith only [h1, h2, hα_pos, hα_ge, hα3]
      · intro hgt8
        rcases hsc_lt_sout_or_zero with hgz | hsc_lt
        · rw [hψ_fix_of_g0 z hgz]; exact hgt8
        · have hα_nn : 0 ≤ α := by
            dsimp only [α]; rw [hg_eq]
            exact mul_nonneg hc_pos.le (mul_nonneg (by linarith only [hpos, hs16_pos]) hχsc_bd.1)
          have hcos_lb : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
          have hsin_lb : α - α ^ 3 / 6 ≤ Real.sin α := by
            by_cases h0 : α = 0
            · simp [h0]
            · exact (Real.sin_gt_sub_cube (lt_of_le_of_ne hα_nn (Ne.symm h0))).le
          have hα_le : α ≤ 1 / 16 := (abs_le.mp hα_abs_le).2
          have hα2 : α ^ 2 ≤ 1 / 256 := by nlinarith only [hα_nn, hα_le]
          have hα3 : α ^ 3 ≤ (1 / 256 : ℝ) * α := by
            rw [show α ^ 3 = α ^ 2 * α by ring]; exact mul_le_mul_of_nonneg_right hα2 hα_nn
          have hsc_lt16 : s_c z < 1 / 16 := (abs_lt.mp (hsc_lt.trans hsout_lt)).2
          have hα2s : α ^ 2 * s_c z ≤ (1 / 256 : ℝ) * α := by
            have h1 : α ^ 2 ≤ (1 / 16 : ℝ) * α := by nlinarith only [hα_nn, hα_le]
            nlinarith only [h1, hsc_lt16, hpos, hs16_pos, hα_nn]
          rw [huc_sc_next.2]
          have h1 : (15 / 16 : ℝ) * (α - α ^ 3 / 6) ≤ Real.sin α * u_c z := by
            nlinarith only [huc, hsin_lb, hα_nn, hα_le, hα3]
          have h2 : s_c z - (1 / 512 : ℝ) * α ≤ Real.cos α * s_c z := by
            nlinarith only [hcos_lb, hpos, hs16_pos, hα2s]
          nlinarith only [h1, h2, hgt8, hα_nn, hα3]
    · intro hneg
      refine ⟨huc_next, ?_, ?_⟩
      · intro hge_nhi
        have hχsc_one : χ_sc z = 1 := by
          dsimp only [χ_sc]
          rw [v0Bump1D_zero (by nlinarith only [hs16_pos, hs16_lt8, hshi_gt, hsout_gt])
            (by nlinarith only [hneg, hge_nhi, hs16_pos, hs16_lt8, hshi_gt]), sub_zero]
        have hα_eq : α = c * s_c z := by dsimp only [α]; rw [hg_eq, hχsc_one, mul_one]
        have hα_neg : α < 0 := by rw [hα_eq]; nlinarith only [hc_pos, hneg, hs16_pos]
        have hsin_ub : Real.sin α < α - α ^ 3 / 6 := by
          have h := Real.sin_gt_sub_cube (show 0 < -α by linarith only [hα_neg])
          rw [Real.sin_neg] at h; linarith only [h]
        have hcos_lb : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
        rw [huc_sc_next.2]
        have hα_ge : -(1 / 16 : ℝ) ≤ α := (abs_le.mp hα_abs_le).1
        have hα_le : α ≤ -(c * v0SinDev16) := by rw [hα_eq]; nlinarith only [hc_pos, hneg]
        have hα2 : α ^ 2 ≤ 1 / 256 := by nlinarith only [hα_neg, hα_ge]
        have hα3 : (1 / 256 : ℝ) * α ≤ α ^ 3 := by
          rw [show α ^ 3 = α ^ 2 * α by ring]; exact mul_le_mul_of_nonpos_right hα2 hα_neg.le
        have hsc_ge16 : -(1 / 16 : ℝ) ≤ s_c z := by linarith only [hge_nhi, hsout_gt, hsout_lt]
        have hα2s : (1 / 256 : ℝ) * α ≤ α ^ 2 * s_c z := by
          have h1 : α ^ 2 ≤ -(1 / 16 : ℝ) * α := by nlinarith only [hα_neg, hα_ge]
          nlinarith only [h1, hsc_ge16, hneg, hs16_pos, hα_neg]
        have h1 : Real.sin α * u_c z ≤ (15 / 16 : ℝ) * (α - α ^ 3 / 6) := by
          nlinarith only [huc, hsin_ub, hα_neg, hα_ge, hα3]
        have h2 : Real.cos α * s_c z ≤ s_c z - (1 / 512 : ℝ) * α := by
          nlinarith only [hcos_lb, hneg, hs16_pos, hα2s]
        nlinarith only [h1, h2, hα_neg, hα_le, hα3]
      · intro hlt8
        rcases hsc_lt_sout_or_zero with hgz | hsc_lt
        · rw [hψ_fix_of_g0 z hgz]; exact hlt8
        · have hα_np : α ≤ 0 := by
            dsimp only [α]; rw [hg_eq]
            exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le
              (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hneg, hs16_pos]) hχsc_bd.1)
          have hcos_lb : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
          have hsin_ub : Real.sin α ≤ α - α ^ 3 / 6 := by
            by_cases h0 : α = 0
            · simp [h0]
            · have hlt0 : α < 0 := lt_of_le_of_ne hα_np h0
              have h := Real.sin_gt_sub_cube (show 0 < -α by linarith only [hlt0])
              rw [Real.sin_neg] at h; linarith only [h]
          have hα_ge : -(1 / 16 : ℝ) ≤ α := (abs_le.mp hα_abs_le).1
          have hα2 : α ^ 2 ≤ 1 / 256 := by nlinarith only [hα_np, hα_ge]
          have hα3 : (1 / 256 : ℝ) * α ≤ α ^ 3 := by
            rw [show α ^ 3 = α ^ 2 * α by ring]; exact mul_le_mul_of_nonpos_right hα2 hα_np
          have hsc_gt16 : -(1 / 16 : ℝ) < s_c z := (abs_lt.mp (hsc_lt.trans hsout_lt)).1
          have hα2s : (1 / 256 : ℝ) * α ≤ α ^ 2 * s_c z := by
            have h1 : α ^ 2 ≤ -(1 / 16 : ℝ) * α := by nlinarith only [hα_np, hα_ge]
            nlinarith only [h1, hsc_gt16, hneg, hs16_pos, hα_np]
          rw [huc_sc_next.2]
          have h1 : Real.sin α * u_c z ≤ (15 / 16 : ℝ) * (α - α ^ 3 / 6) := by
            nlinarith only [huc, hsin_ub, hα_np, hα_ge, hα3]
          have h2 : Real.cos α * s_c z ≤ s_c z - (1 / 512 : ℝ) * α := by
            nlinarith only [hcos_lb, hneg, hs16_pos, hα2s]
          nlinarith only [h1, h2, hlt8, hα_np, hα3]
  -- Iterated angular escape: on the radial plateau, `|s_c z| = v0SinDev16` → `|s_c (φ_ang z)| > v0SinDev8`:
  have hφ_escape : ∀ z : Euc4,
      63 / 64 - 2 * δ ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 63 / 64 + δ →
      63 / 64 - δ ≤ ‖euc4SndCLM z‖ → ‖euc4SndCLM z‖ ≤ 63 / 64 + 4 * δ →
      (15 / 16 : ℝ) ≤ u_c z → |s_c z| = v0SinDev16 →
      v0SinDev8 < |s_c (φ_ang.toEquiv z)| := by
    intro z hr1_lo hr1_hi hr2_lo hr2_hi huc hsc_eq
    have hstep_pos : v0SinDev16 ≤ s_c z →
        ∀ k : ℕ, (15 / 16 : ℝ) ≤ u_c ((ψ.toEquiv)^[k] z) ∧
          (v0SinDev8 < s_c ((ψ.toEquiv)^[k] z) ∨
            v0SinDev16 + (k : ℝ) * ((1 / 2 : ℝ) * c * v0SinDev16) ≤ s_c ((ψ.toEquiv)^[k] z)) := by
      intro h0 k
      induction k with
      | zero => simp [huc, h0]
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have hnm := hIter_norms m z
        have hm_pos : v0SinDev16 ≤ s_c ((ψ.toEquiv)^[m] z) := by
          rcases ih.2 with hgt | hge
          · linarith
          · have : (0 : ℝ) ≤ (m : ℝ) * ((1 / 2 : ℝ) * c * v0SinDev16) := by positivity
            linarith
        have hst := (hψ_step_ang ((ψ.toEquiv)^[m] z) (hnm.1.symm ▸ hr1_lo) (hnm.1.symm ▸ hr1_hi)
          (hnm.2.symm ▸ hr2_lo) (hnm.2.symm ▸ hr2_hi) ih.1).1 hm_pos
        refine ⟨hst.1, ?_⟩
        by_cases hgt8 : v0SinDev8 < s_c ((ψ.toEquiv)^[m] z)
        · exact Or.inl (hst.2.2 hgt8)
        · push Not at hgt8
          have hge_m : v0SinDev16 + (m : ℝ) * ((1 / 2 : ℝ) * c * v0SinDev16) ≤ s_c ((ψ.toEquiv)^[m] z) :=
            ih.2.resolve_left (not_lt.mpr hgt8)
          right
          have hinc := hst.2.1 (hgt8.trans hshi_gt.le)
          push_cast; linarith
    have hstep_neg : s_c z ≤ -v0SinDev16 →
        ∀ k : ℕ, (15 / 16 : ℝ) ≤ u_c ((ψ.toEquiv)^[k] z) ∧
          (s_c ((ψ.toEquiv)^[k] z) < -v0SinDev8 ∨
            s_c ((ψ.toEquiv)^[k] z) ≤ -v0SinDev16 - (k : ℝ) * ((1 / 2 : ℝ) * c * v0SinDev16)) := by
      intro h0 k
      induction k with
      | zero => simp [huc, h0]
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have hnm := hIter_norms m z
        have hm_neg : s_c ((ψ.toEquiv)^[m] z) ≤ -v0SinDev16 := by
          rcases ih.2 with hlt | hle
          · linarith
          · have : (0 : ℝ) ≤ (m : ℝ) * ((1 / 2 : ℝ) * c * v0SinDev16) := by positivity
            linarith
        have hst := (hψ_step_ang ((ψ.toEquiv)^[m] z) (hnm.1.symm ▸ hr1_lo) (hnm.1.symm ▸ hr1_hi)
          (hnm.2.symm ▸ hr2_lo) (hnm.2.symm ▸ hr2_hi) ih.1).2 hm_neg
        refine ⟨hst.1, ?_⟩
        by_cases hlt8 : s_c ((ψ.toEquiv)^[m] z) < -v0SinDev8
        · exact Or.inl (hst.2.2 hlt8)
        · push Not at hlt8
          have hle_m : s_c ((ψ.toEquiv)^[m] z) ≤ -v0SinDev16 - (m : ℝ) * ((1 / 2 : ℝ) * c * v0SinDev16) :=
            ih.2.resolve_left (not_lt.mpr hlt8)
          right
          have hdec := hst.2.1 (by linarith)
          push_cast; linarith
    have hN_mul : s_hi - v0SinDev16 < (N : ℝ) * ((1 / 2 : ℝ) * c * v0SinDev16) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * c * v0SinDev16)).mp hN
    rw [v0_diffeo_iterate_apply]
    rcases eq_or_eq_neg_of_abs_eq hsc_eq with hpos | hneg
    · have hN_res := (hstep_pos hpos.ge N).2
      rcases hN_res with hgt | hge
      · exact lt_of_lt_of_le hgt (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · have hN_res := (hstep_neg hneg.le N).2
      rcases hN_res with hlt | hle
      · exact lt_of_lt_of_le (by linarith : v0SinDev8 < -s_c ((ψ.toEquiv)^[N] z)) (neg_le_abs _)
      · exact lt_of_lt_of_le (by linarith : v0SinDev8 < -s_c ((ψ.toEquiv)^[N] z)) (neg_le_abs _)
  -- Verify post-slide neck/slab separation and `b_A / b_B` clearance!
  refine ⟨φ_ang, hφ_norms, hφ_fix_thick, hφ_fix_ball2, ?_, ?_⟩
  · -- `φ_ang (v0Scale1 δ z) ∉ v0ModelNeckAndSlab` for all `z ∈ v0ModelNeckAndSlab`:
    intro z hz hmem
    set z' := v0Scale1 δ z
    by_cases hg0 : g z' = 0
    · have hfix : φ_ang.toEquiv z' = z' := v0_diffeo_iterate_fix ψ N (hψ_fix_of_g0 z' hg0)
      rw [hfix] at hmem
      exact Set.disjoint_left.mp (v0Scale1_neckAndSlab_disjoint_self hδ0 (by linarith)) ⟨z, hz, rfl⟩ hmem
    · obtain ⟨_, _, _, hr2_hi, _, _⟩ := hg_supp_bounds z' hg0
      have hz'_snd_eq : ‖euc4SndCLM z‖ = ‖euc4SndCLM z'‖ := by
        dsimp only [z']; rw [v0Scale1_snd]
      have hr1_lt : ‖euc4FstCLM z'‖ < 63 / 64 := by
        rcases hz with ⟨u, hu, rfl⟩ | ⟨p, ⟨hp1, hp2⟩, rfl⟩
        · obtain ⟨_, hfst_n, hsnd_n, _, _, hball2⟩ := v0ModelExactNeck_fst_snd hu
          have hr2_ub : 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) ≤ 8081 / 8192 := by
            rw [← hsnd_n, hz'_snd_eq]; linarith
          have hs_gt : (495 / 1000 : ℝ) < |u.1 2| := by
            by_contra hle; push Not at hle
            linarith [v0_exactNeck_r2_gt_8081_of_abs_le hle]
          have hr1_eq : swarmR1 (u.1 2) = 63 / 64 :=
            swarmR1_eq_63_64 (by rw [← sq_abs]; nlinarith [abs_nonneg (u.1 2)])
          have hfst_sc : euc4FstCLM z' = (1 - δ) • euc4FstCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
            v0Scale1_fst_of_le2 δ (mem_ball_zero_iff.mp hball2).le
          rw [hfst_sc, norm_smul, Real.norm_of_nonneg (by linarith), hfst_n, hr1_eq]; nlinarith
        · have hz2 : ‖swarmModelMeridianB.framing p‖ ≤ 2 :=
            (mem_ball_zero_iff.mp (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)).le
          have hfst_sc : euc4FstCLM z' = (1 - δ) • euc4FstCLM (swarmModelMeridianB.framing p) :=
            v0Scale1_fst_of_le2 δ hz2
          rw [hfst_sc, norm_smul, Real.norm_of_nonneg (by linarith),
            SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp2]; nlinarith
      have hge := (v0ModelNeckAndSlab_norm_bounds hmem).1
      rw [(hφ_norms z').1] at hge
      linarith
  · -- `φ_ang (v0Scale1 δ z)` avoids BOTH `b_B` and `b_A` for all `z ∈ v0ModelNeckAndSlab`:
    intro z hz p
    set z' := v0Scale1 δ z
    have hnorm_eq := hφ_norms z'
    have hrho_eq : cliffRhoSq (φ_ang.toEquiv z') = cliffRhoSq z' := by
      unfold cliffRhoSq; rw [hnorm_eq.1, hnorm_eq.2]
    constructor
    · -- Disjoint from `b_B`:
      intro hEq
      have hrho_z' : cliffRhoSq z' = cliffR0 ^ 2 := by
        rw [← hrho_eq, hEq]; exact (v0_meridianB_attaching_bounds p).1
      have hr2_z' : ‖euc4SndCLM z'‖ ≤ 8081 / 8192 := by
        rw [← hnorm_eq.2, hEq]; exact (v0_meridianB_attaching_bounds p).2.1
      rcases hz with ⟨u, hu, rfl⟩ | ⟨q, ⟨hq1, hq2⟩, rfl⟩
      · obtain ⟨hfst_eq, hfst_n, hsnd_n, hr2_ge, _, hball2⟩ := v0ModelExactNeck_fst_snd hu
        have hz2 : ‖swarmBlendNeckShifted (1 / 16) (u.1, 0)‖ ≤ 2 := (mem_ball_zero_iff.mp hball2).le
        have hfst_sc : euc4FstCLM z' = (1 - δ) • euc4FstCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
          v0Scale1_fst_of_le2 δ hz2
        have hsnd_sc : euc4SndCLM z' = euc4SndCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
          v0Scale1_snd δ _
        have hr2_ub : 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) ≤ 8081 / 8192 := by
          rw [← hsnd_n, ← hsnd_sc]; exact hr2_z'
        have hs_gt : (495 / 1000 : ℝ) < |u.1 2| := by
          by_contra hle; push Not at hle; linarith [v0_exactNeck_r2_gt_8081_of_abs_le hle]
        have hr1_eq : swarmR1 (u.1 2) = 63 / 64 :=
          swarmR1_eq_63_64 (by rw [← sq_abs]; nlinarith [abs_nonneg (u.1 2)])
        have hz'_fst_n : ‖euc4FstCLM z'‖ = (1 - δ) * (63 / 64) := by
          rw [hfst_sc, norm_smul, Real.norm_of_nonneg (by linarith), hfst_n, hr1_eq]
        have hr2_ge' : (63 / 64 : ℝ) ≤ ‖euc4SndCLM z'‖ := by rw [hsnd_sc, hsnd_n]; exact hr2_ge
        have hr2_3d : ‖euc4SndCLM z'‖ ≤ 63 / 64 + 3 * δ := by
          unfold cliffRhoSq cliffR0 at hrho_z'
          rw [hz'_fst_n, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hrho_z'
          nlinarith only [hrho_z', hr2_ge', hr2_z', hδ0, hδ_4096]
        have hrot_cases :
            rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 =
              rotAngle2D (swarmShiftAngle (1 / 16)) torusBaseE0 ∨
            rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 =
              rotAngle2D (swarmShiftAngle (-(1 / 16))) torusBaseE0 := by
          rcases lt_abs.mp hs_gt with hpos | hneg
          · left
            rw [swarmThetaPreLong_eq_pos hpos.le]
            have hper : swarmShiftAngle (1 / 16 - 2 * Real.pi) = swarmShiftAngle (1 / 16) - 2 * Real.pi := by
              have h := swarmShiftAngle_add_two_pi (1 / 16 - 2 * Real.pi)
              rw [sub_add_cancel] at h; linarith
            rw [hper]
            ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
          · right; rw [swarmThetaPreLong_eq_neg (by linarith)]
        have hpos_sc : 0 < (1 - δ) * (63 / 64 : ℝ) := by linarith
        have hz'_fst_rot : euc4FstCLM z' =
            ((1 - δ) * (63 / 64 : ℝ)) • rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 := by
          rw [hfst_sc, hfst_eq, hr1_eq, smul_smul]
        have hr1s_z' : r1_safe z' = ‖euc4FstCLM z'‖ := hr1s_eq z' (by rw [hz'_fst_n]; linarith)
        have hunit_div : ∀ (w : Euc 2),
            inner ℝ (euc4FstCLM z') w / r1_safe z' =
              inner ℝ (rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0) w := fun w => by
          rw [hr1s_z', hz'_fst_n, hz'_fst_rot, inner_smul_left]
          simp only [conj_trivial]; exact mul_div_cancel_left₀ _ hpos_sc.ne'
        have hd16_lt : |swarmShiftAngle (1 / 16) - 1 / 16| ≤ 1 / 16 := by
          unfold swarmShiftAngle
          have h1 : 0 ≤ Real.sin (1 / 16) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.two_le_pi])
          have h2 : Real.sin (1 / 16) ≤ 1 / 16 := (Real.sin_lt (by norm_num)).le
          rw [abs_le]; constructor <;> linarith
        have hneg_dev : swarmShiftAngle (-(1 / 16)) - 1 / 16 = -(swarmShiftAngle (1 / 16) - 1 / 16) := by
          unfold swarmShiftAngle; rw [Real.sin_neg]; ring
        have huc_z' : (15 / 16 : ℝ) ≤ u_c z' := by
          dsimp only [u_c]; rw [hunit_div]
          rcases hrot_cases with hrot | hrot
          · rw [hrot, v0_inner_rotAngle2D_centerDir]
            have hc := Real.one_sub_sq_div_two_le_cos (x := swarmShiftAngle (1 / 16) - 1 / 16)
            have hsq : (swarmShiftAngle (1 / 16) - 1 / 16) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
              rw [← sq_abs]; nlinarith [hd16_lt, abs_nonneg (swarmShiftAngle (1 / 16) - 1 / 16)]
            linarith
          · rw [hrot, v0_inner_rotAngle2D_centerDir, hneg_dev, Real.cos_neg]
            have hc := Real.one_sub_sq_div_two_le_cos (x := swarmShiftAngle (1 / 16) - 1 / 16)
            have hsq : (swarmShiftAngle (1 / 16) - 1 / 16) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
              rw [← sq_abs]; nlinarith [hd16_lt, abs_nonneg (swarmShiftAngle (1 / 16) - 1 / 16)]
            linarith
        have hsc_z' : |s_c z'| = v0SinDev16 := by
          dsimp only [s_c]; rw [hunit_div]
          rcases hrot_cases with hrot | hrot
          · rw [hrot, v0_inner_rotAngle2D_centerPerp]; exact abs_of_pos hs16_pos
          · rw [hrot, v0_inner_rotAngle2D_centerPerp, hneg_dev, Real.sin_neg, abs_neg]
            exact abs_of_pos hs16_pos
        have hesc := hφ_escape z' (by rw [hz'_fst_n]; linarith) (by rw [hz'_fst_n]; linarith)
          (by linarith) (by linarith) huc_z' hsc_z'
        have hr1s_phi : r1_safe (φ_ang.toEquiv z') = ‖euc4FstCLM (φ_ang.toEquiv z')‖ :=
          hr1s_eq _ (by rw [hnorm_eq.1, hz'_fst_n]; linarith)
        have hle8 := v0_meridianB_attaching_sinDev_le p
        dsimp only [s_c] at hesc
        rw [hr1s_phi, hEq] at hesc
        linarith
      · -- Outer slab (`r₁ = 63/64`, `r₂ ≤ 63/64`): after `v0Scale1 δ`, `cliffRhoSq > cliffR0 ^ 2` strictly!
        have hz2 : ‖swarmModelMeridianB.framing q‖ ≤ 2 :=
          (mem_ball_zero_iff.mp (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩)).le
        have hz'_fst_n : ‖euc4FstCLM z'‖ = (1 - δ) * (63 / 64) := by
          rw [v0Scale1_fst_of_le2 δ hz2, norm_smul, Real.norm_of_nonneg (by linarith),
            SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm q hq2]
        have hz'_snd_le : ‖euc4SndCLM z'‖ ≤ 63 / 64 := by
          rw [v0Scale1_snd, v0ModelMeridianB_w1Zero_snd_norm q hq2]
          have hqle : ‖(q.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
          linarith
        unfold cliffRhoSq cliffR0 at hrho_z'
        rw [hz'_fst_n, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hrho_z'
        nlinarith only [hrho_z', hz'_snd_le, hδ0, hδ_512]
    · -- Disjoint from `b_A`: `‖euc4SndCLM‖ ≤ 1` on `v0ModelNeckAndSlab`, while `‖euc4SndCLM‖ > 1` on `b_A`!
      intro hEq
      have hgt1 := (v0_meridianA_attaching_bounds p).2
      rw [← hEq, hnorm_eq.2] at hgt1
      have hle1 : ‖euc4SndCLM z'‖ ≤ 1 := by
        dsimp only [z']; rw [v0Scale1_snd]
        rcases hz with ⟨u, hu, rfl⟩ | ⟨q, ⟨_, hq2⟩, rfl⟩
        · obtain ⟨_, _, hsnd_n, _, hr2_le, _⟩ := v0ModelExactNeck_fst_snd hu
          rw [hsnd_n]; exact hr2_le
        · rw [v0ModelMeridianB_w1Zero_snd_norm q hq2]
          have hqle : ‖(q.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
          linarith only [hqle]
      linarith only [hgt1, hle1]

end TinyBdySlideDiffeo

#print axioms v0_meridianB_attaching_bounds
#print axioms v0_meridianA_attaching_bounds
#print axioms v0_cliffRhoSq_swarmParTorusMap
#print axioms v0_exists_parTorus_corridor_cliffRhoSq_gt
#print axioms v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne
#print axioms v0_exists_tinyBdySlide_diffeo

end Poincare4DModern.Core
