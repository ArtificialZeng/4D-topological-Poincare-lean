import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_04_PuncturedAssembler4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05A_CanonicalInv24D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S1_02_OutwardSpliceV54D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2_02_Stage1AndCapBExactClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02D_OutwardCapB4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 Sub2 — Module 05A: Unconditional `ExtraFull` Outward Caps (`CanonicalInv2`-Aligned)
(`BKKPR15_16Stage4_SwarmP1AF3_S2_05A_ExtraFullOutwardCaps4D`)

Unconditionally supplies the outward-repaired A/B cap package directly from closed Frontier #2
(`SwarmP1AStage3ExtraFull`), aligned definitionally with the sole authoritative
`SwarmP1AExtraCanonicalInv2` (`SwarmP1AExtra_05A_CanonicalInv24D`) and its 6-step native scale
ladder (`extra05_r1PreSlabRadius` .. `extra05_topCapRadius`):

1. **`F3S2ExtraFullOutwardCaps`** (composition over `F3S2CleanOutwardCaps` + `SwarmP1AExtraValidCapB`):
   - `capB k := Qv.capSmooth k (extra05_capBIdx Qv k)` verbatim (`rfl`!), unconditionally valid
     at `extra05_r1CapRadius η_fill` (`SwarmP1AExtraValidCapB`), open-disjoint from own body on
     `{‖p.1‖ ≤ 1/2}` via `hFull.capSmooth_inner_disj_own_body` and on `{1/2 ≤ ‖p.1‖ < 1}` via
     `swarmModelMeridianB_cliffRhoSq_gt`;
   - `capA k` constructed via `swarmP1AF3_S1_rebend_capA_outward_v5` preserving the exact inner
     framing formula `extMap z = orig.extMap (spOutA_flipW1_4D (spOutA_thinCl z))` on
     `{‖euc4FstCLM z‖ < 11/16}`, outer-collar disjoint from own `capB`, all foreign caps, foreign
     bodies, punctures, Whitney cores, outer collars, and fixed exact contraction necks & slabs;
   - `carrierUnion_closed`: closed global union of all outward A/B cap framings, placed into
     `Z_extra` BEFORE Stage-1 `S1`.
2. **`f3s2_extraFull_outwardCaps_uncond`**: unconditional constructor from `SwarmP1AStage3ExtraFull`.
3. **`f3s2_outCapA_parSubCap_inner_eq_orig`**: exact inner parallel-subcap core identity
   `o ↦ -(3/4) * o` on `{‖u‖ ≤ 1/2}`, transferring all native offset fillings without shrinking `ε`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ExtraFullOutwardCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Strengthened clean outward cap package built unconditionally from `SwarmP1AStage3ExtraFull`:
bundles `clean : F3S2CleanOutwardCaps Qv hLift` and `validB : SwarmP1AExtraValidCapB` with exact
`capB k = Qv.capSmooth k B`, exact inner framing formula for `capA k` on `{‖u‖ < 11/16}`, outer
splice parameters `epsA`, `deltaInjA`, control-diameter bounds at `extra05_r1CapRadius η_fill`,
and closedness of `clean.carrierUnion`. -/
structure F3S2ExtraFullOutwardCapsGen
    {η : ControlRadius} (η_cap : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) where
  clean : F3S2CleanOutwardCaps Qv hLift
  validB : SwarmP1AExtraValidCapB Qv hLift η_cap clean.capB
  capB_eq_orig : ∀ k : Qv.Q.S.κ, clean.capB k = Qv.capSmooth k (extra05_capBIdx Qv k)
  epsA : Qv.Q.S.κ → ℝ
  deltaInjA : Qv.Q.S.κ → ℝ
  epsA_pos : ∀ k, 0 < epsA k
  epsA_le : ∀ k, epsA k ≤ 1 / 256
  deltaInjA_pos : ∀ k, 0 < deltaInjA k
  deltaInjA_le : ∀ k, deltaInjA k ≤ 1 / 4
  capA_inner_extMap_eq : ∀ k (z : Euc4), ‖euc4FstCLM z‖ < 11 / 16 →
    (clean.capA k).disc.extMap z =
      (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.extMap (spOutA_flipW1_4D (spOutA_thinCl z))
  capA_outer_framing_eq : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (clean.capA k).disc.framing p =
      (Qv.Q.cornerChart k).chart.scaledEmbed (spOutA_ext (epsA k) (handleToEuc4 (spOutA_qThin p)))
  capA_outer_injOn : ∀ k, Set.InjOn (clean.capA k).disc.framing
    {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ deltaInjA k}
  capA_small : ∀ k,
    HasControlDiameter r η_cap (Set.range (clean.capA k).disc.framing)
  capB_small : ∀ k,
    HasControlDiameter r η_cap (Set.range (clean.capB k).disc.framing)
  capA_outer_disj_ownCapB : ∀ k,
    Disjoint ((clean.capA k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
      (Set.range (clean.capB k).disc.framing)
  capA_outer_disj_foreignCaps : ∀ k l, k ≠ l →
    Disjoint ((clean.capA k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
      (Set.range (Qv.capSmooth l (extra05_capAIdx Qv l)).disc.framing ∪
        Set.range (Qv.capSmooth l (extra05_capBIdx Qv l)).disc.framing)
  capA_outer_mem_imgBall : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (clean.capA k).disc.framing p ∈ (Qv.Q.cornerChart k).chart.imgBall
  carrierUnion_closed : IsClosed clean.carrierUnion

abbrev F3S2ExtraFullOutwardCaps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) : Type :=
  F3S2ExtraFullOutwardCapsGen (extra05_r1CapRadius η_fill) Qv hLift

lemma f3s2_pieceTwoRound_le_chain2_r1Cap (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (extra05_r1CapRadius η_fill) 2 (by omega) t := by
  have h1 : stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05_r1WhitRadius η_fill t :=
    (extra05_pieceTwoRound_le_chain3_r1SlabClear η_fill t).trans
      ((extra05_r1PreSlab_le_r1SlabClear η_fill t).trans (extra05_r1SlabClear_le_r1Whit η_fill t))
  refine h1.trans ?_
  have h1lip : ∀ x y : HalfLine,
      |extra05_r1CapRadius η_fill x - extra05_r1CapRadius η_fill y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  unfold extra05_r1WhitRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ h1lip,
    chainControlRadius_eq_div_of_one_lipschitz _ h1lip]
  have hpos : 0 < extra05_r1CapRadius η_fill t := (extra05_r1CapRadius η_fill).pos t
  norm_num; linarith

private lemma f3s2_ball2_sub_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    (Qv.Q.cornerChart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2 ⊆
      (Qv.Q.cornerChart k).chart.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
    ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz), rfl⟩

private lemma f3s2_exactContractionNeck_sub_body_union_punc
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) ⊆
      (Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing := by
  rintro _ ⟨u, hu, rfl⟩
  rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
  · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hB, rfl⟩
  · right; exact ⟨p, by rw [hLift.puncture_framing_eq k p, hp]⟩

private lemma f3s2_exactNeckAndSlab_sub_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
  rintro _ (⟨u, hu, rfl⟩ | ⟨_, ⟨q, _, rfl⟩, rfl⟩)
  · refine f3s2_ball2_sub_imgBall Qv k ⟨_, ?_, rfl⟩
    rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
    · exact swarmModelStage_thickening_subset_ball2 hB
    · rw [← hp, ← swarmModelPuncture.extMap_eq p]; exact swarmModelPunctureExt_mem_ball2 (handleToEuc4 p)
  · exact f3s2_ball2_sub_imgBall Qv k ⟨_, swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩, rfl⟩

private lemma f3s2_exactNeckAndSlab_isCompact
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hEmbed_cont : ContinuousOn (Qv.Q.cornerChart k).chart.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four).smooth_on.continuousOn
  have hNeck_cpt : IsCompact swarmContractionNeck :=
    (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
      continuous_const).isCompact
  have hNeckImg : IsCompact
      ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0))) ''
        swarmContractionNeck) := by
    have hBlend : Continuous (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
      (contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)
    refine hNeck_cpt.image_of_continuousOn (hEmbed_cont.comp hBlend.continuousOn fun u hu => ?_)
    rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
    · exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelStage_thickening_subset_ball2 hB)
    · rw [← hp, ← swarmModelPuncture.extMap_eq p]
      exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelPunctureExt_mem_ball2 (handleToEuc4 p))
  have hSlabImg : IsCompact
      ((Qv.Q.cornerChart k).chart.scaledEmbed ''
        (swarmModelMeridianB.framing ''
          {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) := by
    have hcl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)
    refine (hcl.isCompact.image swarmModelMeridianB.framing.continuous).image_of_continuousOn
      (hEmbed_cont.mono ?_)
    rintro _ ⟨p, _, rfl⟩
    exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)
  exact hNeckImg.union hSlabImg

private lemma f3s2_bodyPosZ3_sub_body
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) (k : Qv.Q.S.κ) :
    (Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3 ⊆
      (Qv.Q.transverseSurface k).body.thickening := by
  rintro _ ⟨z, hz, rfl⟩
  rw [hLift.body_thickening_eq k]; exact ⟨z, hz.1, rfl⟩

private lemma f3s2_bodyPosZ3_sub_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    (Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3 ⊆
      (Qv.Q.cornerChart k).chart.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  exact f3s2_ball2_sub_imgBall Qv k ⟨z, swarmModelStage_thickening_subset_ball2 hz.1, rfl⟩

private lemma f3s2_origCapB_open_disj_own_body
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) (k : Qv.Q.S.κ) :
    Disjoint
      ((Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing ''
        {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening := by
  rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hD
  by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
  · exact Set.disjoint_left.mp (hFull.capSmooth_inner_disj_own_body k (extra05_capBIdx Qv k))
      ⟨p, hp, rfl⟩ hD
  · push Not at hp
    rw [hLift.body_thickening_eq k] at hD; rcases hD with ⟨w, hwD, hwEq⟩
    have hfr : (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
      (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k (extra05_capBIdx Qv k))) p).trans
        (Qv.capB_matches_model_collar k p hp.le)
    rw [hfr] at hwEq
    have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
    have hEq := hInj4 (Metric.ball_subset_closedBall (SwarmV5Geom.swarmModelMeridianB_subset_ball4 p))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelStage_thickening_subset_ball2 hwD))) hwEq.symm
    have hgt := SwarmV5Geom.swarmModelMeridianB_cliffRhoSq_gt hpOpen
    have hle := SwarmV5Geom.swarmModelStage_thickening_cliffRhoSq_le hwD
    rw [hEq] at hgt; linarith

private lemma f3s2_capA_small_r1Cap
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (k : Qv.Q.S.κ)
    {S : Set M}
    (hS_sub : S ⊆ Set.range (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing ∪
      (Qv.Q.cornerChart k).chart.imgBall)
    (hA_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p)) :
    HasControlDiameter r (extra05_r1CapRadius η_fill) S := by
  have hη_le := f3s2_pieceTwoRound_le_chain2_r1Cap η_fill
  have hCap_sm : HasControlDiameter r (chainControlRadius (extra05_r1CapRadius η_fill) 2 (by omega))
      (Set.range (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing) :=
    hasControlDiameter_mono_radius hη_le
      ((Qv.Q.transverse_small k).mono (Qv.swarm_cap_range_sub_carrier k (extra05_capAIdx Qv k)))
  have hImg_sm : HasControlDiameter r (chainControlRadius (extra05_r1CapRadius η_fill) 2 (by omega))
      (Qv.Q.cornerChart k).chart.imgBall :=
    hasControlDiameter_mono_radius hη_le (Qv.Q.cornerChart k).imgBall_small
  let u0 : Euc 2 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hu0 : ‖u0‖ = 1 / 2 := by
    have hsq : ‖u0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u0]
    nlinarith [norm_nonneg u0]
  let p0 : StandardHandle :=
    (⟨u0, mem_closedBall_zero_iff.mpr (by rw [hu0]; norm_num)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hmeet : (Set.range (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing ∩
      (Qv.Q.cornerChart k).chart.imgBall).Nonempty := by
    refine ⟨(Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing p0, ⟨p0, rfl⟩, ?_⟩
    rw [hA_collar p0 (by change (1 / 2 : ℝ) ≤ ‖u0‖; rw [hu0])]
    exact f3s2_ball2_sub_imgBall Qv k ⟨_, swarmModelMeridianA_framing_subset_ball2 ⟨p0, rfl⟩, rfl⟩
  exact (swarmV5BaseR3_hasControlDiameter_union_two hCap_sm hImg_sm hmeet).mono hS_sub

/-- **UNCONDITIONAL Clean Outward A/B Caps under `SwarmP1AStage3ExtraFull` (`f3s2_extraFull_outwardCaps_uncond`)**:
Sets `capB k := Qv.capSmooth k B` verbatim (`SwarmP1AExtraValidCapB` at `extra05_r1CapRadius`) and
constructs `capA k` via `swarmP1AF3_S1_rebend_capA_outward_v5` preserving the exact inner framing
formula on `{‖u‖ < 11/16}`, with closed global `clean.carrierUnion`. -/
theorem f3s2_extraFull_outwardCaps_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    Nonempty (F3S2ExtraFullOutwardCaps Qv hLift) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hEx := hFull.toV6AttackExtra
  have hPunc_sub_img (l : Qv.Q.S.κ) :
      Set.range (Qv.Q.torusPuncture l).framing ⊆ (Qv.Q.cornerChart l).chart.imgBall := by
    rintro _ ⟨p, rfl⟩
    rw [hLift.puncture_framing_eq l p]
    exact f3s2_ball2_sub_imgBall Qv l
      ⟨_, by rw [← swarmModelPuncture.extMap_eq p]; exact swarmModelPunctureExt_mem_ball2 (handleToEuc4 p), rfl⟩
  let Z_12 (k : Qv.Q.S.κ) : Set M :=
    (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (Qv.Q.transverseSurface l.1).body.thickening) ∪
    (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.torusPuncture l.1).framing) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
    (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l.1) ∪
    (⋃ l : {l : Qv.Q.S.κ // l ≠ k},
      Set.range (Qv.capSmooth l.1 (extra05_capAIdx Qv l.1)).disc.framing ∪
      Set.range (Qv.capSmooth l.1 (extra05_capBIdx Qv l.1)).disc.framing) ∪
    ((Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
  have hZ12_cl (k : Qv.Q.S.κ) : IsClosed (Z_12 k) := by
    have h1 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (Qv.Q.transverseSurface l.1).body.thickening) :=
      ((Qv.Q.transverse_lf.subset fun l =>
          (fun _ hx => Or.inl (Or.inl hx) : (Qv.Q.transverseSurface l).body.thickening ⊆
            (Qv.Q.transverseSurface l).carrier)).comp_injective Subtype.val_injective).isClosed_iUnion
        fun l => (Qv.Q.transverseSurface l.1).body.isCompact_thickening.isClosed
    have h2 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.torusPuncture l.1).framing) :=
      ((hFull.cornerChart_lf.subset hPunc_sub_img).comp_injective Subtype.val_injective).isClosed_iUnion
        fun l => (isCompact_range (Qv.Q.torusPuncture l.1).framing.continuous).isClosed
    have h3 : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) :=
      (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).isClosed_iUnion
        fun l => (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed
    have h4 : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
      Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
    have h5 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l.1) :=
      ((hFull.cornerChart_lf.subset (f3s2_exactNeckAndSlab_sub_imgBall Qv)).comp_injective
        Subtype.val_injective).isClosed_iUnion fun l => (f3s2_exactNeckAndSlab_isCompact Qv l.1).isClosed
    have h6 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k},
        Set.range (Qv.capSmooth l.1 (extra05_capAIdx Qv l.1)).disc.framing ∪
        Set.range (Qv.capSmooth l.1 (extra05_capBIdx Qv l.1)).disc.framing) :=
      ((Qv.Q.transverse_lf.subset fun l =>
        union_subset (Qv.swarm_cap_range_sub_carrier l (extra05_capAIdx Qv l))
          (Qv.swarm_cap_range_sub_carrier l (extra05_capBIdx Qv l))).comp_injective
        Subtype.val_injective).isClosed_iUnion fun l =>
          ((isCompact_range (Qv.capSmooth l.1 (extra05_capAIdx Qv l.1)).disc.framing.continuous).union
            (isCompact_range (Qv.capSmooth l.1 (extra05_capBIdx Qv l.1)).disc.framing.continuous)).isClosed
    have h7 : IsClosed ((Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing ''
        {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2}) :=
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
        (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing.continuous).isClosed
    exact (((((h1.union h2).union h3).union h4).union h5).union h6).union h7
  have hBodyPos_disj_ownWhit (k : Qv.Q.S.κ) :
      Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3)
        (Set.range (Qv.Q.S.whitney k).core) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hW
    have hcar : (Qv.Q.cornerChart k).chart.scaledEmbed z ∈ Qv.swarmClosedTorusCarrier k :=
      Or.inl (f3s2_bodyPosZ3_sub_body Qv hLift k ⟨z, hz, rfl⟩)
    obtain ⟨w, ⟨hwQ, hw4⟩, hwEq⟩ := Qv.body_own_whitney_model k ⟨hW, hcar⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelStage_thickening_subset_ball2 hz.1))
    have hzw := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le hz4 hw4 hwEq.symm
    have hw3 : w 3 = 0 := hwQ.2.2.2
    linarith [hz.2, show z 3 = 0 by rw [hzw, hw3]]
  have hZ12_body (k : Qv.Q.S.κ) :
      Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3) (Z_12 k) := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact disjoint_iUnion_right.mpr fun l =>
        (Qv.Q.body_pw l.2.symm).mono_left (f3s2_bodyPosZ3_sub_body Qv hLift k)
    · exact disjoint_iUnion_right.mpr fun l =>
        ((Qv.torusPuncture_foreign_clear l.1 k l.2).mono_right subset_union_left).symm.mono_left
          (f3s2_bodyPosZ3_sub_body Qv hLift k)
    · refine disjoint_iUnion_right.mpr fun l => ?_
      by_cases hlk : l = k
      · subst hlk; exact hBodyPos_disj_ownWhit l
      · exact (Qv.body_foreign_whitney_clear k l (Ne.symm hlk)).mono_left (f3s2_bodyPosZ3_sub_body Qv hLift k)
    · exact disjoint_iUnion_right.mpr fun l =>
        ((Qv.Q.transverse_full_collar_clear k l).mono_left fun _ hx => Or.inl (Or.inl hx)).mono_left
          (f3s2_bodyPosZ3_sub_body Qv hLift k)
    · exact disjoint_iUnion_right.mpr fun l =>
        (hFull.cornerChart_imgBall_pairwise_disjoint l.2.symm).mono
          (f3s2_bodyPosZ3_sub_imgBall Qv k) (f3s2_exactNeckAndSlab_sub_imgBall Qv l.1)
    · exact disjoint_iUnion_right.mpr fun l =>
        Disjoint.union_right
          ((Qv.cap_foreign_body_clear l.1 k l.2 (extra05_capAIdx Qv l.1)).symm.mono
            (f3s2_bodyPosZ3_sub_body Qv hLift k) (by rw [Qv.capSmooth_eq]))
          ((Qv.cap_foreign_body_clear l.1 k l.2 (extra05_capBIdx Qv l.1)).symm.mono
            (f3s2_bodyPosZ3_sub_body Qv hLift k) (by rw [Qv.capSmooth_eq]))
    · exact (hFull.capSmooth_inner_disj_own_body k (extra05_capBIdx Qv k)).symm.mono_left
        (f3s2_bodyPosZ3_sub_body Qv hLift k)
  have hColA_sub_img (k : Qv.Q.S.κ) :
      (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆
        (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hFull.capSmoothA_matches_model_collar k p hp]
    exact f3s2_ball2_sub_imgBall Qv k ⟨_, swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩, rfl⟩
  have hZ12_col (k : Qv.Q.S.κ) :
      Disjoint
        ((Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
        (Z_12 k) := by
    have hsub_rng :
        (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆
          Set.range (preparedCapFraming (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)) := by
      rw [← Qv.capSmooth_eq k (extra05_capAIdx Qv k)]; exact Set.image_subset_range _ _
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact disjoint_iUnion_right.mpr fun l =>
        (Qv.cap_foreign_body_clear k l.1 l.2.symm (extra05_capAIdx Qv k)).mono_left hsub_rng
    · exact disjoint_iUnion_right.mpr fun l =>
        (Qv.cap_puncture_clear k l.1 (extra05_capAIdx Qv k)).mono_left hsub_rng
    · exact disjoint_iUnion_right.mpr fun l =>
        (Qv.Q.final_cap_whitney_clear k (extra05_capAIdx Qv k)).mono hsub_rng
          (Set.subset_iUnion (fun m => Set.range (Qv.Q.S.whitney m).core) l)
    · exact disjoint_iUnion_right.mpr fun l =>
        (Qv.Q.transverse_full_collar_clear k l).mono_left
          ((Set.image_subset_range _ _).trans (Qv.swarm_cap_range_sub_carrier k (extra05_capAIdx Qv k)))
    · exact disjoint_iUnion_right.mpr fun l =>
        (hFull.cornerChart_imgBall_pairwise_disjoint l.2.symm).mono
          (hColA_sub_img k) (f3s2_exactNeckAndSlab_sub_imgBall Qv l.1)
    · refine disjoint_iUnion_right.mpr fun l => ?_
      refine Disjoint.union_right ?_ ?_
      · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hqEq⟩
        rw [hFull.capSmoothA_matches_model_collar k p hp] at hqEq
        exact hFull.cap_outer_meridian_disj l.1 k false false q
          (Or.inl (fun h => l.2 (congrArg Prod.fst h)))
          ⟨swarmModelMeridianA.framing p, ⟨p, hp, rfl⟩, hqEq.symm⟩
      · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hqEq⟩
        rw [hFull.capSmoothA_matches_model_collar k p hp] at hqEq
        exact hFull.cap_outer_meridian_disj l.1 k true false q
          (Or.inl (fun h => l.2 (congrArg Prod.fst h)))
          ⟨swarmModelMeridianA.framing p, ⟨p, hp, rfl⟩, hqEq.symm⟩
    · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, _, hqEq⟩
      rw [hFull.capSmoothA_matches_model_collar k p hp] at hqEq
      exact hFull.cap_outer_meridian_disj k k true false q
        (Or.inl (fun h => Bool.noConfusion (congrArg Prod.snd h)))
        ⟨swarmModelMeridianA.framing p, ⟨p, hp, rfl⟩, hqEq.symm⟩
  have hBuildA (k : Qv.Q.S.κ) :=
    swarmP1AF3_S1_rebend_capA_outward_v5 Qv hLift k (Qv.capSmooth k (extra05_capAIdx Qv k))
      (hFull.capSmoothA_matches_model_collar k) (hZ12_cl k) isClosed_empty
      (hZ12_body k) (hZ12_col k) (disjoint_empty _) (disjoint_empty _)
  choose outA epsA deltaA heps0 heps256 hdel0 hdel4 hA_in hA_out hA_core hA_inj hA_ball2
    hA_disj12 _ hA_out_punc hA_out_body hA_out_exact using hBuildA
  have hA_in_orig (k : Qv.Q.S.κ) (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
      ∃ q : StandardHandle, ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧
        (outA k).disc.framing p = (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing q := by
    have hfst : euc4FstCLM (handleToEuc4 p) = (p.1 : Euc 2) := by
      simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hlt : ‖euc4FstCLM (handleToEuc4 p)‖ < 11 / 16 := by rw [hfst]; linarith
    let q : StandardHandle :=
      (p.1, ⟨spOutA_flipW1 (spOutA_lambda ‖(p.1 : Euc 2)‖ • (p.2 : Euc 2)), by
        rw [mem_closedBall_zero_iff, spOutA_flipW1_norm, norm_smul,
          Real.norm_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3 / 4) (spOutA_lambda_bounds _).1)]
        nlinarith [(spOutA_lambda_bounds ‖(p.1 : Euc 2)‖).2, mem_closedBall_zero_iff.mp p.2.2,
          norm_nonneg (p.2 : Euc 2)]⟩)
    refine ⟨q, hp, ?_⟩
    rw [← (outA k).disc.extMap_eq p, hA_in k (handleToEuc4 p) hlt, spOutA_thinCl_handle p,
      ← (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.extMap_eq q]
    exact congrArg (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.extMap
      (by simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, q, euc4FstCLM, euc4SndCLM,
        euc4ToEuc2Prod_euc2ProdToEuc4])
  have hA_range_sub (k : Qv.Q.S.κ) :
      Set.range (outA k).disc.framing ⊆
        Set.range (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing ∪
          (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · obtain ⟨q, _, hq⟩ := hA_in_orig k p hp; exact Or.inl ⟨q, hq.symm⟩
    · exact Or.inr (f3s2_ball2_sub_imgBall Qv k (hA_ball2 k p (not_le.mp hp).le))
  have hA_open_body (k : Qv.Q.S.κ) :
      Disjoint ((outA k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Qv.Q.transverseSurface k).body.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hB
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · obtain ⟨q, hq, hEq⟩ := hA_in_orig k p hp
      rw [hEq] at hB
      exact Set.disjoint_left.mp (hFull.capSmooth_inner_disj_own_body k (extra05_capAIdx Qv k)) ⟨q, hq, rfl⟩ hB
    · exact Set.disjoint_left.mp (hA_out_body k) ⟨p, ⟨(not_le.mp hp).le, hpOpen⟩, rfl⟩ hB
  have hB_open_body (k : Qv.Q.S.κ) := f3s2_origCapB_open_disj_own_body hFull k
  have hA_disj_Z12_part (k : Qv.Q.S.κ) {S : Set M} (hSZ : S ⊆ Z_12 k)
      (hOrig : Disjoint (Set.range (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing) S) :
      Disjoint (Set.range (outA k).disc.framing) S := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hxS
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · obtain ⟨q, _, hEq⟩ := hA_in_orig k p hp
      rw [hEq] at hxS; exact Set.disjoint_left.mp hOrig ⟨q, rfl⟩ hxS
    · exact Set.disjoint_left.mp (hA_disj12 k) ⟨p, (not_le.mp hp).le, rfl⟩ (Or.inr (hSZ hxS))
  have hA_disj_punc (k l : Qv.Q.S.κ) :
      Disjoint (Set.range (outA k).disc.framing) (Set.range (Qv.Q.torusPuncture l).framing) := by
    by_cases hlk : l = k
    · subst hlk; rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hP
      by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
      · obtain ⟨q, _, hEq⟩ := hA_in_orig l p hp
        rw [hEq, Qv.capSmooth_eq] at hP
        exact Set.disjoint_left.mp (Qv.cap_puncture_clear l l (extra05_capAIdx Qv l)) ⟨q, rfl⟩ hP
      · exact Set.disjoint_left.mp (hA_out_punc l) ⟨p, (not_le.mp hp).le, rfl⟩ hP
    · refine hA_disj_Z12_part k
        ((Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
          Set.range (Qv.Q.torusPuncture m.1).framing) ⟨l, hlk⟩).trans
          (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
        (by rw [Qv.capSmooth_eq]; exact Qv.cap_puncture_clear k l (extra05_capAIdx Qv k))
  have hA_outer_disj_ownCapB (k : Qv.Q.S.κ) :
      Disjoint ((outA k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
        (Set.range (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hqEq⟩
    by_cases hq : ‖(q.1 : Euc 2)‖ ≤ 1 / 2
    · exact Set.disjoint_left.mp (hA_disj12 k) ⟨p, hp, rfl⟩
        (Or.inr (Or.inr ⟨q, hq, hqEq⟩))
    · have hqge : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := (not_le.mp hq).le
      have hfrB := (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k (extra05_capBIdx Qv k))) q).trans
        (Qv.capB_matches_model_collar k q hqge)
      rw [hA_out k p hp, hfrB] at hqEq
      have he1 : epsA k ≤ 1 / 128 := by linarith [heps256 k]
      have hp4 : spOutA_ext (epsA k) (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (spOutA_ext_mem_ball2 (heps0 k) he1 (spOutA_qThin p)))
      have hq4 : swarmModelMeridianB.framing q ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (SwarmV5Geom.swarmModelMeridianB_subset_ball4 q)
      have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
      have hzeq := hInj4 hq4 hp4 hqEq
      have hlt := swarmModelMeridianB_snd_norm_lt_one q
      have hβ : |((spOutA_qThin p).2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((spOutA_qThin p).2 : Euc 2) 1).trans
          (mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hgt : 1 < ‖euc4SndCLM (spOutA_ext (epsA k) (handleToEuc4 (spOutA_qThin p)))‖ := by
        rw [(spOutA_ext_norms (heps0 k) he1 (spOutA_qThin p)).2]
        exact (spOutA_R1_R2_pos (heps0 k) he1 (norm_nonneg _)
          (mem_closedBall_zero_iff.mp (spOutA_qThin p).1.2) hβ).2.1
      rw [hzeq] at hlt
      change ‖euc4SndCLM (spOutA_ext (epsA k) (handleToEuc4 (spOutA_qThin p)))‖ < 1 at hlt
      linarith
  let clean : F3S2CleanOutwardCaps Qv hLift := {
    capA := outA
    capB := fun k => Qv.capSmooth k (extra05_capBIdx Qv k)
    capA_inner_core_eq := fun k u hu => hA_core k u (by linarith)
    capB_inner_core_eq := fun _ _ _ => rfl
    capB_outer_eq := fun k p hp =>
      (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k (extra05_capBIdx Qv k))) p).trans
        (Qv.capB_matches_model_collar k p hp)
    capA_range_sub := hA_range_sub
    capB_range_sub := fun _ => subset_union_left
    capA_open_disj_own_body := hA_open_body
    capB_open_disj_own_body := hB_open_body
    capA_open_disj_own_par := fun k sgn α ρ hα hρ0 hρ =>
      (Disjoint.union_right (hA_open_body k)
        ((hA_disj_punc k k).mono_left (Set.image_subset_range _ _))).mono_right
        (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).subset_body_union_puncture
    capB_open_disj_own_par := fun k sgn α ρ hα hρ0 hρ =>
      (Disjoint.union_right (hB_open_body k)
        ((show Disjoint (Set.range (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing)
            (Set.range (Qv.Q.torusPuncture k).framing) by
            rw [Qv.capSmooth_eq]; exact Qv.cap_puncture_clear k k (extra05_capBIdx Qv k)).mono_left
          (Set.image_subset_range _ _))).mono_right
        (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).subset_body_union_puncture
    capA_disj_foreign_body := fun k l hkl =>
      hA_disj_Z12_part k
        ((Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
          (Qv.Q.transverseSurface m.1).body.thickening) ⟨l, hkl.symm⟩).trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
        (by rw [Qv.capSmooth_eq]; exact Qv.cap_foreign_body_clear k l hkl (extra05_capAIdx Qv k))
    capB_disj_foreign_body := fun k l hkl => by
      rw [Qv.capSmooth_eq]; exact Qv.cap_foreign_body_clear k l hkl (extra05_capBIdx Qv k)
    capA_disj_punc := hA_disj_punc
    capB_disj_punc := fun k l => by
      rw [Qv.capSmooth_eq]; exact Qv.cap_puncture_clear k l (extra05_capBIdx Qv k)
    capA_disj_whitney := fun k l =>
      hA_disj_Z12_part k
        ((Set.subset_iUnion (fun m => Set.range (Qv.Q.S.whitney m).core) l).trans
          (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left)))))
        (by rw [Qv.capSmooth_eq]; exact (Qv.Q.final_cap_whitney_clear k (extra05_capAIdx Qv k)).mono_right
              (Set.subset_iUnion (fun m => Set.range (Qv.Q.S.whitney m).core) l))
    capB_disj_whitney := fun k l => by
      rw [Qv.capSmooth_eq]
      exact (Qv.Q.final_cap_whitney_clear k (extra05_capBIdx Qv k)).mono_right
        (Set.subset_iUnion (fun m => Set.range (Qv.Q.S.whitney m).core) l)
    capA_disj_collar := fun k l =>
      hA_disj_Z12_part k
        ((Set.subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) l).trans
          (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
        ((Qv.Q.transverse_full_collar_clear k l).mono_left (Qv.swarm_cap_range_sub_carrier k (extra05_capAIdx Qv k)))
    capB_disj_collar := fun k l =>
      (Qv.Q.transverse_full_collar_clear k l).mono_left (Qv.swarm_cap_range_sub_carrier k (extra05_capBIdx Qv k))
    capA_open_disj_exactNeckAndSlab := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hExNS
      by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
      · obtain ⟨q, hq, hEq⟩ := hA_in_orig k p hp
        rw [hEq] at hExNS
        rcases hExNS with hNeck | hSlab
        · have hsub := f3s2_exactContractionNeck_sub_body_union_punc Qv hLift l hNeck
          rcases hsub with hB | hP
          · by_cases hkl : k = l
            · subst hkl
              exact Set.disjoint_left.mp (hFull.capSmooth_inner_disj_own_body k (extra05_capAIdx Qv k)) ⟨q, hq, rfl⟩ hB
            · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k l hkl (extra05_capAIdx Qv k))
                (by rw [← Qv.capSmooth_eq]; exact ⟨q, rfl⟩) hB
          · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k l (extra05_capAIdx Qv k))
              (by rw [← Qv.capSmooth_eq]; exact ⟨q, rfl⟩) hP
        · exact Set.disjoint_left.mp (hEx.capA_disj_capBOuterSlab k l) ⟨q, rfl⟩ hSlab
      · by_cases hlk : l = k
        · subst hlk
          exact Set.disjoint_left.mp (hA_out_exact l) ⟨p, ⟨(not_le.mp hp).le, hpOpen⟩, rfl⟩ hExNS
        · exact Set.disjoint_left.mp (hA_disj12 k) ⟨p, (not_le.mp hp).le, rfl⟩
            (Or.inr (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, hExNS⟩)))))
    capB_parSubCap_disj_exactNeckAndSlab := fun k l sgn α ρ hα0 hα200 hρ0 hρ8 =>
      swarmP1AF3R2_parSubCapB_disj_exactNeckAndSlab Qv hLift hEx l k sgn hα0 hα200 hρ0 hρ8 (hB_open_body k)
  }
  have hCarClosed : IsClosed clean.carrierUnion := by
    have hLF : LocallyFinite (fun k =>
        Set.range (clean.capA k).disc.framing ∪ Set.range (clean.capB k).disc.framing) := by
      intro x
      obtain ⟨U1, hU1, hF1⟩ := Qv.Q.transverse_lf x
      obtain ⟨U2, hU2, hF2⟩ := hFull.cornerChart_lf x
      refine ⟨U1 ∩ U2, inter_mem hU1 hU2, (hF1.union hF2).subset fun k ⟨y, hy, hy1, hy2⟩ => ?_⟩
      rcases hy with hyA | hyB
      · rcases hA_range_sub k hyA with hyOrig | hyImg
        · exact Or.inl ⟨y, Qv.swarm_cap_range_sub_carrier k (extra05_capAIdx Qv k) hyOrig, hy1⟩
        · exact Or.inr ⟨y, hyImg, hy2⟩
      · exact Or.inl ⟨y, Qv.swarm_cap_range_sub_carrier k (extra05_capBIdx Qv k) hyB, hy1⟩
    exact hLF.isClosed_iUnion fun k =>
      ((isCompact_range (clean.capA k).disc.framing.continuous).union
        (isCompact_range (clean.capB k).disc.framing.continuous)).isClosed
  exact ⟨{
    clean := clean
    validB := swarmP1AExtra_canonicalCapB_valid_r1 Qv hLift
      (fun k => hFull.capSmooth_inner_disj_own_body k (extra05_capBIdx Qv k))
      (fun k l => by
        let jB := extra05_capBIdx Qv k
        rw [Set.disjoint_left]
        rintro x ⟨u, hu_lt, rfl⟩ hxNS
        rcases hxNS with hNeck | ⟨_, ⟨q, hq, rfl⟩, hEq⟩
        · rcases f3s2_exactContractionNeck_sub_body_union_punc Qv hLift l hNeck with hB | hP
          · by_cases hkl : k = l
            · subst hkl
              exact Set.disjoint_left.mp (hFull.capSmooth_inner_disj_own_body k jB)
                ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), show ‖(u : Euc 2)‖ ≤ 1 / 2 from le_of_lt hu_lt, rfl⟩ hB
            · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k l hkl jB)
                (by rw [← Qv.capSmooth_eq]; exact (Qv.capSmooth k jB).disc.range_core_subset ⟨u, rfl⟩) hB
          · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k l jB)
              (by rw [← Qv.capSmooth_eq]; exact (Qv.capSmooth k jB).disc.range_core_subset ⟨u, rfl⟩) hP
        · exact hFull.cap_outer_meridian_disj k l true true (u, ⟨0, mem_closedBall_self zero_le_one⟩)
            (Or.inr hu_lt) ⟨swarmModelMeridianB.framing q, ⟨q, hq.1, rfl⟩, hEq⟩)
    capB_eq_orig := fun _ => rfl
    epsA := epsA
    deltaInjA := deltaA
    epsA_pos := heps0
    epsA_le := heps256
    deltaInjA_pos := hdel0
    deltaInjA_le := hdel4
    capA_inner_extMap_eq := hA_in
    capA_outer_framing_eq := hA_out
    capA_outer_injOn := hA_inj
    capA_small := fun k => f3s2_capA_small_r1Cap Qv k (hA_range_sub k) (hFull.capSmoothA_matches_model_collar k)
    capB_small := fun k =>
      hasControlDiameter_mono_radius
        (fun t => (stage4PieceRadius_le_fill _ t).trans (extra05_twoRoundEta_le_r1Cap η_fill t))
        ((Qv.Q.transverse_small k).mono (Qv.swarm_cap_range_sub_carrier k (extra05_capBIdx Qv k)))
    capA_outer_disj_ownCapB := hA_outer_disj_ownCapB
    capA_outer_disj_foreignCaps := fun k l hkl =>
      (hA_disj12 k).mono_right
        ((Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
          Set.range (Qv.capSmooth m.1 (extra05_capAIdx Qv m.1)).disc.framing ∪
          Set.range (Qv.capSmooth m.1 (extra05_capBIdx Qv m.1)).disc.framing) ⟨l, hkl.symm⟩).trans
          (subset_union_right.trans (subset_union_left.trans subset_union_right)))
    capA_outer_mem_imgBall := fun k p hp => f3s2_ball2_sub_imgBall Qv k (hA_ball2 k p hp)
    carrierUnion_closed := hCarClosed
  }⟩

/-- **Exact Inner Parallel-Subcap Identity (`f3s2_outCapA_parSubCap_inner_eq_orig`)**:
On `{‖u‖ ≤ 1/2}`, any parallel subcap of `outCaps.clean.capA k` at offset `o` (`|o| ≤ 1/2`) has 2D
core literally equal to the corresponding parallel subcap of `Qv.capSmooth k A` at `-(3/4) * o`! -/
theorem f3s2_outCapA_parSubCap_inner_eq_orig
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : F3S2ExtraFullOutwardCaps Qv hLift) (k : Qv.Q.S.κ)
    (sgn sgn' : Bool) {o ρ ρ' : ℝ}
    (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hρ0' : 0 < ρ') (hρ' : ρ' ≤ 1 / 32)
    (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2) :
    let ho' : |-(3 / 4 * o)| ≤ 1 / 2 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]; linarith
    ((outCaps.clean.capA k).swarmParSubCap sgn ho hρ0 hρ).disc.core u =
      ((Qv.capSmooth k (extra05_capAIdx Qv k)).swarmParSubCap sgn' ho' hρ0' hρ').disc.core u := by
  intro ho'
  have hL : ((outCaps.clean.capA k).swarmParSubCap sgn ho hρ0 hρ).disc.core u =
      (outCaps.clean.capA k).disc.extMap (euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv u.1, swarmCapOffset o)) := by
    change ((outCaps.clean.capA k).swarmParSubCap sgn ho hρ0 hρ).disc.framing
      (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← ((outCaps.clean.capA k).swarmParSubCap sgn ho hρ0 hρ).disc.extMap_eq]
    exact (outCaps.clean.capA k).swarm_parallel_coreMap_eq_v5 sgn ho hρ0 hρ u.1
  have hR : ((Qv.capSmooth k (extra05_capAIdx Qv k)).swarmParSubCap sgn' ho' hρ0' hρ').disc.core u =
      (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.extMap
        (euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv u.1, swarmCapOffset (-(3 / 4 * o)))) := by
    change ((Qv.capSmooth k (extra05_capAIdx Qv k)).swarmParSubCap sgn' ho' hρ0' hρ').disc.framing
      (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← ((Qv.capSmooth k (extra05_capAIdx Qv k)).swarmParSubCap sgn' ho' hρ0' hρ').disc.extMap_eq]
    exact (Qv.capSmooth k (extra05_capAIdx Qv k)).swarm_parallel_coreMap_eq_v5 sgn' ho' hρ0' hρ' u.1
  rw [hL, hR]
  let z : Euc4 := euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv u.1, swarmCapOffset o)
  have hfst_n : ‖euc4FstCLM z‖ = ‖(u : Euc 2)‖ := by
    rw [show euc4FstCLM z = swarmPuncDiskDiffeo2D.toEquiv u.1 by
      simp [z, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]]
    exact norm_swarmPuncDiskDiffeo2D u.1
  have hlt11 : ‖euc4FstCLM z‖ < 11 / 16 := by rw [hfst_n]; linarith
  have hsnd_le : ‖euc4SndCLM z‖ ≤ 11 / 10 := by
    rw [show euc4SndCLM z = swarmCapOffset o by
      simp [z, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4], swarmCapOffset_norm]
    linarith
  rw [outCaps.capA_inner_extMap_eq k z hlt11, spOutA_thinCl_eq_thin hsnd_le]
  congr 1
  unfold spOutA_flipW1_4D spOutA_thinMap
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, z]
  congr 1
  rw [spOutA_lambda_eq_inner (by rw [norm_swarmPuncDiskDiffeo2D]; linarith)]
  refine Prod.ext rfl ?_
  ext i; fin_cases i <;> simp [spOutA_flipW1, swarmCapOffset]

end ExtraFullOutwardCaps

#print axioms f3s2_extraFull_outwardCaps_uncond
#print axioms f3s2_outCapA_parSubCap_inner_eq_orig

end Poincare4DModern.Core
