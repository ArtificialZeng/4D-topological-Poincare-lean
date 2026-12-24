import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_05B_SlabClearFillAndStage14D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_02A0_SharedHelpers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05B_Sub2Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.4` — Module 01: Strengthened Outward Caps, Stage-4 Obstacle, Foreign-Base Probe & Tight Slab-Cleared Fills
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_01_OutwardCapsAndProbe4D`)

Foundational bedrock for the unconditional BKKPR Prop. 16.2 Round-1 cap-separation engine (`Sub2.4`),
staying strictly inside the `SwarmP1AF3_Sub24_*` prefix with zero edits to any frozen `05*`/`S2_*`/`V0_*` file:

1. **Tight Native Scale Budget (`sub24_r1PreSlab2`)**:
   Adds one extra `chainControlRadius _ 3` step below `extra05_r1PreSlabRadius η_fill`, exploiting
   `stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) ≤ stage4TwoRoundEta_v4 η_fill / 7680`
   so that `Sub2.4` delivers its separated caps `(M_A1, M_B1, C_parA, C_parB)` and `Z_fill_sep` at
   **`extra05_r1WhitRadius η_fill`** (`= extra05_r1CapRadius / 12 = extra05_r2WhitRadius / 144`),
   giving `Sub2.5` a full `chain3` step to land `bodyCarrier ≤ extra05_r1CapRadius = r2Whit / 12`.
2. **True Stage-4 Closed Obstacle (`sub24_stage4Obs Qv`)**:
   `stage3WhitneyObstacle P Qv.Q.S.F' ∪ (⋃ m, range (outerCollar m).collarMap) ∪ (⋃ m, exactNeckAndSlab Qv m) ∪ (⋃ m, range b_A.map ∪ range b_B.map)`
   (omits `body.thickening ∪ torusPuncture` which every `v0Scale1` contraction sphere necessarily enters,
   while retaining `b_A`/`b_B` boundary collars required by `03C1` lower push-offs!).
3. **Strengthened Outward Caps (`Sub24OutwardCaps`, `sub24_outwardCaps_uncond`)**:
   Calls `swarmP1AF3_S1_rebend_capA_outward_v5` with `Z_outer25 k := (Qv.capSmooth k A).disc.framing '' {‖p.1‖ ≤ 1/2}`
   (instead of `∅`), guaranteeing:
   - `(outA k).disc.doublePoints = (Qv.capSmooth k A).disc.doublePoints` (finite, strictly inside `{‖u‖ < 1/2}`),
   - `(outB k).disc.doublePoints.Finite`,
   - `HasControlDiameter r (sub24_r1PreSlab2 η_fill)` for BOTH `outA k` and `outB k`,
   - full 2D core disjointness of `outA k` from `exactNeckAndSlab l` for all `l`,
   - coercion `toF3S2 : F3S2ExtraFullOutwardCaps Qv hLift` and `toExtra05OutwardCaps`.
4. **1-Point-Per-`l` Foreign-Base Probe (`Sub24ForeignBaseProbe`, `sub24_exists_foreignBaseProbe`)**:
   Constructs a closed set `Z_probe` disjoint from all Whitney cores and all outer collars such that
   ANY Stage-1 handoff `S1` satisfying `∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) Z_probe`
   automatically has BOTH `S1.B.swarmRetainedBase S1.ρ l` AND every closed `.localFill` ball at `l`
   100% disjoint from `(Qv.Q.transverseSurface m).body.thickening ∪ range (torusPuncture m).framing ∪ exactNeckAndSlab m`
   for every `m ≠ l`!
5. **Tight Native `Slab`-Cleared Fillings at `extra05_r1PreSlabRadius` (`sub24_slabClear_nativeFill_r1PreSlab`)**:
   Upgrades `S2_05B` by one `chain3` step (`sub24_r1PreSlab2 → extra05_r1PreSlabRadius`), leaving two full
   `chain3` steps (`extra05_r1PreSlabRadius → extra05_r1SlabClearRadius → extra05_r1WhitRadius`) for
   Round-1 Whitney tubing and simultaneous cap separation.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Tight Native Scale Budget & True Stage-4 Closed Obstacle -/

section ScaleAndStage4Obs

/-- Level 0 radius: one `chainControlRadius _ 3` step below `extra05_r1PreSlabRadius η_fill`. -/
def sub24_r1PreSlab2 (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega)

lemma sub24_twoRoundEta_le_preSlab2 (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ sub24_r1PreSlab2 η_fill t :=
  extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t

lemma sub24_preSlab2_le_r1PreSlab (η_fill : ControlRadius) (t : HalfLine) :
    sub24_r1PreSlab2 η_fill t ≤ extra05_r1PreSlabRadius η_fill t :=
  chainControlRadius_le_self _ (by omega) t

lemma sub24_preSlab2_le_r1Cap (η_fill : ControlRadius) (t : HalfLine) :
    sub24_r1PreSlab2 η_fill t ≤ extra05_r1CapRadius η_fill t :=
  (sub24_preSlab2_le_r1PreSlab η_fill t).trans <|
    (extra05_r1PreSlab_le_r1SlabClear η_fill t).trans <|
      (extra05_r1SlabClear_le_r1Whit η_fill t).trans (extra05_r1Whit_le_r1Cap η_fill t)

/-- Quarter pre-slab radius `extra05_r1PreSlabRadius / 4 = extra05_r1SlabClearRadius / 48`. -/
def sub24_r1PreSlabQuarter (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r1PreSlabRadius η_fill) 1 (by omega)

/-- Quarter slab-clear radius `extra05_r1SlabClearRadius / 4 = extra05_r1WhitRadius / 48`. -/
def sub24_r1SlabQuarter (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r1SlabClearRadius η_fill) 1 (by omega)

lemma sub24_twoRoundEta_le_chain3_preSlabQuarter (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius (sub24_r1PreSlabQuarter η_fill) 3 (by omega) t := by
  have hsmall (ε : ControlRadius) : stage4PieceRadius_A3 ε t ≤ ε t / 7680 := by
    rw [stage4PieceRadius_eq_div_A3]
    exact div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 ε t).le (by norm_num)
  have h1 : stage4TwoRoundEta_v4 η_fill t ≤
      stage4GropeTargetRadius_A3 η_fill t / (7680 * 7680 * 7680) := by
    unfold stage4TwoRoundEta_v4
    have hp1 := hsmall (stage4PieceRadius_A3 (stage4PieceRadius_A3 η_fill))
    have hp2 := hsmall (stage4PieceRadius_A3 η_fill)
    have hp3 := stage4PieceRadius_eq_div_A3 η_fill t
    linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]
  have htop_1lip : ∀ x y : HalfLine,
      |extra05_topCapRadius η_fill x - extra05_topCapRadius η_fill y| ≤ dist x y := by
    unfold extra05_topCapRadius SwarmV5.swarmTwoRoundTopCapRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  have hL : chainControlRadius (sub24_r1PreSlabQuarter η_fill) 3 (by omega) t =
      stage4GropeTargetRadius_A3 η_fill t / (20736 * 12 ^ 6 * 4) := by
    unfold sub24_r1PreSlabQuarter extra05_r1PreSlabRadius extra05_r1SlabClearRadius
      extra05_r1WhitRadius extra05_r1CapRadius extra05_r2WhitRadius
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
      (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _ htop_1lip, extra05_topCapRadius_eq_div]
    norm_num; ring
  rw [hL]
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t := (stage4GropeTargetRadius_A3 η_fill).pos t
  linarith

lemma sub24_preSlabQuarter_eq_chain3_slabQuarter (η_fill : ControlRadius) (t : HalfLine) :
    sub24_r1PreSlabQuarter η_fill t =
      chainControlRadius (sub24_r1SlabQuarter η_fill) 3 (by omega) t := by
  have htop_1lip : ∀ x y : HalfLine,
      |extra05_topCapRadius η_fill x - extra05_topCapRadius η_fill y| ≤ dist x y := by
    unfold extra05_topCapRadius SwarmV5.swarmTwoRoundTopCapRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  unfold sub24_r1PreSlabQuarter sub24_r1SlabQuarter extra05_r1PreSlabRadius extra05_r1SlabClearRadius
    extra05_r1WhitRadius extra05_r1CapRadius extra05_r2WhitRadius
  repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
    (chainControlRadius_one_lipschitz _ (by omega))]
  rw [chainControlRadius_eq_div_of_one_lipschitz _ htop_1lip, extra05_topCapRadius_eq_div]
  norm_num; ring

/-- `stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)` sits at least one full `chain3` step
below `sub24_r1PreSlab2 η_fill` (since `stage4PieceRadius_A3 ε ≤ ε / 7680 < ε / 12`). -/
lemma sub24_pieceTwoRound_le_chain3_preSlab2 (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (sub24_r1PreSlab2 η_fill) 3 (by omega) t := by
  have h1 : stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      stage4TwoRoundEta_v4 η_fill t / 7680 := by
    rw [stage4PieceRadius_eq_div_A3]
    exact div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 _ t).le (by norm_num)
  have hlip : ∀ x y : HalfLine, |sub24_r1PreSlab2 η_fill x - sub24_r1PreSlab2 η_fill y| ≤ dist x y := by
    unfold sub24_r1PreSlab2; exact chainControlRadius_one_lipschitz _ (by omega)
  have h2 : chainControlRadius (sub24_r1PreSlab2 η_fill) 3 (by omega) t =
      sub24_r1PreSlab2 η_fill t / 12 := by
    rw [chainControlRadius_eq_div_of_one_lipschitz _ hlip]; norm_num
  have h3 := sub24_twoRoundEta_le_preSlab2 η_fill t
  have hpos : 0 < sub24_r1PreSlab2 η_fill t := (sub24_r1PreSlab2 η_fill).pos t
  rw [h2]
  linarith

lemma sub24_pieceTwoRound_le_chain2_preSlab2 (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (sub24_r1PreSlab2 η_fill) 2 (by omega) t := by
  have h1 := sub24_pieceTwoRound_le_chain3_preSlab2 η_fill t
  have hlip : ∀ x y : HalfLine, |sub24_r1PreSlab2 η_fill x - sub24_r1PreSlab2 η_fill y| ≤ dist x y := by
    unfold sub24_r1PreSlab2; exact chainControlRadius_one_lipschitz _ (by omega)
  have h2 : chainControlRadius (sub24_r1PreSlab2 η_fill) 3 (by omega) t ≤
      chainControlRadius (sub24_r1PreSlab2 η_fill) 2 (by omega) t := by
    rw [chainControlRadius_eq_div_of_one_lipschitz _ hlip,
      chainControlRadius_eq_div_of_one_lipschitz _ hlip]
    have hpos : 0 < sub24_r1PreSlab2 η_fill t := (sub24_r1PreSlab2 η_fill).pos t
    norm_num; linarith
  exact h1.trans h2

lemma sub24_pieceTwoRound_le_chain3_slabQuarter (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (sub24_r1SlabQuarter η_fill) 3 (by omega) t := by
  rw [← sub24_preSlabQuarter_eq_chain3_slabQuarter η_fill t]
  exact (stage4PieceRadius_le_fill _ t).trans
    ((sub24_twoRoundEta_le_chain3_preSlabQuarter η_fill t).trans (chainControlRadius_le_self _ (by omega) t))

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- True Stage-4 closed obstacle for Round-1/Round-2 Whitney tubing and cap separation:
`stage3WhitneyObstacle ∪ (⋃ m, outerCollar m) ∪ (⋃ m, exactNeckAndSlab m) ∪ (⋃ m, b_A m ∪ b_B m)`.
Omits the 4D `body.thickening ∪ torusPuncture` neighborhood (which every `v0Scale1` contraction sphere
necessarily enters near `q m`), while preserving `b_A`/`b_B` boundary collars required by `03C1`! -/
def sub24_stage4Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  stage3WhitneyObstacle P Qv.Q.S.F' ∪
    (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
    (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
    (⋃ m : Qv.Q.S.κ,
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)

lemma sub24_isClosed_stage4Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    IsClosed (sub24_stage4Obs Qv) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  have hObs_cl : IsClosed (stage3WhitneyObstacle P Qv.Q.S.F') :=
    SwarmV5Geom.v5geom_isClosed_stage3WhitneyObstacle Qv.Q.S
  have hCol_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  have hNS_cl : IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hBdy_cl : IsClosed (⋃ m : Qv.Q.S.κ,
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
    have hLF : LocallyFinite (fun m : Qv.Q.S.κ =>
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
      refine Qv.Q.transverse_lf.subset fun m => Set.union_subset ?_ ?_
      · exact ((Qv.Q.transverseSurface m).body.basisA_subset _).trans (fun _ hx => Or.inl (Or.inl hx))
      · exact ((Qv.Q.transverseSurface m).body.basisB_subset _).trans (fun _ hx => Or.inl (Or.inl hx))
    exact hLF.isClosed_iUnion fun m =>
      ((isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).isEmbedding.continuous).union
        (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.continuous)).isClosed
  exact ((hObs_cl.union hCol_cl).union hNS_cl).union hBdy_cl

end ScaleAndStage4Obs

/-! ## Section 2: Strengthened Outward Caps (`Z_outer25 = inner capA`, Finite DP, `sub24_r1PreSlab2`) -/

section StrengthenedOutwardCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24_ball2_sub_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    (Qv.Q.cornerChart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2 ⊆
      (Qv.Q.cornerChart k).chart.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
    ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz), rfl⟩

private lemma sub24_exactContractionNeck_sub_body_union_punc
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

private lemma sub24_exactNeckAndSlab_sub_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
  rintro _ (⟨u, hu, rfl⟩ | ⟨_, ⟨q, _, rfl⟩, rfl⟩)
  · refine sub24_ball2_sub_imgBall Qv k ⟨_, ?_, rfl⟩
    rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
    · exact swarmModelStage_thickening_subset_ball2 hB
    · rw [← hp, ← swarmModelPuncture.extMap_eq p]; exact swarmModelPunctureExt_mem_ball2 (handleToEuc4 p)
  · exact sub24_ball2_sub_imgBall Qv k ⟨_, swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩, rfl⟩

private lemma sub24_exactNeckAndSlab_isCompact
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

private lemma sub24_capSmooth_finDP
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
    (Qv.capSmooth k j).disc.doublePoints.Finite := by
  have hfin := swarmP1AExtra_finite_disc_self_hits P.orient (Qv.capSmooth k j).disc
    (Qv.capSmooth k j).bij_fderiv
    (fun x y hne hEq => by
      have h := Qv.cap_inter_central k k j j x y (fun h => hne (by injection h with _ h2; exact (Prod.ext_iff.mp h2).2)) hEq
      exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun x y hne =>
      Qv.cap_transverse k k j j x y (fun h => hne (by injection h with _ h2; exact (Prod.ext_iff.mp h2).2)))
  exact hfin.subset fun p hp => ⟨hp.1, hp.2⟩

/-- Generic free-radius strengthened outward cap package upgrading `F3S2ExtraFullOutwardCapsGen`
with `Z_outer25 = inner capA`, tight `η_pre2` control diameter, finite double points, and full
2D-core `exactNeckAndSlab` clearance. -/
structure Sub24OutwardCapsGen
    {η : ControlRadius} (η_cap η_pre2 : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) where
  toF3S2 : F3S2ExtraFullOutwardCapsGen η_cap Qv hLift
  capA_core_eq_inner25 : ∀ k (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 25 / 32 →
    (toF3S2.clean.capA k).disc.core u = (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.core u
  capA_outer25_disj_innerOrig : ∀ k,
    Disjoint
      ((toF3S2.clean.capA k).disc.framing '' {p : StandardHandle | (25 / 32 : ℝ) < ‖(p.1 : Euc 2)‖})
      ((Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
  capA_small_preSlab2 : ∀ k,
    HasControlDiameter r η_pre2 (Set.range (toF3S2.clean.capA k).disc.framing)
  capB_small_preSlab2 : ∀ k,
    HasControlDiameter r η_pre2 (Set.range (toF3S2.clean.capB k).disc.framing)
  capA_finDP : ∀ k, (toF3S2.clean.capA k).disc.doublePoints.Finite
  capB_finDP : ∀ k, (toF3S2.clean.capB k).disc.doublePoints.Finite
  capA_self_hit_inner : ∀ k (x y : ClosedD2), x ≠ y →
    (toF3S2.clean.capA k).disc.core x = (toF3S2.clean.capA k).disc.core y →
      ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2
  capA_core_disj_exactNeckAndSlab : ∀ k l,
    Disjoint (Set.range (toF3S2.clean.capA k).disc.core)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)

/-- Canonical-radius alias for `Sub24OutwardCapsGen`. -/
abbrev Sub24OutwardCaps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) : Type :=
  Sub24OutwardCapsGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill) Qv hLift

/-- Coercion to frozen `05B`'s `Extra05OutwardCaps`. -/
def Sub24OutwardCapsGen.toExtra05OutwardCaps
    {η : ControlRadius} {η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (oc : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift) :
    Extra05OutwardCaps Qv hLift η_cap where
  capA := oc.toF3S2.clean.capA
  capB := oc.toF3S2.clean.capB
  validB := oc.toF3S2.validB
  capA_small := oc.toF3S2.capA_small
  capA_disj_whitney := oc.toF3S2.clean.capA_disj_whitney
  capB_disj_whitney := oc.toF3S2.clean.capB_disj_whitney
  capA_disj_collar := oc.toF3S2.clean.capA_disj_collar
  capB_disj_collar := oc.toF3S2.clean.capB_disj_collar
  capA_open_disj_ownBody := oc.toF3S2.clean.capA_open_disj_own_body
  capA_open_disj_ownPar := fun k sgn _ _ hα0 hα hρ0 hρ =>
    oc.toF3S2.clean.capA_open_disj_own_par k sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)
  capA_disj_foreignBody := oc.toF3S2.clean.capA_disj_foreign_body
  capB_disj_foreignBody := oc.toF3S2.clean.capB_disj_foreign_body
  capA_disj_punc := oc.toF3S2.clean.capA_disj_punc
  capB_disj_punc := oc.toF3S2.clean.capB_disj_punc
  carrierUnion_closed := oc.toF3S2.carrierUnion_closed

/-- Unconditional constructor of `Sub24OutwardCaps` directly from `SwarmP1AStage3ExtraFull`. -/
theorem sub24_outwardCaps_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    Nonempty (Sub24OutwardCaps Qv hLift) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact)
  have hEx := hFull.toV6AttackExtra
  have hBodyPos_sub_body (k : Qv.Q.S.κ) :
      (Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3 ⊆
        (Qv.Q.transverseSurface k).body.thickening := by
    rintro _ ⟨z, hz, rfl⟩; rw [hLift.body_thickening_eq k]; exact ⟨z, hz.1, rfl⟩
  have hBodyPos_sub_img (k : Qv.Q.S.κ) :
      (Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3 ⊆
        (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨z, hz, rfl⟩; exact sub24_ball2_sub_imgBall Qv k ⟨z, swarmModelStage_thickening_subset_ball2 hz.1, rfl⟩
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
  let Z_25 (k : Qv.Q.S.κ) : Set M :=
    (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2}
  have hZ25_cl (k : Qv.Q.S.κ) : IsClosed (Z_25 k) :=
    ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
      (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing.continuous).isClosed
  have hZ12_cl (k : Qv.Q.S.κ) : IsClosed (Z_12 k) := by
    have h1 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (Qv.Q.transverseSurface l.1).body.thickening) :=
      ((Qv.Q.transverse_lf.subset fun l => fun _ hx => Or.inl (Or.inl hx)).comp_injective
        Subtype.val_injective).isClosed_iUnion fun l => (Qv.Q.transverseSurface l.1).body.isCompact_thickening.isClosed
    have h2 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.torusPuncture l.1).framing) := by
      have hLF : LocallyFinite (fun l : Qv.Q.S.κ => Set.range (Qv.Q.torusPuncture l).framing) :=
        hFull.cornerChart_lf.subset fun l => by
          rintro _ ⟨p, rfl⟩
          rw [hLift.puncture_framing_eq l p, ← swarmModelPuncture.extMap_eq p]
          exact sub24_ball2_sub_imgBall Qv l ⟨_, swarmModelPunctureExt_mem_ball2 (handleToEuc4 p), rfl⟩
      exact (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.torusPuncture l.1).framing.continuous).isClosed
    have h3 : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) :=
      (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed
    have h4 : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
      Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l => (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
    have h5 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l.1) :=
      ((hFull.cornerChart_lf.subset fun l => sub24_exactNeckAndSlab_sub_imgBall Qv l).comp_injective
        Subtype.val_injective).isClosed_iUnion fun l => (sub24_exactNeckAndSlab_isCompact Qv l.1).isClosed
    have h6 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k},
        Set.range (Qv.capSmooth l.1 (extra05_capAIdx Qv l.1)).disc.framing ∪
        Set.range (Qv.capSmooth l.1 (extra05_capBIdx Qv l.1)).disc.framing) := by
      have hLF : LocallyFinite (fun l : Qv.Q.S.κ =>
          Set.range (Qv.capSmooth l (extra05_capAIdx Qv l)).disc.framing ∪
          Set.range (Qv.capSmooth l (extra05_capBIdx Qv l)).disc.framing) :=
        Qv.Q.transverse_lf.subset fun l => Set.union_subset
          (Qv.swarm_cap_range_sub_carrier l (extra05_capAIdx Qv l))
          (Qv.swarm_cap_range_sub_carrier l (extra05_capBIdx Qv l))
      exact (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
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
    have hMem : (Qv.Q.cornerChart k).chart.scaledEmbed z ∈
        Set.range (Qv.Q.S.whitney k).core ∩
          ((Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing) :=
      ⟨hW, Or.inl (hBodyPos_sub_body k ⟨z, hz, rfl⟩)⟩
    rcases Qv.body_own_whitney_model k hMem with ⟨w, ⟨hwQ, hw4⟩, hwEq⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelStage_thickening_subset_ball2 hz.1))
    have hzw : z = w := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le hz4 hw4 hwEq.symm
    have hw3 : w 3 = 0 := hwQ.2.2.2
    linarith [hz.2, hzw ▸ hw3]
  have hZ12_body (k : Qv.Q.S.κ) :
      Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3) (Z_12 k) := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact disjoint_iUnion_right.mpr fun l =>
        (Qv.Q.body_pw l.2.symm).mono_left (hBodyPos_sub_body k)
    · exact disjoint_iUnion_right.mpr fun l =>
        (Qv.torusPuncture_foreign_clear l.1 k l.2).symm.mono_left ((hBodyPos_sub_body k).trans subset_union_left)
    · refine disjoint_iUnion_right.mpr fun l => ?_
      by_cases hlk : l = k
      · subst hlk; exact hBodyPos_disj_ownWhit l
      · exact (Qv.body_foreign_whitney_clear k l (Ne.symm hlk)).mono_left (hBodyPos_sub_body k)
    · exact disjoint_iUnion_right.mpr fun l =>
        ((Qv.Q.transverse_full_collar_clear k l).mono_left fun _ hx => Or.inl (Or.inl hx)).mono_left
          (hBodyPos_sub_body k)
    · exact disjoint_iUnion_right.mpr fun l =>
        (hFull.cornerChart_imgBall_pairwise_disjoint l.2.symm).mono
          (hBodyPos_sub_img k) (sub24_exactNeckAndSlab_sub_imgBall Qv l.1)
    · exact disjoint_iUnion_right.mpr fun l =>
        Disjoint.union_right
          ((Qv.cap_foreign_body_clear l.1 k l.2 (extra05_capAIdx Qv l.1)).symm.mono
            (hBodyPos_sub_body k) (by rw [Qv.capSmooth_eq]))
          ((Qv.cap_foreign_body_clear l.1 k l.2 (extra05_capBIdx Qv l.1)).symm.mono
            (hBodyPos_sub_body k) (by rw [Qv.capSmooth_eq]))
    · exact (hFull.capSmooth_inner_disj_own_body k (extra05_capBIdx Qv k)).symm.mono_left
        (hBodyPos_sub_body k)
  have hZ25_body (k : Qv.Q.S.κ) :
      Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3) (Z_25 k) :=
    (hFull.capSmooth_inner_disj_own_body k (extra05_capAIdx Qv k)).symm.mono_left (hBodyPos_sub_body k)
  have hColA_sub_img (k : Qv.Q.S.κ) :
      (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆
        (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hFull.capSmoothA_matches_model_collar k p hp]
    exact sub24_ball2_sub_imgBall Qv k ⟨_, swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩, rfl⟩
  have hZ12_col (k : Qv.Q.S.κ) :
      Disjoint ((Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (Z_12 k) := by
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
          (hColA_sub_img k) (sub24_exactNeckAndSlab_sub_imgBall Qv l.1)
    · refine disjoint_iUnion_right.mpr fun l => Disjoint.union_right ?_ ?_
      · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hqEq⟩
        rw [hFull.capSmoothA_matches_model_collar k p hp] at hqEq
        exact hFull.cap_outer_meridian_disj l.1 k false false q
          (Or.inl (fun h => l.2 (congrArg Prod.fst h))) ⟨_, ⟨p, hp, rfl⟩, hqEq.symm⟩
      · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hqEq⟩
        rw [hFull.capSmoothA_matches_model_collar k p hp] at hqEq
        exact hFull.cap_outer_meridian_disj l.1 k true false q
          (Or.inl (fun h => l.2 (congrArg Prod.fst h))) ⟨_, ⟨p, hp, rfl⟩, hqEq.symm⟩
    · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, _, hqEq⟩
      rw [hFull.capSmoothA_matches_model_collar k p hp] at hqEq
      exact hFull.cap_outer_meridian_disj k k true false q
        (Or.inl (fun h => Bool.noConfusion (congrArg Prod.snd h))) ⟨_, ⟨p, hp, rfl⟩, hqEq.symm⟩
  have hZ25_col (k : Qv.Q.S.κ) :
      Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
        (swarmModelMeridianA.framing '' {q : StandardHandle | (5 / 8 : ℝ) ≤ ‖(q.1 : Euc 2)‖})) (Z_25 k) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp58, rfl⟩, rfl⟩ ⟨q, hq12, hqEq⟩
    have hp58' : (5 / 8 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := hp58
    have hq12' : ‖(q.1 : Euc 2)‖ ≤ 1 / 2 := hq12
    have hp12 : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by linarith
    by_cases hq_lt : ‖(q.1 : Euc 2)‖ < 1 / 2
    · exact hFull.cap_outer_meridian_disj k k false false q (Or.inr hq_lt) ⟨_, ⟨p, hp12, rfl⟩, hqEq.symm⟩
    · have hq_ge : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := not_lt.mp hq_lt
      rw [hFull.capSmoothA_matches_model_collar k q hq_ge] at hqEq
      have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
      have hp4 : swarmModelMeridianA.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩))
      have hq4 : swarmModelMeridianA.framing q ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianA_framing_subset_ball2 ⟨q, rfl⟩))
      have hqp : q = p := swarmMeridianA_handle_injective (hInj4 hq4 hp4 hqEq)
      rw [hqp] at hq12'; linarith
  have hBuildA (k : Qv.Q.S.κ) :=
    swarmP1AF3_S1_rebend_capA_outward_v5 Qv hLift k (Qv.capSmooth k (extra05_capAIdx Qv k))
      (hFull.capSmoothA_matches_model_collar k) (hZ12_cl k) (hZ25_cl k)
      (hZ12_body k) (hZ12_col k) (hZ25_body k) (hZ25_col k)
  choose outA epsA deltaA heps0 heps256 hdel0 hdel4 hA_in hA_out hA_core hA_inj hA_ball2
    hA_disj12 hA_disj25 hA_out_punc hA_out_body hA_out_exact using hBuildA
  have hA_in_orig (k : Qv.Q.S.κ) (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
      ∃ q : StandardHandle, ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧
        (outA k).disc.framing p = (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing q := by
    have hlt : ‖euc4FstCLM (handleToEuc4 p)‖ < 11 / 16 := by
      simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(p.1 : Euc 2)‖ < 11 / 16)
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
        Set.range (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing ∪ (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · obtain ⟨q, _, hq⟩ := hA_in_orig k p hp; exact Or.inl ⟨q, hq.symm⟩
    · exact Or.inr (sub24_ball2_sub_imgBall Qv k (hA_ball2 k p (not_le.mp hp).le))
  have hA_small_preSlab2 (k : Qv.Q.S.κ) :
      HasControlDiameter r (sub24_r1PreSlab2 η_fill) (Set.range (outA k).disc.framing) := by
    have hη := sub24_pieceTwoRound_le_chain2_preSlab2 η_fill
    have hCap := hasControlDiameter_mono_radius hη
      ((Qv.Q.transverse_small k).mono (Qv.swarm_cap_range_sub_carrier k (extra05_capAIdx Qv k)))
    have hImg := hasControlDiameter_mono_radius hη (Qv.Q.cornerChart k).imgBall_small
    let u0 : Euc 2 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    have hu0 : ‖u0‖ = 1 / 2 := by
      have hsq : ‖u0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u0]
      nlinarith [norm_nonneg u0]
    let p0 : StandardHandle :=
      (⟨u0, mem_closedBall_zero_iff.mpr (by rw [hu0]; norm_num)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hmeet : (Set.range (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing ∩
        (Qv.Q.cornerChart k).chart.imgBall).Nonempty := by
      refine ⟨(Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing p0, ⟨p0, rfl⟩, ?_⟩
      rw [hFull.capSmoothA_matches_model_collar k p0 (by change (1 / 2 : ℝ) ≤ ‖u0‖; rw [hu0])]
      exact sub24_ball2_sub_imgBall Qv k ⟨_, swarmModelMeridianA_framing_subset_ball2 ⟨p0, rfl⟩, rfl⟩
    exact (swarmV5BaseR3_hasControlDiameter_union_two hCap hImg hmeet).mono (hA_range_sub k)
  have hB_small_preSlab2 (k : Qv.Q.S.κ) :
      HasControlDiameter r (sub24_r1PreSlab2 η_fill)
        (Set.range (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing) :=
    hasControlDiameter_mono_radius
      (fun t => (stage4PieceRadius_le_fill _ t).trans (sub24_twoRoundEta_le_preSlab2 η_fill t))
      ((Qv.Q.transverse_small k).mono (Qv.swarm_cap_range_sub_carrier k (extra05_capBIdx Qv k)))
  have hA_open_body (k : Qv.Q.S.κ) :
      Disjoint ((outA k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Qv.Q.transverseSurface k).body.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hB
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · obtain ⟨q, hq, hEq⟩ := hA_in_orig k p hp; rw [hEq] at hB
      exact Set.disjoint_left.mp (hFull.capSmooth_inner_disj_own_body k (extra05_capAIdx Qv k)) ⟨q, hq, rfl⟩ hB
    · exact Set.disjoint_left.mp (hA_out_body k) ⟨p, ⟨(not_le.mp hp).le, hpOpen⟩, rfl⟩ hB
  have hB_open_body (k : Qv.Q.S.κ) :
      Disjoint ((Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing ''
        {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Qv.Q.transverseSurface k).body.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hD
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · exact Set.disjoint_left.mp (hFull.capSmooth_inner_disj_own_body k (extra05_capBIdx Qv k)) ⟨p, hp, rfl⟩ hD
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
  have hA_disj_Z12_part (k : Qv.Q.S.κ) {S : Set M} (hSZ : S ⊆ Z_12 k)
      (hOrig : Disjoint (Set.range (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing) S) :
      Disjoint (Set.range (outA k).disc.framing) S := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hxS
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · obtain ⟨q, _, hEq⟩ := hA_in_orig k p hp; rw [hEq] at hxS
      exact Set.disjoint_left.mp hOrig ⟨q, rfl⟩ hxS
    · exact Set.disjoint_left.mp (hA_disj12 k) ⟨p, (not_le.mp hp).le, rfl⟩ (Or.inr (hSZ hxS))
  have hA_disj_punc (k l : Qv.Q.S.κ) :
      Disjoint (Set.range (outA k).disc.framing) (Set.range (Qv.Q.torusPuncture l).framing) := by
    by_cases hlk : l = k
    · subst hlk; rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hP
      by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
      · obtain ⟨q, _, hEq⟩ := hA_in_orig l p hp; rw [hEq, Qv.capSmooth_eq] at hP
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
    · exact Set.disjoint_left.mp (hA_disj12 k) ⟨p, hp, rfl⟩ (Or.inr (Or.inr ⟨q, hq, hqEq⟩))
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
      have hzeq := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le hq4 hp4 hqEq
      have hlt := swarmModelMeridianB_snd_norm_lt_one q
      have hβ : |((spOutA_qThin p).2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((spOutA_qThin p).2 : Euc 2) 1).trans
          (mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hgt : 1 < ‖euc4SndCLM (spOutA_ext (epsA k) (handleToEuc4 (spOutA_qThin p)))‖ := by
        rw [(spOutA_ext_norms (heps0 k) he1 (spOutA_qThin p)).2]
        exact (spOutA_R1_R2_pos (heps0 k) he1 (norm_nonneg _)
          (mem_closedBall_zero_iff.mp (spOutA_qThin p).1.2) hβ).2.1
      rw [hzeq] at hlt; change ‖euc4SndCLM (spOutA_ext (epsA k) (handleToEuc4 (spOutA_qThin p)))‖ < 1 at hlt
      linarith
  have hA_core_disj_ns (k l : Qv.Q.S.κ) :
      Disjoint (Set.range (outA k).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hNS
    let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    change (outA k).disc.framing p ∈ _ at hNS
    by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
    · obtain ⟨q, hq, hEq⟩ := hA_in_orig k p hu.le
      rw [hEq] at hNS
      rcases hNS with hNeck | ⟨_, ⟨qB, hqB, rfl⟩, hEqB⟩
      · rcases sub24_exactContractionNeck_sub_body_union_punc Qv hLift l hNeck with hB | hP
        · by_cases hkl : k = l
          · subst hkl
            exact Set.disjoint_left.mp (hFull.capSmooth_inner_disj_own_body k (extra05_capAIdx Qv k)) ⟨q, hq, rfl⟩ hB
          · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k l hkl (extra05_capAIdx Qv k))
              (by rw [← Qv.capSmooth_eq]; exact ⟨q, rfl⟩) hB
        · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k l (extra05_capAIdx Qv k))
            (by rw [← Qv.capSmooth_eq]; exact ⟨q, rfl⟩) hP
      · exact hFull.cap_outer_meridian_disj k l false true q
          (Or.inl (fun h => Bool.noConfusion (congrArg Prod.snd h))) ⟨_, ⟨qB, hqB.1, rfl⟩, hEqB⟩
    · have hu_ge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := not_lt.mp hu
      by_cases hkl : k = l
      · subst hkl
        rw [hA_out k p hu_ge] at hNS
        have he1 : epsA k ≤ 1 / 128 := by linarith [heps256 k]
        have hp4 : spOutA_ext (epsA k) (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (spOutA_ext_mem_ball2 (heps0 k) he1 (spOutA_qThin p)))
        have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
        have hgt : 1 < ‖euc4SndCLM (spOutA_ext (epsA k) (handleToEuc4 (spOutA_qThin p)))‖ := by
          rw [(spOutA_ext_norms (heps0 k) he1 (spOutA_qThin p)).2]
          have hβ : |((spOutA_qThin p).2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
            simp [spOutA_qThin, p]
          exact (spOutA_R1_R2_pos (heps0 k) he1 (norm_nonneg _)
            (mem_closedBall_zero_iff.mp (spOutA_qThin p).1.2) hβ).2.1
        rcases hNS with ⟨v, hv_neck, hvEq⟩ | ⟨_, ⟨qB, _, rfl⟩, hEqB⟩
        · have hv4 : swarmBlendNeckShifted (1 / 16) (v.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
            rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hv_neck with hB | ⟨qP, hP⟩
            · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelStage_thickening_subset_ball2 hB))
            · rw [← hP, ← swarmModelPuncture.extMap_eq qP]
              exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelPunctureExt_mem_ball2 (handleToEuc4 qP)))
          have hzeq := hInj4 hv4 hp4 hvEq
          have hle : ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (v.1, 0))‖ ≤ 1 := by
            rw [(swarmBlendNeckShifted_core_norms (1 / 16) hv_neck).2]
            exact (swarmR2_bounds hv_neck).2
          rw [hzeq] at hle; linarith
        · have hq4 : swarmModelMeridianB.framing qB ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (SwarmV5Geom.swarmModelMeridianB_subset_ball4 qB)
          have hzeq := hInj4 hq4 hp4 hEqB
          have hlt := swarmModelMeridianB_snd_norm_lt_one qB
          rw [hzeq] at hlt; change ‖euc4SndCLM (spOutA_ext (epsA k) (handleToEuc4 (spOutA_qThin p)))‖ < 1 at hlt
          linarith
      · exact Set.disjoint_left.mp (hA_disj12 k) ⟨p, hu_ge, rfl⟩
          (Or.inr (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, Ne.symm hkl⟩, hNS⟩)))))
  have hA_self_inner (k : Qv.Q.S.κ) (x y : ClosedD2) (hne : x ≠ y)
      (hEq : (outA k).disc.core x = (outA k).disc.core y) :
      ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2 := by
    have hHalf : ∀ a b : ClosedD2, a ≠ b → (outA k).disc.core a = (outA k).disc.core b → ‖(a : Euc 2)‖ < 1 / 2 := by
      intro a b hab hE
      by_contra ha_not; have ha_ge : (1 / 2 : ℝ) ≤ ‖(a : Euc 2)‖ := not_lt.mp ha_not
      by_cases hb_ge : (1 / 2 : ℝ) ≤ ‖(b : Euc 2)‖
      · let pa : StandardHandle := (a, ⟨0, mem_closedBall_self zero_le_one⟩)
        let pb : StandardHandle := (b, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hpa : (1 / 2 : ℝ) ≤ ‖(pa.1 : Euc 2)‖ ∧ ‖(pa.2 : Euc 2)‖ ≤ deltaA k :=
          ⟨ha_ge, by change ‖(0 : Euc 2)‖ ≤ deltaA k; rw [norm_zero]; exact (hdel0 k).le⟩
        have hpb : (1 / 2 : ℝ) ≤ ‖(pb.1 : Euc 2)‖ ∧ ‖(pb.2 : Euc 2)‖ ≤ deltaA k :=
          ⟨hb_ge, by change ‖(0 : Euc 2)‖ ≤ deltaA k; rw [norm_zero]; exact (hdel0 k).le⟩
        exact hab (congrArg Prod.fst (hA_inj k hpa hpb hE))
      · have hb_le : ‖(b : Euc 2)‖ ≤ 1 / 2 := (not_le.mp hb_ge).le
        have hcb : (outA k).disc.core b = (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.core b :=
          hA_core k b (by linarith)
        by_cases ha25 : ‖(a : Euc 2)‖ ≤ 25 / 32
        · rw [hA_core k a ha25, hcb] at hE
          have h := Qv.cap_inter_central k k (extra05_capAIdx Qv k) (extra05_capAIdx Qv k) a b
            (fun h => hab (by injection h with _ h2; exact (Prod.ext_iff.mp h2).2)) hE
          linarith [h.1]
        · push Not at ha25
          exact Set.disjoint_left.mp (hA_disj25 k)
            ⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), ha25, rfl⟩
            ⟨(b, ⟨0, mem_closedBall_self zero_le_one⟩), hb_le, hcb.symm.trans hE.symm⟩
    exact ⟨hHalf x y hne hEq, hHalf y x hne.symm hEq.symm⟩
  have hA_finDP (k : Qv.Q.S.κ) : (outA k).disc.doublePoints.Finite := by
    refine (sub24_capSmooth_finDP Qv k (extra05_capAIdx Qv k)).subset ?_
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    obtain ⟨hx, hy⟩ := hA_self_inner k x y hne hEq
    refine ⟨hne, ?_⟩
    rw [← hA_core k x (by linarith), ← hA_core k y (by linarith)]; exact hEq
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
        (by
          rw [Qv.capSmooth_eq]
          exact (Qv.Q.final_cap_whitney_clear k (extra05_capAIdx Qv k)).mono_right
            (Set.subset_iUnion (fun m => Set.range (Qv.Q.S.whitney m).core) l))
    capB_disj_whitney := fun k l => by
      rw [Qv.capSmooth_eq]; exact (Qv.Q.final_cap_whitney_clear k (extra05_capBIdx Qv k)).mono_right
        (Set.subset_iUnion (fun m => Set.range (Qv.Q.S.whitney m).core) l)
    capA_disj_collar := fun k l =>
      hA_disj_Z12_part k
        ((Set.subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) l).trans
          (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
        ((Qv.Q.transverse_full_collar_clear k l).mono_left
          (Qv.swarm_cap_range_sub_carrier k (extra05_capAIdx Qv k)))
    capB_disj_collar := fun k l =>
      (Qv.Q.transverse_full_collar_clear k l).mono_left
        (Qv.swarm_cap_range_sub_carrier k (extra05_capBIdx Qv k))
    capA_open_disj_exactNeckAndSlab := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hExNS
      by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
      · obtain ⟨q, hq, hEq⟩ := hA_in_orig k p hp; rw [hEq] at hExNS
        rcases hExNS with hNeck | ⟨_, ⟨qB, hqB, rfl⟩, hEqB⟩
        · rcases sub24_exactContractionNeck_sub_body_union_punc Qv hLift l hNeck with hB | hP
          · by_cases hkl : k = l
            · subst hkl; exact Set.disjoint_left.mp (hFull.capSmooth_inner_disj_own_body k (extra05_capAIdx Qv k)) ⟨q, hq, rfl⟩ hB
            · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k l hkl (extra05_capAIdx Qv k))
                (by rw [← Qv.capSmooth_eq]; exact ⟨q, rfl⟩) hB
          · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k l (extra05_capAIdx Qv k))
              (by rw [← Qv.capSmooth_eq]; exact ⟨q, rfl⟩) hP
        · exact hFull.cap_outer_meridian_disj k l false true q
            (Or.inl (fun h => Bool.noConfusion (congrArg Prod.snd h))) ⟨_, ⟨qB, hqB.1, rfl⟩, hEqB⟩
      · by_cases hlk : l = k
        · subst hlk; exact Set.disjoint_left.mp (hA_out_exact l) ⟨p, ⟨(not_le.mp hp).le, hpOpen⟩, rfl⟩ hExNS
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
  let f3s2 : F3S2ExtraFullOutwardCaps Qv hLift := {
    clean := clean
    validB := swarmP1AExtra_canonicalCapB_valid_r1 Qv hLift
      (fun k => hFull.capSmooth_inner_disj_own_body k (extra05_capBIdx Qv k))
      (fun k l => by
        let jB := extra05_capBIdx Qv k
        rw [Set.disjoint_left]; rintro x ⟨u, hu_lt, rfl⟩ hxNS
        rcases hxNS with hNeck | ⟨_, ⟨q, hq, rfl⟩, hEq⟩
        · rcases sub24_exactContractionNeck_sub_body_union_punc Qv hLift l hNeck with hB | hP
          · by_cases hkl : k = l
            · subst hkl
              exact Set.disjoint_left.mp (hFull.capSmooth_inner_disj_own_body k jB)
                ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), show ‖(u : Euc 2)‖ ≤ 1 / 2 from le_of_lt hu_lt, rfl⟩ hB
            · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k l hkl jB)
                (by rw [← Qv.capSmooth_eq]; exact (Qv.capSmooth k jB).disc.range_core_subset ⟨u, rfl⟩) hB
          · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k l jB)
              (by rw [← Qv.capSmooth_eq]; exact (Qv.capSmooth k jB).disc.range_core_subset ⟨u, rfl⟩) hP
        · exact hFull.cap_outer_meridian_disj k l true true (u, ⟨0, mem_closedBall_self zero_le_one⟩)
            (Or.inr hu_lt) ⟨_, ⟨q, hq.1, rfl⟩, hEq⟩)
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
    capA_small := fun k => hasControlDiameter_mono_radius (sub24_preSlab2_le_r1Cap η_fill) (hA_small_preSlab2 k)
    capB_small := fun k => hasControlDiameter_mono_radius (sub24_preSlab2_le_r1Cap η_fill) (hB_small_preSlab2 k)
    capA_outer_disj_ownCapB := hA_outer_disj_ownCapB
    capA_outer_disj_foreignCaps := fun k l hkl =>
      (hA_disj12 k).mono_right
        ((Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
          Set.range (Qv.capSmooth m.1 (extra05_capAIdx Qv m.1)).disc.framing ∪
          Set.range (Qv.capSmooth m.1 (extra05_capBIdx Qv m.1)).disc.framing) ⟨l, hkl.symm⟩).trans
          (subset_union_right.trans (subset_union_left.trans subset_union_right)))
    capA_outer_mem_imgBall := fun k p hp => sub24_ball2_sub_imgBall Qv k (hA_ball2 k p hp)
    carrierUnion_closed := hCarClosed
  }
  exact ⟨{
    toF3S2 := f3s2
    capA_core_eq_inner25 := hA_core
    capA_outer25_disj_innerOrig := hA_disj25
    capA_small_preSlab2 := hA_small_preSlab2
    capB_small_preSlab2 := hB_small_preSlab2
    capA_finDP := hA_finDP
    capB_finDP := fun k => sub24_capSmooth_finDP Qv k (extra05_capBIdx Qv k)
    capA_self_hit_inner := hA_self_inner
    capA_core_disj_exactNeckAndSlab := hA_core_disj_ns
  }⟩

end StrengthenedOutwardCaps

/-! ## Section 3: 1-Point-Per-`l` Foreign-Base Probe (`Z_probe`) -/

section ForeignBaseProbe

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Foreign obstacle at Whitney label `l`: union over all `m ≠ l` of `body.thickening m ∪ puncture m ∪ exactNeckAndSlab m`. -/
def sub24_foreignBodyNeckObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) : Set M :=
  ⋃ m : {m : Qv.Q.S.κ // m ≠ l},
    ((Qv.Q.transverseSurface m.1).body.thickening ∪
      Set.range (Qv.Q.torusPuncture m.1).framing ∪
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1)

private lemma sub24_thinNormalScale_mono {ρ r₀ r₁ r₂ : ℝ}
    (hρ1 : ρ ≤ 1) (hr0 : r₀ < 1) (hle : r₁ ≤ r₂) :
    thinNormalScale ρ r₀ r₁ ≤ thinNormalScale ρ r₀ r₂ := by
  unfold thinNormalScale
  have h1 : 0 ≤ 1 - ρ := by linarith
  have hdiv : (r₁ - r₀) / ((1 - r₀) / 2) ≤ (r₂ - r₀) / ((1 - r₀) / 2) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone hdiv) h1]

/-- Closed 1-point-per-`l` probe `Z_probe` guaranteeing that EVERY `Z_probe`-clear Stage-1 handoff `S1`
automatically clears `sub24_foreignBodyNeckObs Qv l` on BOTH `S1.B.swarmRetainedBase S1.ρ l` AND every
closed `.localFill` ball at `l`! -/
structure Sub24ForeignBaseProbe
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) where
  Z_probe : Set M
  hClosed : IsClosed Z_probe
  hDisj_whitney : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_probe
  hDisj_collar : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_probe
  hForce_retBase : ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
    (∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) Z_probe) →
    ∀ l : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ l) (sub24_foreignBodyNeckObs Qv l)
  hForce_localFill : ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
    (∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) Z_probe) →
    ∀ l (j : Fin (S1.C l).g),
      Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
        (sub24_foreignBodyNeckObs Qv l)

/-- Unconditional existence of the 1-point-per-`l` foreign-base probe `Sub24ForeignBaseProbe`. -/
theorem sub24_exists_foreignBaseProbe
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    Nonempty (Sub24ForeignBaseProbe Qv hLift) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact)
  have hF_cl (l : Qv.Q.S.κ) : IsClosed (sub24_foreignBodyNeckObs Qv l) := by
    have hLF : LocallyFinite (fun m : Qv.Q.S.κ =>
        (Qv.Q.transverseSurface m).body.thickening ∪
        Set.range (Qv.Q.torusPuncture m).framing ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      intro x
      obtain ⟨U1, hU1, hF1⟩ := Qv.Q.transverse_lf x
      obtain ⟨U2, hU2, hF2⟩ := hFull.cornerChart_lf x
      refine ⟨U1 ∩ U2, inter_mem hU1 hU2, (hF1.union hF2).subset fun m ⟨y, hy, hy1, hy2⟩ => ?_⟩
      rcases hy with (hB | hP) | hNS
      · exact Or.inl ⟨y, Or.inl (Or.inl hB), hy1⟩
      · rcases hP with ⟨p, rfl⟩
        rw [hLift.puncture_framing_eq m p, ← swarmModelPuncture.extMap_eq p] at hy2
        exact Or.inr ⟨_, sub24_ball2_sub_imgBall Qv m ⟨_, swarmModelPunctureExt_mem_ball2 (handleToEuc4 p), rfl⟩, hy2⟩
      · exact Or.inr ⟨y, sub24_exactNeckAndSlab_sub_imgBall Qv m hNS, hy2⟩
    exact (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (((Qv.Q.transverseSurface m.1).body.isCompact_thickening.union
        (isCompact_range (Qv.Q.torusPuncture m.1).framing.continuous)).union
        (sub24_exactNeckAndSlab_isCompact Qv m.1)).isClosed
  have hF_disj_core (l : Qv.Q.S.κ) :
      Disjoint (Set.range (Qv.Q.S.whitney l).core) (sub24_foreignBodyNeckObs Qv l) := by
    refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · exact (Qv.body_foreign_whitney_clear m.1 l m.2).symm
    · exact (Qv.Q.puncture_avoids_whitney m.1).symm.mono_left
        (Set.subset_iUnion (fun k => Set.range (Qv.Q.S.whitney k).core) l)
    · rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ (hNeck | ⟨_, ⟨q, hq, rfl⟩, hEq⟩)
      · rcases sub24_exactContractionNeck_sub_body_union_punc Qv hLift m.1 hNeck with hB | hP
        · exact Set.disjoint_left.mp (Qv.body_foreign_whitney_clear m.1 l m.2) hB ⟨u, rfl⟩
        · exact Set.disjoint_left.mp (Qv.Q.puncture_avoids_whitney m.1)
            (Set.range_subset_iff.mpr (fun _ => Set.mem_range_self _) hP)
            (Set.mem_iUnion.mpr ⟨l, u, rfl⟩)
      · have hmem : (Qv.Q.cornerChart m.1).chart.scaledEmbed (swarmModelMeridianB.framing q) ∈
            Set.range (preparedCapFraming (Qv.Q.transverseSurface m.1) (extra05_capBIdx Qv m.1)) :=
          ⟨q, Qv.capB_matches_model_collar m.1 q hq.1⟩
        exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear m.1 (extra05_capBIdx Qv m.1))
          (hEq ▸ hmem) (Set.mem_iUnion.mpr ⟨l, u, rfl⟩)
  have hF_disj_col (l : Qv.Q.S.κ) :
      Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap) (sub24_foreignBodyNeckObs Qv l) := by
    refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · exact ((Qv.Q.transverse_full_collar_clear m.1 l).mono_left fun _ hx => Or.inl (Or.inl hx)).symm
    · exact (Qv.torusPuncture_collar_clear m.1 l).symm
    · rw [Set.disjoint_left]; rintro x hxCol (hNeck | ⟨_, ⟨q, hq, rfl⟩, hEq⟩)
      · rcases sub24_exactContractionNeck_sub_body_union_punc Qv hLift m.1 hNeck with hB | hP
        · exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear m.1 l) (Or.inl (Or.inl hB)) hxCol
        · exact Set.disjoint_left.mp (Qv.torusPuncture_collar_clear m.1 l) hP hxCol
      · have hmem : x ∈ (Qv.Q.transverseSurface m.1).carrier := by
          rw [← hEq, ← Qv.capB_matches_model_collar m.1 q hq.1]
          exact Qv.swarm_cap_range_sub_carrier m.1 (extra05_capBIdx Qv m.1)
            (by rw [Qv.capSmooth_eq]; exact ⟨q, rfl⟩)
        exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear m.1 l) hmem hxCol
  have hHalf_sub_col (l : Qv.Q.S.κ) (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
      (Qv.Q.S.whitney l).framing p ∈ Set.range (Qv.Q.S.outerCollar l).collarMap := by
    have hnorm : ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ = (1 / 2 : ℝ) * ‖(p.1 : Euc 2)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    let uHalf : ClosedD2 := ⟨(1 / 2 : ℝ) • (p.1 : Euc 2),
      mem_closedBall_zero_iff.mpr (by rw [hnorm]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])⟩
    let q : outerCollarAnnulus := ⟨(uHalf, p.2), by
      change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖; rw [hnorm]; linarith⟩
    have hq_le : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 := by
      change ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ ≤ 1 / 2; rw [hnorm]; nlinarith [mem_closedBall_zero_iff.mp p.1.2]
    have hpeq : preparedInnerHandle q hq_le = p := by
      apply Prod.ext
      · apply Subtype.ext; change (2 : ℝ) • ((1 / 2 : ℝ) • (p.1 : Euc 2)) = (p.1 : Euc 2)
        rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      · rfl
    exact ⟨q, by rw [Qv.Q.inner_match l q hq_le, hpeq]⟩
  have hEx_one (l : Qv.Q.S.κ) :
      ∃ (r₁ ρ_req : ℝ) (z_l : M),
        0 < r₁ ∧ r₁ < 1 / 2 ∧ 0 < ρ_req ∧ ρ_req ≤ 1 ∧
        (∀ p : StandardHandle, r₁ ≤ ‖(p.1 : Euc 2)‖ → (Qv.Q.S.whitney l).framing p ∉ sub24_foreignBodyNeckObs Qv l) ∧
        (∀ p : StandardHandle, ‖(p.2 : Euc 2)‖ ≤ ρ_req → (Qv.Q.S.whitney l).framing p ∉ sub24_foreignBodyNeckObs Qv l) ∧
        z_l ∈ Set.range (Qv.Q.S.whitney l).framing ∧
        (∀ k, z_l ∉ Set.range (Qv.Q.S.whitney k).core) ∧
        (∀ k, z_l ∉ Set.range (Qv.Q.S.outerCollar k).collarMap) ∧
        (∃ (u₁ : ClosedD2) (w₁ : ClosedD2),
          ‖(u₁ : Euc 2)‖ = r₁ ∧ 0 < ‖(w₁ : Euc 2)‖ ∧ ‖(w₁ : Euc 2)‖ ≤ ρ_req ∧
          (∀ j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).g,
            (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).radiusMax j <
              ‖(u₁ : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).u j‖) ∧
          z_l = (Qv.Q.S.whitney l).framing (u₁, w₁)) := by
    let B_F : Set StandardHandle := (Qv.Q.S.whitney l).framing ⁻¹' sub24_foreignBodyNeckObs Qv l
    have hBF_cpt : IsCompact B_F :=
      ((hF_cl l).preimage (Qv.Q.S.whitney l).framing.continuous).isCompact
    have h_rcol : ∃ r_col : ℝ, 0 < r_col ∧ r_col < 1 / 2 ∧
        ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc 2)‖ → p ∉ B_F := by
      by_cases hne : B_F.Nonempty
      · obtain ⟨pmax, hpmax, hmax⟩ := hBF_cpt.exists_isMaxOn hne
          (continuous_subtype_val.comp continuous_fst).norm.continuousOn
        have hlt : ‖(pmax.1 : Euc 2)‖ < 1 / 2 := by
          by_contra hge
          exact Set.disjoint_left.mp (hF_disj_col l) (hHalf_sub_col l pmax (not_lt.mp hge)) hpmax
        refine ⟨max (1 / 4) ((‖(pmax.1 : Euc 2)‖ + 1 / 2) / 2), by positivity,
          max_lt (by norm_num) (by linarith), fun p hp hpB => ?_⟩
        have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(pmax.1 : Euc 2)‖ := hmax hpB
        linarith [le_max_right (1 / 4 : ℝ) ((‖(pmax.1 : Euc 2)‖ + 1 / 2) / 2)]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1 / 4, by norm_num, by norm_num, fun p _ hpB => by rw [hne] at hpB; exact hpB⟩
    have h_rho : ∃ ρ_req : ℝ, 0 < ρ_req ∧ ρ_req ≤ 1 ∧
        ∀ p : StandardHandle, ‖(p.2 : Euc 2)‖ ≤ ρ_req → p ∉ B_F := by
      by_cases hne : B_F.Nonempty
      · obtain ⟨pmin, hpmin, hmin⟩ := hBF_cpt.exists_isMinOn hne
          (continuous_subtype_val.comp continuous_snd).norm.continuousOn
        have hpos : 0 < ‖(pmin.2 : Euc 2)‖ := by
          by_contra h0
          have hv0 : (pmin.2 : Euc 2) = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
          have hcore : (Qv.Q.S.whitney l).framing pmin ∈ Set.range (Qv.Q.S.whitney l).core := by
            refine ⟨pmin.1, ?_⟩; change (Qv.Q.S.whitney l).framing (pmin.1, ⟨0, _⟩) = _
            congr 1; exact Prod.ext rfl (Subtype.ext hv0.symm)
          exact Set.disjoint_left.mp (hF_disj_core l) hcore hpmin
        refine ⟨min (1 / 2) (‖(pmin.2 : Euc 2)‖ / 2), lt_min (by norm_num) (half_pos hpos),
          (min_le_left _ _).trans (by norm_num), fun p hp hpB => ?_⟩
        have hge : ‖(pmin.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ := hmin hpB
        linarith [min_le_right (1 / 2 : ℝ) (‖(pmin.2 : Euc 2)‖ / 2)]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1 / 2, by norm_num, by norm_num, fun p _ hpB => by rw [hne] at hpB; exact hpB⟩
    obtain ⟨r_col, hrcol0, hrcol12, hrc_ok⟩ := h_rcol
    obtain ⟨ρ_req, hρ0, hρ1, hρ_ok⟩ := h_rho
    let C := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l
    have hC_ne : (Finset.univ : Finset (Fin C.g)).Nonempty :=
      ⟨⟨0, C.hg⟩, Finset.mem_univ _⟩
    let M_punc : ℝ := Finset.univ.sup' hC_ne fun j => ‖C.u j‖ + C.radiusMax j
    have hMp_lt : M_punc < 1 / 2 := (Finset.sup'_lt_iff hC_ne).mpr fun j _ => C.half j
    let r₁ : ℝ := (max r_col M_punc + 1 / 2) / 2
    have hr1_gt_rc : r_col < r₁ := by dsimp [r₁]; linarith [le_max_left r_col M_punc, max_lt hrcol12 hMp_lt]
    have hr1_gt_Mp : M_punc < r₁ := by dsimp [r₁]; linarith [le_max_right r_col M_punc, max_lt hrcol12 hMp_lt]
    have hr1_pos : 0 < r₁ := lt_trans hrcol0 hr1_gt_rc
    have hr1_lt : r₁ < 1 / 2 := by dsimp [r₁]; linarith [max_lt hrcol12 hMp_lt]
    let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
      nlinarith [norm_nonneg e0]
    let u₁ : ClosedD2 := ⟨r₁ • e0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hr1_pos.le, he0, mul_one]; linarith)⟩
    have hu1_norm : ‖(u₁ : Euc 2)‖ = r₁ := by
      change ‖r₁ • e0‖ = r₁; rw [norm_smul, Real.norm_of_nonneg hr1_pos.le, he0, mul_one]
    have hu1_clear_punc : ∀ j : Fin C.g, C.radiusMax j < ‖(u₁ : Euc 2) - C.u j‖ := fun j => by
      have hle : ‖C.u j‖ + C.radiusMax j ≤ M_punc := Finset.le_sup' (fun i => ‖C.u i‖ + C.radiusMax i) (Finset.mem_univ j)
      have htri : ‖(u₁ : Euc 2)‖ ≤ ‖(u₁ : Euc 2) - C.u j‖ + ‖C.u j‖ := by
        simpa [sub_add_cancel] using norm_add_le ((u₁ : Euc 2) - C.u j) (C.u j)
      linarith [hu1_norm]
    have hu1_not_bad : u₁ ∉ Qv.Q.whitneyBad l := fun hbad => by
      obtain ⟨j, hj⟩ := C.hits u₁ hbad
      have h := hu1_clear_punc j
      rw [hj, sub_self, norm_zero] at h
      linarith [C.radiusMax_pos j]
    -- `core u₁` avoids all `outerCollar k` and all foreign `whitney k .core`:
    let B_ext : Set M :=
      (⋃ k : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar k).collarMap) ∪
      (⋃ k : {k : Qv.Q.S.κ // k ≠ l}, Set.range (Qv.Q.S.whitney k.1).core)
    have hBext_cl : IsClosed B_ext :=
      (Qv.Q.S.outerCollar_lf.isClosed_iUnion fun k =>
        (isCompact_range (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed).union
      (((Qv.Q.S.whitney_lf.subset fun k => (Qv.Q.S.whitney k).range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion fun k =>
        (isCompact_range (Qv.Q.S.whitney k.1).core.continuous).isClosed)
    have hcore_not_Bext : (Qv.Q.S.whitney l).core u₁ ∉ B_ext := by
      rintro (hCol | hFor)
      · rcases Set.mem_iUnion.mp hCol with ⟨k, q, hqEq⟩
        by_cases hkl : k = l
        · subst hkl
          by_cases hq12 : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2
          · rw [Qv.Q.inner_match k q hq12] at hqEq
            have hq2_ge : (1 / 2 : ℝ) ≤ ‖((preparedInnerHandle q hq12).1 : Euc 2)‖ := by
              change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • (q.1.1 : Euc 2)‖
              have hq14 : (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := q.2
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
            by_cases hv0 : ((preparedInnerHandle q hq12).2 : Euc 2) = 0
            · have hne_u : u₁ ≠ (preparedInnerHandle q hq12).1 := fun h => by
                rw [h] at hu1_norm; linarith
              have hcore_eq : (Qv.Q.S.whitney k).core u₁ =
                  (Qv.Q.S.whitney k).core (preparedInnerHandle q hq12).1 := by
                rw [← hqEq]
                change (Qv.Q.S.whitney k).framing (preparedInnerHandle q hq12) =
                  (Qv.Q.S.whitney k).framing ((preparedInnerHandle q hq12).1, ⟨0, _⟩)
                congr 1; exact Prod.ext rfl (Subtype.ext hv0)
              exact hu1_not_bad ⟨k, (preparedInnerHandle q hq12).1, fun h => hne_u (congrArg Prod.snd h), hcore_eq⟩
            · have hband : Qv.Q.bandStart k ≤ ‖((preparedInnerHandle q hq12).1 : Euc 2)‖ :=
                (Qv.Q.bandStart_lt_half k).le.trans hq2_ge
              have hpeq := Qv.Q.band_regular_injective k (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
                (preparedInnerHandle q hq12) (Or.inl rfl) (Or.inr hband) (Or.inr hv0) hqEq.symm
              exact hv0 (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq).symm
          · exact Qv.Q.central_core_clear k u₁ (by linarith [hu1_norm])
              ⟨q, (not_le.mp hq12).le, hqEq⟩
        · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear l k (Ne.symm hkl)) ⟨u₁, rfl⟩ ⟨q, hqEq⟩
      · rcases Set.mem_iUnion.mp hFor with ⟨⟨k, hkl⟩, y, hyEq⟩
        exact hu1_not_bad ⟨k, y, fun h => hkl (congrArg Prod.fst h).symm, hyEq.symm⟩
    -- Local injectivity of `(whitney l).framing` at `(u₁, 0)` + compactness away from `u₁`:
    obtain ⟨Uloc, hUloc_nhds, hUloc_inj⟩ :=
      (Qv.Q.S.whitney l).locally_injective (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨δ_loc, hδloc_pos, hδloc_sub⟩ := Metric.mem_nhds_iff.mp hUloc_nhds
    let K_far : Set M := (Qv.Q.S.whitney l).core '' {y : ClosedD2 | δ_loc / 2 ≤ dist y u₁}
    have hKfar_cl : IsClosed K_far :=
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.image
        (Qv.Q.S.whitney l).core.continuous).isClosed
    have hcore_not_Kfar : (Qv.Q.S.whitney l).core u₁ ∉ K_far := by
      rintro ⟨y, hy_far, hyEq⟩
      have hy_far' : δ_loc / 2 ≤ dist y u₁ := hy_far
      have hne : u₁ ≠ y := fun h => by rw [h, dist_self] at hy_far'; linarith
      exact hu1_not_bad ⟨l, y, fun h => hne (congrArg Prod.snd h), hyEq.symm⟩
    let U_open : Set M := (B_ext ∪ K_far)ᶜ
    have hU_open : IsOpen U_open := (hBext_cl.union hKfar_cl).isOpen_compl
    have hcore_mem : (Qv.Q.S.whitney l).core u₁ ∈ U_open := by
      rintro (h | h); exact hcore_not_Bext h; exact hcore_not_Kfar h
    have hcont_t : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        (Qv.Q.S.whitney l).framing (u₁, ⟨t.1 • e0, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg t.2.1, he0, mul_one]; exact t.2.2)⟩)) :=
      (Qv.Q.S.whitney l).framing.continuous.comp
        (continuous_const.prodMk ((continuous_subtype_val.smul continuous_const).subtype_mk _))
    have h0_mem : (Qv.Q.S.whitney l).framing (u₁, ⟨(0 : ℝ) • e0, mem_closedBall_zero_iff.mpr (by simp)⟩) ∈ U_open := by
      have hz0 : (⟨(0 : ℝ) • e0, mem_closedBall_zero_iff.mpr (by simp)⟩ : ClosedD2) =
          ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (zero_smul _ _)
      rw [hz0]; exact hcore_mem
    obtain ⟨δ_t, hδt_pos, hδt_sub⟩ := Metric.isOpen_iff.mp
      (hU_open.preimage hcont_t) ⟨0, left_mem_Icc.mpr zero_le_one⟩ h0_mem
    let t_l : ℝ := min (min ρ_req (δ_loc / 2)) (min (δ_t / 2) (1 / 2))
    have htl_pos : 0 < t_l := lt_min (lt_min hρ0 (half_pos hδloc_pos)) (lt_min (half_pos hδt_pos) (by norm_num))
    have htl_le_rho : t_l ≤ ρ_req := (min_le_left _ _).trans (min_le_left _ _)
    have htl_le_loc : t_l ≤ δ_loc / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have htl_le_dt : t_l ≤ δ_t / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have htl_le_1 : t_l ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
    let w₁ : ClosedD2 := ⟨t_l • e0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg htl_pos.le, he0, mul_one]; exact htl_le_1)⟩
    have hw1_norm : ‖(w₁ : Euc 2)‖ = t_l := by
      change ‖t_l • e0‖ = t_l; rw [norm_smul, Real.norm_of_nonneg htl_pos.le, he0, mul_one]
    let z_l : M := (Qv.Q.S.whitney l).framing (u₁, w₁)
    have hzl_U : z_l ∈ U_open :=
      hδt_sub (show dist (⟨t_l, htl_pos.le, htl_le_1⟩ : Set.Icc (0 : ℝ) 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩ < δ_t by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos htl_pos]; linarith)
    refine ⟨r₁, ρ_req, z_l, hr1_pos, hr1_lt, hρ0, hρ1,
      fun p hp => hrc_ok p (le_trans hr1_gt_rc.le hp), hρ_ok, ⟨(u₁, w₁), rfl⟩, ?_, ?_,
      ⟨u₁, w₁, hu1_norm, hw1_norm ▸ htl_pos, hw1_norm ▸ htl_le_rho, hu1_clear_punc, rfl⟩⟩
    · intro k hk
      by_cases hkl : k = l
      · subst hkl
        rcases hk with ⟨y, hyEq⟩
        by_cases hy_far : δ_loc / 2 ≤ dist y u₁
        · exact hzl_U (Or.inr ⟨y, hy_far, hyEq⟩)
        · push Not at hy_far
          have hmem1 : (u₁, w₁) ∈ Uloc := hδloc_sub (by
            rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            change dist (w₁ : Euc 2) 0 < δ_loc; rw [dist_zero_right, hw1_norm]; linarith)
          have hmem2 : (y, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ Uloc := hδloc_sub (by
            rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; linarith)
          have hpeq := hUloc_inj hmem1 hmem2 hyEq.symm
          have hw0 : (w₁ : Euc 2) = 0 := congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq
          rw [hw0, norm_zero] at hw1_norm; linarith
      · exact hzl_U (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hkl⟩, hk⟩)))
    · intro k hk; exact hzl_U (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hk⟩)))
  choose r₁ ρ_req z_l hr1_pos hr1_lt hρ_pos hρ_le1 hr1_ok hρ_ok hzl_mem hzl_whit hzl_col hzl_witness using hEx_one
  let Z_probe : Set M := ⋃ l : Qv.Q.S.κ, {z_l l}
  have hZp_cl : IsClosed Z_probe :=
    (Qv.Q.S.whitney_lf.subset fun l => Set.singleton_subset_iff.mpr (hzl_mem l)).isClosed_iUnion fun _ => isClosed_singleton
  have hThin_lt (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (hS1 : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) Z_probe) (l : Qv.Q.S.κ) :
      thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * r₁ l) < ρ_req l := by
    obtain ⟨u₁, w₁, hu1_n, hw1_pos, hw1_le, hu1_punc, hzl_eq⟩ := hzl_witness l
    by_contra hge; push Not at hge
    set s_r1 : ℝ := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * r₁ l)
    have hsr1_pos : 0 < s_r1 := lt_of_lt_of_le (hρ_pos l) hge
    let w_pre : ClosedD2 := ⟨s_r1⁻¹ • (w₁ : Euc 2), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsr1_pos.le)]
      have h1 : s_r1⁻¹ * ‖(w₁ : Euc 2)‖ ≤ s_r1⁻¹ * s_r1 :=
        mul_le_mul_of_nonneg_left (hw1_le.trans hge) (inv_nonneg.mpr hsr1_pos.le)
      rwa [inv_mul_cancel₀ hsr1_pos.ne'] at h1)⟩
    have hzl_in_base : z_l l ∈ S1.B.swarmRetainedBase S1.ρ l := by
      refine ⟨handleToEuc4 (u₁, w_pre), ⟨(u₁, w_pre), fun j => ?_, rfl⟩, ?_⟩
      · exact le_of_lt (((S1.δ l).2 j).2.trans_lt (hu1_punc j))
      · rw [hzl_eq]
        change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 (u₁, w_pre))) = _
        have hprep : preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 (u₁, w_pre)) = handleToEuc4 (u₁, w₁) := by
          simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
            handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hu1_n]
          congr 1; ext <;> simp [w_pre, s_r1, smul_smul, mul_inv_cancel₀ hsr1_pos.ne']
        rw [hprep, (Qv.Q.S.whitney l).extMap_eq]
    exact Set.disjoint_left.mp (hS1 l) hzl_in_base (Set.mem_iUnion.mpr ⟨l, Set.mem_singleton _⟩)
  have hHandle_clear (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (hS1 : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) Z_probe) (l : Qv.Q.S.κ) (p : StandardHandle) :
      (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∉ sub24_foreignBodyNeckObs Qv l := by
    let s : ℝ := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
    have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
    have hs0 : 0 ≤ s := le_trans (S1.ρ l).2.1.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)])⟩)
    have hFeq : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = (Qv.Q.S.whitney l).framing q := by
      change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p)) = _
      have hprep : preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) = handleToEuc4 q := by
        simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
          handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ext <;> simp [q, s, smul_smul]
      rw [hprep, (Qv.Q.S.whitney l).extMap_eq]
    rw [hFeq]
    by_cases hp : r₁ l ≤ ‖(p.1 : Euc 2)‖
    · exact hr1_ok l q hp
    · have hle : ‖(p.1 : Euc 2)‖ ≤ r₁ l := (not_le.mp hp).le
      have hmono : s ≤ thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * r₁ l) :=
        sub24_thinNormalScale_mono hρ1 (by linarith [(S1.B.a_room l).2]) (by linarith)
      have hlt := hThin_lt S1 hS1 l
      have hqn : ‖(q.2 : Euc 2)‖ ≤ ρ_req l := by
        change ‖s • (p.2 : Euc 2)‖ ≤ ρ_req l
        rw [norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]
      exact hρ_ok l q hqn
  exact ⟨{
    Z_probe := Z_probe
    hClosed := hZp_cl
    hDisj_whitney := fun k => disjoint_iUnion_right.mpr fun l =>
      Set.disjoint_singleton_right.mpr (hzl_whit l k)
    hDisj_collar := fun k => disjoint_iUnion_right.mpr fun l =>
      Set.disjoint_singleton_right.mpr (hzl_col l k)
    hForce_retBase := fun S1 hS1 l => by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact hHandle_clear S1 hS1 l p
    hForce_localFill := fun S1 hS1 l j => by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact hHandle_clear S1 hS1 l p
  }⟩

end ForeignBaseProbe

/-! ## Section 4: Tight `Slab`-Cleared Native Fillings at `sub24_r1SlabQuarter` (`= extra05_r1WhitRadius / 48`) -/

section TightSlabClearedFills

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Tight native-scale simultaneous filling + 5-face `Slab(k)` cup retraction at
**`sub24_r1SlabQuarter η_fill`** (`= extra05_r1SlabClearRadius / 4 = extra05_r1WhitRadius / 48`),
leaving ample slack (`1/48 + 2/144 = 5/144 < 1/12`) for Round-1 Whitney tubing at `extra05_r1SlabClearRadius`
and simultaneous cap separation at **`extra05_r1WhitRadius`**! -/
theorem sub24_slabClear_nativeFill_r1SlabQuarter
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε),
        ∃ (pair : ∀ a b : F.Idx,
            SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill) Qv.Q.bodyObstacle_v4
              (F.cap a).disc.core (F.cap b).disc.core
              {p : ClosedD2 × ClosedD2 | (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
              (fun p => manifoldTransverseSign4D P.orient
                (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
          (Z_fill_slab : Set M),
          IsClosed Z_fill_slab ∧
          Disjoint Z_fill_slab (extra05_bodyAndNeckSlabObs Qv) ∧
          (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
              (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
              (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
            ∃ D' : C(ClosedD2, M),
              (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
                whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                  p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                  ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
              Set.range D' ⊆ Z_fill_slab ∧
              HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D')) := by
  classical
  have hEx := hFull.toV6AttackExtra
  obtain ⟨ε, hε, hThresh⟩ :=
    SwarmV5.swarm_v4_simultaneous_parallel_subcap_filled Qv (sub24_r1PreSlabQuarter η_fill)
      (sub24_twoRoundEta_le_chain3_preSlabQuarter η_fill)
  refine ⟨ε, hε, fun F => ?_⟩
  let S_ab (a b : F.Idx) : Set (ClosedD2 × ClosedD2) :=
    {p : ClosedD2 × ClosedD2 | (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
      (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
  let pair (a b : F.Idx) := Classical.choice
    (hThresh (F.label a) (F.label b) (F.sgn a) (F.sgn b)
      (F.offset_le a) (F.offset_le b) (F.width_pos a) (F.width_pos b)
      (F.width_le a) (F.width_le b) (F.offset_lt a) (F.offset_lt b))
  have hSlab_disj_bodyObs (k : Qv.Q.S.κ) :
      Disjoint (v6attack_capBOuterSlab Qv k \ (Qv.Q.transverseSurface k).body.thickening)
        Qv.Q.bodyObstacle_v4 := by
    rw [Set.disjoint_left]; rintro x ⟨⟨_, ⟨p, ⟨hp_half, _⟩, rfl⟩, rfl⟩, hxNotBody⟩ hxObs
    have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈
        Set.range (preparedCapFraming (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)) :=
      ⟨p, Qv.capB_matches_model_collar k p hp_half⟩
    rcases hxObs with (hK | hCol) | hBP
    · rcases hmem with ⟨q, hq⟩; rw [← Qv.capSmooth_eq k (extra05_capBIdx Qv k)] at hq
      exact Set.disjoint_left.mp (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.disjoint_K ⟨q, hq⟩ hK
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear k m)
        (Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, hmem⟩))
        (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hBP with ⟨m, hB | hP⟩
      · by_cases hkm : k = m
        · subst hkm; exact hxNotBody hB
        · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k m hkm (extra05_capBIdx Qv k)) hmem hB
      · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k m (extra05_capBIdx Qv k)) hmem hP
  have hRetract (a b : F.Idx) (p : S_ab a b) :
      ∃ D' : C(ClosedD2, M),
        (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
        (∀ m, Disjoint (Set.range D') (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
        Disjoint (Set.range D') Qv.Q.bodyObstacle_v4 ∧
        HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D') := by
    obtain ⟨D, hD_bdry, hD_obs, hD_sm⟩ := (pair a b).fill p
    have hx₁ : ‖(p.1.1 : Euc 2)‖ < 1 / 2 := f3s2_selectedParSubcap_hit_lt_half hEx F p.2.1 p.2.2
    have hy₁ : ‖(p.1.2 : Euc 2)‖ < 1 / 2 :=
      f3s2_selectedParSubcap_hit_lt_half hEx F (Ne.symm p.2.1) p.2.2.symm
    have hx₂ : ‖(((pair a b).inv p).1.1 : Euc 2)‖ < 1 / 2 :=
      f3s2_selectedParSubcap_hit_lt_half hEx F ((pair a b).inv p).2.1 ((pair a b).inv p).2.2
    have hy₂ : ‖(((pair a b).inv p).1.2 : Euc 2)‖ < 1 / 2 :=
      f3s2_selectedParSubcap_hit_lt_half hEx F (Ne.symm ((pair a b).inv p).2.1) ((pair a b).inv p).2.2.symm
    have hD_bdry_slab (k : Qv.Q.S.κ) :
        Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k) := by
      have heq : (D ∘ boundaryS1ToD2 : BoundaryS1 → M) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) := funext hD_bdry
      rw [heq]
      have hInner_disj (c : F.Idx) :
          Disjoint ((F.cap c).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
            (v6attack_capBOuterSlab Qv k) := by
        rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
        let off_c : ClosedD2 := ⟨swarmCapOffset (F.offset c),
          mem_closedBall_zero_iff.mpr (by rw [swarmCapOffset_norm]; linarith [F.offset_le c])⟩
        let u_p : ClosedD2 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, mem_closedBall_zero_iff.mpr
          (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2)⟩
        have hfc : (F.cap c).disc.core u =
            (Qv.capSmooth (F.label c).1 (F.label c).2).disc.framing (u_p, off_c) := by
          change (F.cap c).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [← (F.cap c).disc.extMap_eq, ← (Qv.capSmooth (F.label c).1 (F.label c).2).disc.extMap_eq]
          exact (Qv.capSmooth (F.label c).1 (F.label c).2).swarm_parallel_coreMap_eq_v5
            (F.sgn c) (F.offset_le c) (F.width_pos c) (F.width_le c) u.1
        have hu_p_lt : ‖(u_p : Euc 2)‖ < 1 / 2 := by
          change ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖ < 1 / 2; rw [norm_swarmPuncDiskDiffeo2D]; exact hu
        have hjb : (F.label c).2 =
            if (F.label c).2.isRight then extra05_capBIdx Qv (F.label c).1 else extra05_capAIdx Qv (F.label c).1 := by
          rcases (F.label c).2 with i | i <;> simp only [Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte]
          · congr 1; apply Fin.ext; have hi : i.val < 1 := Qv.Q.genus_one (F.label c).1 ▸ i.2; simp only [Fin.val_cast, Fin.val_zero]; omega
          · congr 1; apply Fin.ext; have hi : i.val < 1 := Qv.Q.genus_one (F.label c).1 ▸ i.2; simp only [Fin.val_cast, Fin.val_zero]; omega
        rw [hfc] at hEq
        exact hFull.cap_outer_meridian_disj (F.label c).1 k (F.label c).2.isRight true (u_p, off_c)
          (Or.inr hu_p_lt) ⟨_, ⟨q, hq.1, rfl⟩,
            hEq.trans (congrArg (fun j => (Qv.capSmooth (F.label c).1 j).disc.framing (u_p, off_c)) hjb)⟩
      have hseg_lt : ∀ {u₁ u₂ : ClosedD2} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          ‖(u₁ : Euc 2)‖ < 1 / 2 → ‖(u₂ : Euc 2)‖ < 1 / 2 →
          ‖(closedD2Seg u₁ u₂ t ht0 ht1 : Euc 2)‖ < 1 / 2 := fun {u₁ u₂ t} ht0 ht1 h1 h2 => by
        change ‖(1 - t) • (u₁ : Euc 2) + t • (u₂ : Euc 2)‖ < 1 / 2
        calc ‖(1 - t) • (u₁ : Euc 2) + t • (u₂ : Euc 2)‖
            ≤ ‖(1 - t) • (u₁ : Euc 2)‖ + ‖t • (u₂ : Euc 2)‖ := norm_add_le _ _
          _ = (1 - t) * ‖(u₁ : Euc 2)‖ + t * ‖(u₂ : Euc 2)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < (1 - t) * (1 / 2) + t * (1 / 2) := by
              by_cases ht : t = 0
              · subst ht; linarith
              · have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
                nlinarith
          _ = 1 / 2 := by ring
      rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ hSl
      simp only [whitneySegLoop, ContinuousMap.coe_mk] at hSl
      split_ifs at hSl
      · exact Set.disjoint_left.mp (hInner_disj a)
          ⟨closedD2Seg p.1.1 ((pair a b).inv p).1.1 _ _ _, hseg_lt _ _ hx₁ hx₂, rfl⟩ hSl
      · exact Set.disjoint_left.mp (hInner_disj b)
          ⟨closedD2Seg p.1.2 ((pair a b).inv p).1.2 _ _ _, hseg_lt _ _ hy₁ hy₂, rfl⟩ hSl
    obtain ⟨D', hbd, hclr, hobs, hsm⟩ :=
      v6attack_disc_clear_all_neckAndSlabs Qv hLift hEx Qv.swarm_bodyObstacle_v4_closed Subset.rfl
        hSlab_disj_bodyObs (fun t => (sub24_preSlabQuarter_eq_chain3_slabQuarter η_fill t).le)
        (sub24_pieceTwoRound_le_chain3_slabQuarter η_fill)
        D hD_obs hD_bdry_slab hD_sm
    exact ⟨D', fun z => (hbd z).trans (hD_bdry z), hclr, hobs, hsm⟩
  choose D'_ab hD'_bdry hD'_ns hD'_obs hD'_sm using hRetract
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let U'_pair (ab : F.Idx × F.Idx) : Set M := ⋃ p : S_ab ab.1 ab.2, Set.range (D'_ab ab.1 ab.2 p)
  have hCap_sub_car (a : F.Idx) :
      Set.range (F.cap a).disc.core ⊆ (Qv.Q.transverseSurface (F.label a).1).carrier :=
    ((F.cap a).disc.range_core_subset.trans
      ((Qv.capSmooth (F.label a).1 (F.label a).2).swarmParSubCap_range_subset
        (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a))).trans
      (Qv.swarm_cap_range_sub_carrier (F.label a).1 (F.label a).2)
  have hD'_meets_car (a b : F.Idx) (p : S_ab a b) :
      (Set.range (D'_ab a b p) ∩ (Qv.Q.transverseSurface (F.label a).1).carrier).Nonempty := by
    refine ⟨D'_ab a b p (boundaryS1ToD2 basePointS1), ⟨boundaryS1ToD2 basePointS1, rfl⟩, ?_⟩
    rw [hD'_bdry a b p basePointS1]
    have h0 : (basePointS1 : Euc 2) 1 = 0 := rfl
    have h1 : (basePointS1 : Euc 2) 0 = 1 := rfl
    have heq : whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
        p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) basePointS1 =
        (F.cap a).disc.core p.1.1 := by
      simp only [whitneySegLoop, ContinuousMap.coe_mk, h0, le_refl, ↓reduceIte]
      congr 1; apply Subtype.ext; simp [closedD2Seg, h1]
    rw [heq]; exact hCap_sub_car a ⟨p.1.1, rfl⟩
  have hFin_b (a : F.Idx) : {b : F.Idx | (S_ab a b).Nonempty}.Finite := by
    have hFin_k : {k : Qv.Q.S.κ |
        ((Qv.Q.transverseSurface (F.label a).1).carrier ∩
          (Qv.Q.transverseSurface k).carrier).Nonempty}.Finite := by
      choose U hU_nhds hU_fin using fun x => Qv.Q.transverse_lf x
      obtain ⟨s, hs⟩ := (Qv.Q.transverseSurface (F.label a).1).isCompact_carrier.elim_nhds_subcover U
        (fun x _ => hU_nhds x)
      refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
      rintro k ⟨y, hy1, hy2⟩
      obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hs.2 hy1)
      exact mem_biUnion hx ⟨y, hy2, hyU⟩
    refine (hFin_k.biUnion fun k _ => F.finite_fiber k).subset ?_
    rintro b ⟨p, hp⟩
    exact mem_biUnion ⟨(F.cap a).disc.core p.1, hCap_sub_car a ⟨p.1, rfl⟩,
      hp.2 ▸ hCap_sub_car b ⟨p.2, rfl⟩⟩ rfl
  let U'_k (k : Qv.Q.S.κ) : Set M :=
    ⋃ (a : {a : F.Idx // (F.label a).1 = k}),
      ⋃ (b : {b : F.Idx // (S_ab a.1 b).Nonempty}), U'_pair (a.1, b.1)
  have hUk_cpt (k : Qv.Q.S.κ) : IsCompact (U'_k k) := by
    have : Finite {a : F.Idx // (F.label a).1 = k} := (F.finite_fiber k).to_subtype
    refine isCompact_iUnion fun a => ?_
    have : Finite {b : F.Idx // (S_ab a.1 b).Nonempty} := (hFin_b a.1).to_subtype
    refine isCompact_iUnion fun b => ?_
    have : Finite (S_ab a.1 b.1) := (pair a.1 b.1).finite.to_subtype
    exact isCompact_iUnion fun p => isCompact_range (D'_ab a.1 b.1 p).continuous
  have hUk_lf : LocallyFinite U'_k := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (sub24_r1SlabQuarter η_fill) R
    refine ⟨R + C, fun k x hx hxr => ?_⟩
    rcases mem_iUnion.mp hx with ⟨a, ha⟩
    rcases mem_iUnion.mp ha with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨p, hp⟩
    obtain ⟨y, hyD, hyCar⟩ := hD'_meets_car a.1 b.1 p
    have hd := (hD'_sm a.1 b.1 p x hp y hyD).le.trans (hC _ hxr)
    have hd' : |(r x).1 - (r y).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
    exact ⟨y, a.2 ▸ hyCar, by linarith [(abs_le.mp hd').1]⟩
  refine ⟨pair, ⋃ k : Qv.Q.S.κ, U'_k k, hUk_lf.isClosed_iUnion fun k => (hUk_cpt k).isClosed,
    Disjoint.union_right
      (disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
        disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p => hD'_obs a.1 b.1 p)
      (disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
        disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p =>
          disjoint_iUnion_right.mpr fun m => hD'_ns a.1 b.1 p m),
    fun a b p => ⟨D'_ab a b p, hD'_bdry a b p, ?_, hD'_sm a b p⟩⟩
  have hne : (S_ab a b).Nonempty := ⟨p.1, p.2⟩
  exact (subset_iUnion (fun p' : S_ab a b => Set.range (D'_ab a b p')) p).trans
    ((subset_iUnion (fun b' : {b' : F.Idx // (S_ab a b').Nonempty} => U'_pair (a, b'.1)) ⟨b, hne⟩).trans
      ((subset_iUnion (fun a' : {a' : F.Idx // (F.label a').1 = (F.label a).1} =>
          ⋃ (b' : {b' : F.Idx // (S_ab a'.1 b').Nonempty}), U'_pair (a'.1, b'.1)) ⟨a, rfl⟩).trans
        (subset_iUnion U'_k (F.label a).1)))

end TightSlabClearedFills

#print axioms sub24_pieceTwoRound_le_chain3_preSlab2
#print axioms sub24_isClosed_stage4Obs
#print axioms sub24_outwardCaps_uncond
#print axioms sub24_exists_foreignBaseProbe
#print axioms sub24_slabClear_nativeFill_r1SlabQuarter

end Poincare4DModern.Core
