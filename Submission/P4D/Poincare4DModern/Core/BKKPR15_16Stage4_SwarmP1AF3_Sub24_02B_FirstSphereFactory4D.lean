import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_01_OutwardCapsAndProbe4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_02A_BdySlideDiffeo4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01_SecondSphereFactory4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.4` — Round-1 First Contraction Sphere Factory
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_02B_FirstSphereFactory4D`)

Constructs the unconditional Round-1 first contraction sphere family `S_m` (BKKPR Prop. 16.2,
Figs. 16.9–16.10) at radius `chainControlRadius (extra05_r1PreSlabRadius η_fill) 2`
(`= extra05_r1PreSlabRadius η_fill / 8`), aligned 100% with locked `V0_01B` (`v0Stage4Obs`,
`v0ModelArchedCrescent`) and `Sub24_01`/`Sub24_02A`:

1. **`sub24_Ksup_union Qv`** (Section 1):
   Closed locally-finite union `⋃ m, C_m.scaledEmbed '' sub24_Ksup_model`, proved disjoint from
   all Whitney cores `(Qv.Q.S.whitney l).core`, all outer collars `(Qv.Q.S.outerCollar l).collarMap`,
   `stage3WhitneyObstacle P Qv.Q.S.F'`, and all parallel copies `swarmLiftParTorus`. Adding it to
   Stage-1's `Z_extra` (alongside `oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe`) ensures that every
   `Z_extra`-clear Stage-1 handoff `S1` keeps all Stage-1 tori, all retained bases, and all closed
   `.localFill` balls outside `sub24_Ksup_union Qv`, so `sub24ChartAngSlide` fixes them pointwise!
2. **Algebraic Separation under `v0Scale1 δ ∘ sub24AngSlide`** (Section 2):
   For every `z ∈ v0ModelExactNeck ∪ v0ModelOuterSlab`, proves `v0Scale1 δ (sub24AngSlide z)` avoids:
   - `v0ModelNeckAndSlab` (exact neck + outer slab),
   - `b_A m` (`‖snd‖ ≤ 1 < ‖snd(b_A)‖`),
   - ALL `swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D` (`0 < α ≤ 1/200, 0 < ρ ≤ α/8`), and
   - locked `V0_01B`'s `v0ModelArchedCrescent`!
   Combined with `Sub24_02A`'s `sub24AngSlide_neckAndContractionSlab_disj_bdyB`, `S_m` avoids
   full `v0Stage4Obs Qv` (including BOTH `b_A m` AND `b_B m`!).
3. **Round-1 Single-Sphere Builder & Unconditional Family `Sub24FirstSphereFamily`** (Sections 3–4):
   Composes `exists_capB_twoStep_slabThin` (`V0_01A`, with `Z_ns = exactNeckAndSlab m ∪ swarmClosedTorusCarrier m`)
   + `SwarmV5.exists_swarmRound2_exact_contraction_of_capB` at `η_sph := extra05_r1PreSlabRadius η_fill`
   + `sub24ChartAngSlide_exists` (`Sub24_02A`)
   + `v0ChartPush_diffeo` (`V0_01A`)
   + `v0_exists_normalShrink_hasControlDiameter` & `v0_shifted_hit_transverse` (`V0_01`),
   yielding `sub24_exists_firstSphereFamily_uncond`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: Closed `sub24_Ksup_union Qv` & Stage-1 Closedness Helpers -/

section Sub24KsupUnionAndStage1Closed

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global union of compact angular-slide support cores `sub24_Ksup_model` across all Stage-3 corner charts. -/
def sub24_Ksup_union
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ m : Qv.Q.S.κ, (Qv.Q.cornerChart m).chart.scaledEmbed '' sub24_Ksup_model

lemma sub24_Ksup_image_subset_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    (Qv.Q.cornerChart m).chart.scaledEmbed '' sub24_Ksup_model ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
    ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (sub24_Ksup_model_subset_ball2 hz)), rfl⟩

lemma sub24_isCompact_Ksup_image
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    IsCompact ((Qv.Q.cornerChart m).chart.scaledEmbed '' sub24_Ksup_model) :=
  sub24_Ksup_model_isCompact.image_of_continuousOn
    (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
      fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (sub24_Ksup_model_subset_ball2 hz)))

lemma sub24_isClosed_Ksup_union
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    IsClosed (sub24_Ksup_union Qv) :=
  (Qv.swarm_corner_balls_lf.subset (sub24_Ksup_image_subset_imgBall Qv)).isClosed_iUnion
    fun m => (sub24_isCompact_Ksup_image Qv m).isClosed

/-- Every point `z ∈ sub24_Ksup_model` has `0 < z 0` and `0 < z 1`, hence `z ∉ ModelWhitneyQuarter`. -/
lemma sub24_Ksup_model_coords_pos {z : Euc4} (hz : z ∈ sub24_Ksup_model) :
    0 < z 0 ∧ 0 < z 1 ∧ z ∉ DiffTop.ModelWhitneyQuarter := by
  obtain ⟨hr1, _, _, hz0, hz1, hzlt, hdev⟩ := hz
  have hz0_pos : 0 < z 0 := by
    by_contra hle
    have h0 : z 0 = 0 := le_antisymm (not_lt.mp hle) hz0
    have h1 : z 1 = 0 := le_antisymm (h0 ▸ hzlt) hz1
    have hsq : ‖euc4FstCLM z‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4ToEuc2Prod, h0, h1]
    rw [hr1] at hsq; norm_num at hsq
  have hdev_lt : sub24_shiftDev (1 / 8) < 1 / 16 := by linarith [sub24_shiftDev_bounds.2.2]
  have harc_pos : 0 < Real.arctan (z 1 / z 0) := by
    have hb := abs_le.mp hdev; linarith
  have hz1_pos : 0 < z 1 := by
    have hdiv : 0 < z 1 / z 0 := Real.arctan_pos.mp harc_pos
    exact (div_pos_iff_of_pos_right hz0_pos).mp hdiv
  exact ⟨hz0_pos, hz1_pos, fun hQ => by linarith [hQ.2.1]⟩

/-- Every image `(C_m.scaledEmbed '' sub24_Ksup_model)` lies inside `body.thickening m ∪ exactNeckAndSlab m`. -/
lemma sub24_Ksup_image_subset_body_union_outerSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) (m : Qv.Q.S.κ) :
    (Qv.Q.cornerChart m).chart.scaledEmbed '' sub24_Ksup_model ⊆
      (Qv.Q.transverseSurface m).body.thickening ∪
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelOuterSlab) := by
  rintro _ ⟨z, hz, rfl⟩
  rcases sub24_Ksup_subset_modelBody_union_outerSlab hz with hB | hS
  · left; rw [hLift.body_thickening_eq m]; exact ⟨z, hB, rfl⟩
  · right; exact ⟨z, hS, rfl⟩

lemma sub24_Ksup_union_disj_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.whitney l).core) (sub24_Ksup_union Qv) := by
  refine disjoint_iUnion_right.mpr fun m => Set.disjoint_left.mpr fun x hxW ⟨z, hzK, hzEq⟩ => ?_
  rcases sub24_Ksup_subset_modelBody_union_outerSlab hzK with hB | hS
  · have hcar : x ∈ Qv.swarmClosedTorusCarrier m :=
      Or.inl (by rw [hLift.body_thickening_eq m]; exact ⟨z, hB, hzEq⟩)
    by_cases hlm : l = m
    · subst hlm
      obtain ⟨w, ⟨hwQ, hw4⟩, hwEq⟩ := Qv.body_own_whitney_model l ⟨hxW, hcar⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (sub24_Ksup_model_subset_ball2 hzK))
      have hzw : z = w := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn
        (Qv.Q.cornerChart l).scale_four.le hz4 hw4 (hzEq.trans hwEq.symm)
      exact (sub24_Ksup_model_coords_pos hzK).2.2 (hzw ▸ hwQ)
    · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l (Ne.symm hlm))
        hcar hxW
  · rcases hS with ⟨p, ⟨hp_half, _⟩, rfl⟩
    have hcapB_collar : ∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
        (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.framing q =
          (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q) := fun q hq => by
      rw [Qv.capSmooth_eq m (extra05_capBIdx Qv m)]
      exact Qv.capB_matches_model_collar m q hq
    have hclr := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m
      (Qv.capSmooth m (extra05_capBIdx Qv m)) hcapB_collar
    have hx_mem : x ∈ (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.framing ''
        {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖} :=
      ⟨p, hp_half, (hcapB_collar p hp_half).trans hzEq⟩
    exact Set.disjoint_left.mp hclr hx_mem (Or.inr (Set.mem_iUnion.mpr ⟨l, hxW⟩))

lemma sub24_Ksup_union_disj_collar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap) (sub24_Ksup_union Qv) := by
  refine disjoint_iUnion_right.mpr fun m => Set.disjoint_left.mpr fun x hxC ⟨z, hzK, hzEq⟩ => ?_
  rcases sub24_Ksup_subset_modelBody_union_outerSlab hzK with hB | hS
  · have hcar : x ∈ Qv.swarmClosedTorusCarrier m :=
      Or.inl (by rw [hLift.body_thickening_eq m]; exact ⟨z, hB, hzEq⟩)
    exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m l) hcar hxC
  · rcases hS with ⟨p, ⟨hp_half, _⟩, rfl⟩
    have hcapB_collar : ∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
        (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.framing q =
          (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q) := fun q hq => by
      rw [Qv.capSmooth_eq m (extra05_capBIdx Qv m)]
      exact Qv.capB_matches_model_collar m q hq
    have hclr := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m
      (Qv.capSmooth m (extra05_capBIdx Qv m)) hcapB_collar
    have hx_mem : x ∈ (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.framing ''
        {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖} :=
      ⟨p, hp_half, (hcapB_collar p hp_half).trans hzEq⟩
    exact Set.disjoint_left.mp hclr hx_mem (Or.inl (Set.mem_iUnion.mpr ⟨l, hxC⟩))

lemma sub24_Ksup_union_disj_stage3Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    Disjoint (sub24_Ksup_union Qv) (stage3WhitneyObstacle P Qv.Q.S.F') := by
  refine disjoint_iUnion_left.mpr fun m => Set.disjoint_left.mpr fun x ⟨z, hzK, hzEq⟩ hxK => ?_
  rcases sub24_Ksup_subset_modelBody_union_outerSlab hzK with hB | hS
  · have hmem : x ∈ (Qv.Q.transverseSurface m).body.thickening := by
      rw [hLift.body_thickening_eq m]; exact ⟨z, hB, hzEq⟩
    exact Set.disjoint_left.mp (Qv.Q.transverseSurface m).body.disjoint_K hmem hxK
  · rcases hS with ⟨p, ⟨hp_half, _⟩, rfl⟩
    have hmem : x ∈ Set.range (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.framing :=
      ⟨p, by rw [Qv.capSmooth_eq m (extra05_capBIdx Qv m), Qv.capB_matches_model_collar m p hp_half]; exact hzEq⟩
    exact Set.disjoint_left.mp (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.disjoint_K hmem hxK

lemma sub24_Ksup_model_disj_parTorus
    (sgn : Bool) {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    Disjoint sub24_Ksup_model (swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]; rintro z hzK ⟨w, hw, rfl⟩
  have h1 := (swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hw).2.2.2.2
  linarith [hzK.1]

/-- Stage-1 thickenings `(S1.T k).stage.toThickened.thickening` are locally finite without needing `S2_r1`. -/
lemma sub24_stage1_thickening_lf
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    LocallyFinite (fun k : Qv.Q.S.κ => (S1.T k).stage.toThickened.thickening) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.S.whitney_lf ?_
  intro R
  obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic (stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill)) R
  refine ⟨R + L, fun k x hx hxr => ?_⟩
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  let y := (Qv.Q.S.b_W k).map p₀
  have hy_T : y ∈ (S1.T k).stage.toThickened.thickening :=
    (S1.T k).stage.toThickened.bdry_subset ⟨p₀, rfl⟩
  have hy_w : y ∈ Set.range (Qv.Q.S.whitney k).framing :=
    ⟨p₀.1, (Qv.Q.S.whitney k).agrees_boundary p₀⟩
  have hd := (S1.stage1_small_capSep k x hx y hy_T).le.trans (hL _ hxr)
  have hd' : |(r x).1 - (r y).1| ≤ L := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
  exact ⟨y, hy_w, by linarith [(abs_le.mp hd').1]⟩

private lemma sub24_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
    ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  refine (hcl.isCompact.prod isCompact_univ).image ?_
  unfold torusThickMap
  exact euc2ProdToEuc4CLM.continuous.comp
    (((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
     ((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))

lemma sub24_isClosed_allStage1Tori
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (⋃ l : Qv.Q.S.κ, ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D) := by
  have hlf : LocallyFinite (fun l : Qv.Q.S.κ =>
      ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    (sub24_stage1_thickening_lf S1).subset fun l x hx => by
      rw [S1.stage1_thickening_eq l]; exact Or.inr hx
  refine hlf.isClosed_iUnion fun l => isClosed_iUnion_of_finite fun j => ?_
  have hcont : ContinuousOn ((S1.t l).torusMap j) modelPuncturedTorus4D :=
    ((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j)
  exact (sub24_isCompact_modelPuncturedTorus4D.image_of_continuousOn hcont).isClosed

lemma sub24_thinnedHandle_mem_whitney_range
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) (p : StandardHandle) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ Set.range (Qv.Q.S.whitney l).framing := by
  let s : ℝ := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
  have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
  have hs0 : 0 ≤ s := le_trans (S1.ρ l).2.1.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩)
  refine ⟨q, ?_⟩
  have hprep : preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) = handleToEuc4 q := by
    simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
      handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ext <;> simp [q, s, smul_smul]
  change (Qv.Q.S.whitney l).framing q = (Qv.Q.S.whitney l).extMap _
  rw [hprep, (Qv.Q.S.whitney l).extMap_eq q]

lemma sub24_isClosed_foreignRetBase
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (m : Qv.Q.S.κ) :
    IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ m}, S1.B.swarmRetainedBase S1.ρ l.1) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hlf : LocallyFinite (fun l : {l : Qv.Q.S.κ // l ≠ m} => S1.B.swarmRetainedBase S1.ρ l.1) :=
    (Qv.Q.S.whitney_lf.comp_injective Subtype.val_injective).subset fun l => by
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
      exact sub24_thinnedHandle_mem_whitney_range S1 l.1 p
  refine hlf.isClosed_iUnion fun l => ?_
  have hcl : IsClosed {p : StandardHandle | ∀ j : Fin (S1.C l.1).g, (S1.δ l.1).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l.1).u j‖} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hcont : ContinuousOn (fun p : StandardHandle => (S1.B.base l.1).F (S1.ρ l.1) (handleToEuc4 p))
      {p : StandardHandle | ∀ j : Fin (S1.C l.1).g, (S1.δ l.1).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l.1).u j‖} :=
    ((S1.B.base l.1).chartOK (S1.ρ l.1)).2.1.continuousOn.comp
      (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn
      fun p hp => ((S1.B.base l.1).chartOK (S1.ρ l.1)).2.2.2.1 ⟨p, hp, rfl⟩
  have hEq : S1.B.swarmRetainedBase S1.ρ l.1 =
      (fun p : StandardHandle => (S1.B.base l.1).F (S1.ρ l.1) (handleToEuc4 p)) ''
        {p : StandardHandle | ∀ j : Fin (S1.C l.1).g, (S1.δ l.1).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l.1).u j‖} := by
    ext x
    change (∃ y, (∃ p : StandardHandle, (∀ j, (S1.δ l.1).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l.1).u j‖) ∧ handleToEuc4 p = y) ∧
      (S1.B.base l.1).F (S1.ρ l.1) y = x) ↔ _
    simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  rw [hEq]
  exact (hcl.isCompact.image_of_continuousOn hcont).isClosed

lemma sub24_isClosed_allLocalFillClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (⋃ l : Qv.Q.S.κ, ⋃ j : {j : Fin (S1.C l).g // ¬ S1.isParTorus l j},
      (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j.1‖ ≤ (S1.δ l).1 j.1})) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hlf : LocallyFinite (fun l : Qv.Q.S.κ =>
      ⋃ j : {j : Fin (S1.C l).g // ¬ S1.isParTorus l j},
        (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j.1‖ ≤ (S1.δ l).1 j.1})) :=
    Qv.Q.S.whitney_lf.subset fun l => by
      rintro _ hx
      rcases Set.mem_iUnion.mp hx with ⟨j, _, ⟨p, _, rfl⟩, rfl⟩
      exact sub24_thinnedHandle_mem_whitney_range S1 l p
  refine hlf.isClosed_iUnion fun l => isClosed_iUnion_of_finite fun j => ?_
  have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j.1‖ ≤ (S1.δ l).1 j.1} :=
    isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
  have hcont : Continuous (fun p : StandardHandle => (S1.B.base l).F (S1.ρ l) (handleToEuc4 p)) := by
    have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
    let g_sc : StandardHandle → ℝ := fun p =>
      thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
    have hg_cont : Continuous g_sc := by
      unfold g_sc thinNormalScale
      exact continuous_const.add (continuous_const.mul
        (Real.smoothTransition.continuous.comp
          (((continuous_const.mul (continuous_subtype_val.comp continuous_fst).norm).sub
            continuous_const).div_const _)))
    let q_map : StandardHandle → StandardHandle := fun p =>
      (p.1, ⟨g_sc p • (p.2 : Euc 2), by
        have hs0 : 0 ≤ g_sc p := le_trans (S1.ρ l).2.1.le (thinNormalScale_bounds hρ1 _).1
        have hs1 : g_sc p ≤ 1 := (thinNormalScale_bounds hρ1 _).2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩)
    have hq_cont : Continuous q_map :=
      continuous_fst.prodMk ((hg_cont.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    have hfn_eq : (fun p : StandardHandle => (S1.B.base l).F (S1.ρ l) (handleToEuc4 p)) =
        fun p => (Qv.Q.S.whitney l).framing (q_map p) := by
      funext p
      have hprep : preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) = handleToEuc4 (q_map p) := by
        simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
          handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ext <;> simp [q_map, g_sc, smul_smul]
      change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p)) = _
      rw [hprep, (Qv.Q.S.whitney l).extMap_eq (q_map p)]
    rw [hfn_eq]
    exact (Qv.Q.S.whitney l).framing.continuous.comp hq_cont
  have hEq : (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j.1‖ ≤ (S1.δ l).1 j.1}) =
      (fun p : StandardHandle => (S1.B.base l).F (S1.ρ l) (handleToEuc4 p)) ''
        {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j.1‖ ≤ (S1.δ l).1 j.1} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  rw [hEq]
  exact (hcl.isCompact.image hcont).isClosed

end Sub24KsupUnionAndStage1Closed

/-! ## Section 2: Algebraic Clearances of `v0Scale1 δ ∘ sub24AngSlide` in `Euc4` -/

section Sub24SlideScale1AlgebraicSep

/-- `v0Scale1 δ (sub24AngSlide z)` avoids `v0ModelNeckAndSlab` for EVERY `z ∈ v0ModelNeckAndSlab`. -/
lemma sub24_slideScale1_disj_neckAndSlab
    {ε η δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : Euc4} (hz : z ∈ v0ModelNeckAndSlab) :
    v0Scale1 δ ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z) ∉ v0ModelNeckAndSlab := by
  intro hw
  have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp (v0ModelNeckAndSlab_subset_ball2 hz)).le
  have hsz2 : ‖(sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z‖ ≤ 2 := by
    rw [sub24AngSlide_norm]; exact hz2
  have hfst_n : ‖euc4FstCLM (v0Scale1 δ ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z))‖ =
      (1 - δ) * ‖euc4FstCLM z‖ := by
    rw [v0Scale1_fst_of_le2 δ hsz2, norm_smul, Real.norm_of_nonneg (by linarith), sub24AngSlide_fst_norm]
  by_cases h63 : ‖euc4FstCLM z‖ ≤ 63 / 64
  · have hlo := (v0ModelNeckAndSlab_norm_bounds hw).1
    nlinarith
  · push Not at h63
    -- `‖euc4FstCLM z‖ > 63/64` forces `z ∈ v0ModelExactNeck` with `‖euc4SndCLM z‖ = 1`!
    have hsnd1 : ‖euc4SndCLM z‖ = 1 := by
      rcases hz with ⟨u, hu, rfl⟩ | ⟨p, ⟨_, hp2⟩, rfl⟩
      · obtain ⟨-, hf_n, hs_n, -, -, -⟩ := v0ModelExactNeck_fst_snd hu
        rw [hf_n] at h63
        have hsq : (u.1 2) ^ 2 < 23 / 100 := by
          by_contra hge; push Not at hge
          rw [swarmR1_eq_63_64 hge] at h63; linarith
        rw [hs_n, swarmBeta_eq_zero (by linarith)]; ring
      · rw [SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp2] at h63
        linarith
    have hfix : (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z = z :=
      sub24AngSlide_eq_self_of_snd_eq_one hε0 hε hη0 hη hsnd1
    rw [hfix] at hw
    exact Set.disjoint_left.mp (v0Scale1_neckAndSlab_disjoint_self hδ0 hδ1) ⟨z, hz, rfl⟩ hw

/-- `v0Scale1 δ (sub24AngSlide z)` avoids `b_A` (`‖snd‖ ≤ 1 < ‖snd(b_A)‖`) for every `z ∈ v0ModelNeckAndSlab`. -/
lemma sub24_slideScale1_disj_bdyA
    {ε η δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    {z : Euc4} (hz : z ∈ v0ModelNeckAndSlab) :
    v0Scale1 δ ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z) ∉
      swarmModelMeridianA.framing '' (Subtype.val '' (Set.univ : Set attachingRegion)) := by
  rintro ⟨_, ⟨p, -, rfl⟩, hEq⟩
  have hgt1 := sub24_meridianA_bdy_snd_gt_one p
  have hs_le : ‖euc4SndCLM z‖ ≤ 1 := by
    rcases hz with ⟨u, hu, rfl⟩ | ⟨q, ⟨_, hq2⟩, rfl⟩
    · exact (v0ModelExactNeck_fst_snd hu).2.2.1 ▸ (v0ModelExactNeck_fst_snd hu).2.2.2.2.1
    · rw [v0ModelMeridianB_w1Zero_snd_norm q hq2]
      nlinarith [mem_closedBall_zero_iff.mp q.1.2]
  have hs_eq : ‖euc4SndCLM (swarmModelMeridianA.framing p.1)‖ = ‖euc4SndCLM z‖ := by
    rw [hEq, v0Scale1_snd, sub24AngSlide_snd]
  linarith

/-- `v0Scale1 δ (sub24AngSlide z)` avoids ALL `swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D`
(`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) for every `z ∈ v0ModelNeckAndSlab`. -/
lemma sub24_slideScale1_disj_parTorus
    {ε η δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (sgn : Bool) {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    {z : Euc4} (hz : z ∈ v0ModelNeckAndSlab) :
    v0Scale1 δ ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z) ∉
      swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D := by
  rintro ⟨w, hw, hEq⟩
  have hpar := swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hw
  have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp (v0ModelNeckAndSlab_subset_ball2 hz)).le
  have hsz2 : ‖(sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z‖ ≤ 2 := by
    rw [sub24AngSlide_norm]; exact hz2
  have hf_n : ‖euc4FstCLM (swarmParTorusMap sgn α ρ w)‖ = (1 - δ) * ‖euc4FstCLM z‖ := by
    rw [hEq, v0Scale1_fst_of_le2 δ hsz2, norm_smul, Real.norm_of_nonneg (by linarith),
      sub24AngSlide_fst_norm]
  have hs_n : ‖euc4SndCLM (swarmParTorusMap sgn α ρ w)‖ = ‖euc4SndCLM z‖ := by
    rw [hEq, v0Scale1_snd, sub24AngSlide_snd]
  rcases hz with ⟨u, hu, rfl⟩ | ⟨p, ⟨_, hp2⟩, rfl⟩
  · obtain ⟨-, hfn, hsn, hr2_ge, -, -⟩ := v0ModelExactNeck_fst_snd hu
    have hr1_le_r2 : swarmR1 (u.1 2) ≤ 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) := by
      by_cases hgt : (235 / 1000 : ℝ) < (u.1 2) ^ 2
      · rw [swarmR1_eq_63_64 (by linarith)]; exact hr2_ge
      · rw [swarmBeta_eq_zero (not_lt.mp hgt)]; linarith [(swarmR1_bounds (u.1 2)).2]
    rw [hfn] at hf_n; rw [hsn] at hs_n
    nlinarith [(swarmR1_bounds (u.1 2)).1, hpar.2.2.2.1]
  · rw [SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp2] at hf_n
    nlinarith [hpar.2.2.2.2]

/-- `v0Scale1 δ (sub24AngSlide z)` avoids locked `V0_01B`'s `v0ModelArchedCrescent` for every
`z ∈ v0ModelNeckAndSlab`. -/
lemma sub24_slideScale1_disj_archedCrescent
    {ε η δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) (hη0 : 0 < η) (hη : η ≤ 1 / 256)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : Euc4} (hz : z ∈ v0ModelNeckAndSlab) :
    v0Scale1 δ ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z) ∉ v0ModelArchedCrescent := by
  intro hcr
  have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp (v0ModelNeckAndSlab_subset_ball2 hz)).le
  have hsz2 : ‖(sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z‖ ≤ 2 := by
    rw [sub24AngSlide_norm]; exact hz2
  have hfst_n : ‖euc4FstCLM (v0Scale1 δ ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z))‖ =
      (1 - δ) * ‖euc4FstCLM z‖ := by
    rw [v0Scale1_fst_of_le2 δ hsz2, norm_smul, Real.norm_of_nonneg (by linarith), sub24AngSlide_fst_norm]
  have hcr_b := v0ModelArchedCrescent_bounds hcr
  by_cases h63 : ‖euc4FstCLM z‖ ≤ 63 / 64
  · nlinarith [hcr_b.1]
  · push Not at h63
    -- `‖fst z‖ > 63/64` forces `z ∈ v0ModelExactNeck` with `s² < 23/100` and `‖snd z‖ = 1`!
    rcases hz with ⟨u, hu, rfl⟩ | ⟨p, ⟨_, hp2⟩, rfl⟩
    · obtain ⟨hfst_u, hfn, hsn, -, -, -⟩ := v0ModelExactNeck_fst_snd hu
      rw [hfn] at h63
      have hu_sq : (u.1 2) ^ 2 < 23 / 100 := by
        by_contra hge; push Not at hge
        rw [swarmR1_eq_63_64 hge] at h63; linarith
      have hsnd1 : ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0))‖ = 1 := by
        rw [hsn, swarmBeta_eq_zero (by linarith)]; ring
      have hfix : (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv
          (swarmBlendNeckShifted (1 / 16) (u.1, 0)) = swarmBlendNeckShifted (1 / 16) (u.1, 0) :=
        sub24AngSlide_eq_self_of_snd_eq_one hε0 hε hη0 hη hsnd1
      rw [hfix] at hcr
      -- Unfold `v0ModelArchedCrescent` directly to extract `s'`, `τ = 1`, and `s'² ≤ 235/1000`!
      rcases hcr with ⟨s', τ, u2, hs', hτ, hu2, _, hEq⟩
      have hs'_sq_le : s' ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg s']
      have hR2_eq1 : (1 - τ) * (63 / 64 : ℝ) + τ * (1 - swarmBeta s' * (1 - swarmG s')) = 1 := by
        have h1 : ‖euc4SndCLM (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0)))‖ = 1 := by
          rw [v0Scale1_snd, hsnd1]
        rw [hEq] at h1
        have hs_e : euc4SndCLM (euc2ProdToEuc4
            (((1 - τ) * (63 / 64 : ℝ) + τ * swarmR1 s') •
              rotAngle2D (swarmShiftAngle (swarmThetaPreLong s')) torusBaseE0,
             ((1 - τ) * (63 / 64 : ℝ) + τ * (1 - swarmBeta s' * (1 - swarmG s'))) • u2)) =
            ((1 - τ) * (63 / 64 : ℝ) + τ * (1 - swarmBeta s' * (1 - swarmG s'))) • u2 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hr2_ge : (63 / 64 : ℝ) ≤ 1 - swarmBeta s' * (1 - swarmG s') := by
          by_cases hlo : (235 / 1000 : ℝ) < s' ^ 2
          · have hbb := swarmBeta_bounds s'
            have hge := swarmG_ge_63_64_of_sq_le hs'_sq_le
            have hglt := swarmG_lt_one_of_sq_gt hlo (by linarith)
            have h1 : swarmBeta s' * (1 - swarmG s') ≤ 1 * (1 - 63 / 64 : ℝ) :=
              mul_le_mul hbb.2 (by linarith) (by linarith) zero_le_one
            linarith
          · rw [swarmBeta_eq_zero (not_lt.mp hlo)]; norm_num
        have hpos : 0 ≤ (1 - τ) * (63 / 64 : ℝ) + τ * (1 - swarmBeta s' * (1 - swarmG s')) :=
          add_nonneg (mul_nonneg (by linarith [hτ.2]) (by norm_num)) (mul_nonneg hτ.1 (by linarith))
        rw [hs_e, norm_smul, Real.norm_of_nonneg hpos, hu2, mul_one] at h1
        exact h1
      have hr2'_le : 1 - swarmBeta s' * (1 - swarmG s') ≤ 1 := by
        by_cases hlo : (235 / 1000 : ℝ) < s' ^ 2
        · have hbb := swarmBeta_bounds s'
          have hglt := swarmG_lt_one_of_sq_gt hlo (by linarith)
          have hnn : 0 ≤ swarmBeta s' * (1 - swarmG s') := mul_nonneg hbb.1 (by linarith)
          linarith
        · rw [swarmBeta_eq_zero (not_lt.mp hlo)]; norm_num
      have hτ1 : τ = 1 := by
        have hmul : τ * (1 - swarmBeta s' * (1 - swarmG s')) ≤ τ * 1 :=
          mul_le_mul_of_nonneg_left hr2'_le hτ.1
        linarith [hτ.2]
      have hbeta_term : swarmBeta s' * (1 - swarmG s') = 0 := by rw [hτ1] at hR2_eq1; linarith
      have hs'_sq : s' ^ 2 ≤ 235 / 1000 := by
        by_contra hgt; push Not at hgt
        have hglt := swarmG_lt_one_of_sq_gt hgt (by linarith)
        have hb_pos : 0 < swarmBeta s' := by
          unfold swarmBeta
          exact Real.smoothTransition.pos_of_pos (by linarith)
        have hmul_pos : 0 < swarmBeta s' * (1 - swarmG s') := mul_pos hb_pos (by linarith)
        linarith
      -- Compare first factors: `((1 - δ) * swarmR1 (u.1 2)) • rot(α) = swarmR1 s' • rot(β)`!
      have hfst_eq := congrArg euc4FstCLM hEq
      rw [v0Scale1_fst_of_le2 δ hz2, hfst_u, smul_smul, hτ1] at hfst_eq
      have hfst_rhs : euc4FstCLM (euc2ProdToEuc4
          (((1 - 1) * (63 / 64 : ℝ) + 1 * swarmR1 s') •
            rotAngle2D (swarmShiftAngle (swarmThetaPreLong s')) torusBaseE0,
           ((1 - 1) * (63 / 64 : ℝ) + 1 * (1 - swarmBeta s' * (1 - swarmG s'))) • u2)) =
          swarmR1 s' • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s')) torusBaseE0 := by
        have h1 : euc4FstCLM (euc2ProdToEuc4
            (((1 - 1) * (63 / 64 : ℝ) + 1 * swarmR1 s') •
              rotAngle2D (swarmShiftAngle (swarmThetaPreLong s')) torusBaseE0,
             ((1 - 1) * (63 / 64 : ℝ) + 1 * (1 - swarmBeta s' * (1 - swarmG s'))) • u2)) =
            ((1 - 1) * (63 / 64 : ℝ) + 1 * swarmR1 s') •
              rotAngle2D (swarmShiftAngle (swarmThetaPreLong s')) torusBaseE0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1]; congr 1; ring
      rw [hfst_rhs] at hfst_eq
      have h1d_pos : 0 < 1 - δ := by linarith
      have hr1_nn : 0 ≤ swarmR1 (u.1 2) := by linarith [(swarmR1_bounds (u.1 2)).1]
      have hr1'_pos : 0 < swarmR1 s' := by linarith [(swarmR1_bounds s').1]
      have hnorm_eq : (1 - δ) * swarmR1 (u.1 2) = swarmR1 s' := by
        have h := congrArg norm hfst_eq
        rw [norm_smul, norm_smul, norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0, mul_one,
          mul_one, Real.norm_of_nonneg (mul_nonneg h1d_pos.le hr1_nn),
          Real.norm_of_nonneg hr1'_pos.le] at h
        exact h
      have hrot_eq :
          rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 =
          rotAngle2D (swarmShiftAngle (swarmThetaPreLong s')) torusBaseE0 := by
        rw [hnorm_eq] at hfst_eq
        have h := congrArg ((swarmR1 s')⁻¹ • ·) hfst_eq
        simpa [smul_smul, inv_mul_cancel₀ hr1'_pos.ne'] using h
      set α := swarmShiftAngle (swarmThetaPreLong (u.1 2))
      set β := swarmShiftAngle (swarmThetaPreLong s')
      have hcos_eq : Real.cos α = Real.cos β := by
        simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 0) hrot_eq
      have hsin_eq : Real.sin α = Real.sin β := by
        simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 1) hrot_eq
      have hsub_sin : Real.sin (α - β) = 0 := by rw [Real.sin_sub, hsin_eq, hcos_eq]; ring
      have hsub_cos : Real.cos (α - β) = 1 := by
        rw [Real.cos_sub, hcos_eq, hsin_eq]; linarith [Real.cos_sq_add_sin_sq β]
      have hdiff_lt : |α - β| < 2 * Real.pi := by
        have hlo_a := strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds (u.1 2)).1
        have hhi_a := strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds (u.1 2)).2
        have hlo_b := strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s').1
        have hhi_b := strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s').2
        have hper : swarmShiftAngle (1 / 16 - 2 * Real.pi) = swarmShiftAngle (1 / 16) - 2 * Real.pi := by
          have h := swarmShiftAngle_add_two_pi (1 / 16 - 2 * Real.pi); rw [sub_add_cancel] at h; linarith
        have hlt : swarmShiftAngle (-(1 / 16)) < swarmShiftAngle (1 / 16) :=
          strictMono_swarmShiftAngle (by norm_num)
        rw [abs_lt]; constructor <;> linarith
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsub_sin
      have hk_eq0 : k = 0 := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hab : |(k : ℝ) * Real.pi| < 2 * Real.pi := by rwa [hk]
        rw [abs_mul, abs_of_pos hpi] at hab
        have hkl : |(k : ℝ)| < 2 := lt_of_mul_lt_mul_right hab hpi.le
        have hki : -2 < k ∧ k < 2 := by
          constructor
          · by_contra hle; push Not at hle
            have h1 : (k : ℝ) ≤ -2 := by exact_mod_cast hle
            have h2 := (abs_lt.mp hkl).1
            linarith only [h1, h2]
          · by_contra hge; push Not at hge
            have h1 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
            have h2 := (abs_lt.mp hkl).2
            linarith only [h1, h2]
        have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [← hk] at hsub_cos; norm_num at hsub_cos
        · rfl
        · rw [← hk] at hsub_cos; norm_num at hsub_cos
      have hαβ : α = β := by
        have h0 : α - β = 0 := by rw [← hk, hk_eq0]; ring
        linarith only [h0]
      have hpre_eq : swarmThetaPreLong (u.1 2) = swarmThetaPreLong s' :=
        strictMono_swarmShiftAngle.injective hαβ
      have hanti : StrictAntiOn swarmThetaPreLong (Set.Icc (-(495 / 1000 : ℝ)) (495 / 1000)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          contDiff_swarmThetaPreLong.continuous.continuousOn fun t ht => ?_
        rw [interior_Icc] at ht
        exact deriv_swarmThetaPreLong_neg (abs_lt.mpr ht)
      have hu_mem : u.1 2 ∈ Set.Icc (-(495 / 1000 : ℝ)) (495 / 1000) := by
        have hsq_le : (u.1 2) ^ 2 ≤ (495 / 1000 : ℝ) ^ 2 := by linarith only [hu_sq]
        have hab : |u.1 2| ≤ 495 / 1000 := by
          rw [← sq_abs] at hsq_le; nlinarith only [hsq_le, abs_nonneg (u.1 2)]
        exact abs_le.mp hab
      have hs'_mem : s' ∈ Set.Icc (-(495 / 1000 : ℝ)) (495 / 1000) := by
        have hsq_le : s' ^ 2 ≤ (495 / 1000 : ℝ) ^ 2 := by linarith only [hs'_sq]
        have hab : |s'| ≤ 495 / 1000 := by
          rw [← sq_abs] at hsq_le; nlinarith only [hsq_le, abs_nonneg s']
        exact abs_le.mp hab
      have hus' : u.1 2 = s' := hanti.injOn hu_mem hs'_mem hpre_eq
      rw [hus'] at hnorm_eq
      have hlt_n : (1 - δ) * swarmR1 s' < swarmR1 s' := by nlinarith only [hδ0, hr1'_pos]
      linarith only [hnorm_eq, hlt_n]
    · rw [SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp2] at h63
      linarith

end Sub24SlideScale1AlgebraicSep

/-! ## Section 3: Star-Union Tight Diameter at `extra05_r1PreSlabRadius η_fill` -/

section Sub24PreSlabStarDiameter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact `1/10`-tight diameter estimate on `C_m.imgBall ∪ Set.range (oc.toF3S2.clean.capB m).disc.framing`
at Round-1 pre-slab scale `extra05_r1PreSlabRadius η_fill`. -/
lemma sub24_star_union_tight_diameter_preSlab
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (oc : Sub24OutwardCaps Qv hLift) (m : Qv.Q.S.κ) :
    ∀ x ∈ (Qv.Q.cornerChart m).chart.imgBall ∪ Set.range (oc.toF3S2.clean.capB m).disc.framing,
    ∀ y ∈ (Qv.Q.cornerChart m).chart.imgBall ∪ Set.range (oc.toF3S2.clean.capB m).disc.framing,
      dist (r x) (r y) < (1 / 10 : ℝ) * extra05_r1PreSlabRadius η_fill (r x) := by
  let R_W := extra05_r1PreSlabRadius η_fill
  let C := (Qv.Q.cornerChart m).chart
  have hRW_1lip : ∀ a b : HalfLine, |R_W a - R_W b| ≤ dist a b := by
    unfold R_W extra05_r1PreSlabRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  have hPre2_eq : ∀ t : HalfLine, sub24_r1PreSlab2 η_fill t = R_W t / 12 := fun t => by
    unfold sub24_r1PreSlab2
    rw [chainControlRadius_eq_div_of_one_lipschitz R_W hRW_1lip]
    norm_num
  have hC_rad_le : ∀ t : HalfLine,
      stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ R_W t / 144 := fun t => by
    have h1 := sub24_pieceTwoRound_le_chain3_preSlab2 η_fill t
    have hPre2_1lip : ∀ a b : HalfLine, |sub24_r1PreSlab2 η_fill a - sub24_r1PreSlab2 η_fill b| ≤ dist a b := by
      unfold sub24_r1PreSlab2; exact chainControlRadius_one_lipschitz _ (by omega)
    have h2 : chainControlRadius (sub24_r1PreSlab2 η_fill) 3 (by omega) t = R_W t / 144 := by
      rw [chainControlRadius_eq_div_of_one_lipschitz _ hPre2_1lip, hPre2_eq t]; norm_num; ring
    linarith
  have hC_small : HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) C.imgBall :=
    (Qv.Q.cornerChart m).imgBall_small
  let u1 : ClosedD2 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
  have hu1_norm : ‖(u1 : Euc 2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [u1]
  let p0h : StandardHandle := (u1, ⟨0, mem_closedBall_self zero_le_one⟩)
  let a0 : M := (oc.toF3S2.clean.capB m).disc.framing p0h
  have ha0_MB : a0 ∈ Set.range (oc.toF3S2.clean.capB m).disc.framing := ⟨p0h, rfl⟩
  have ha0_C : a0 ∈ C.imgBall := by
    have hEq := oc.toF3S2.clean.capB_outer_eq m p0h (by rw [hu1_norm]; norm_num)
    rw [show a0 = C.scaledEmbed (swarmModelMeridianB.framing p0h) from hEq]
    exact C.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨swarmModelMeridianB.framing p0h,
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p0h, rfl⟩)), rfl⟩
  have hC_dist : ∀ u ∈ C.imgBall, ∀ v ∈ C.imgBall, dist (r u) (r v) < R_W (r u) / 144 :=
    fun u hu v hv => (hC_small u hu v hv).trans_le (hC_rad_le (r u))
  have hMB_dist : ∀ u ∈ Set.range (oc.toF3S2.clean.capB m).disc.framing,
      ∀ v ∈ Set.range (oc.toF3S2.clean.capB m).disc.framing, dist (r u) (r v) < R_W (r u) / 12 :=
    fun u hu v hv => by simpa only [hPre2_eq] using oc.capB_small_preSlab2 m u hu v hv
  intro x hx y hy
  rcases hx with hxC | hxM <;> rcases hy with hyC | hyM
  · have h := hC_dist x hxC y hyC; have hpos := R_W.pos (r x); linarith
  · have h1 := hC_dist x hxC a0 ha0_C
    have h2 := hMB_dist a0 ha0_MB y hyM
    have hlip := (abs_le.mp (hRW_1lip (r a0) (r x))).2
    rw [dist_comm] at hlip
    have htri := dist_triangle (r x) (r a0) (r y)
    have hpos := R_W.pos (r x)
    linarith
  · have h1 := hMB_dist x hxM a0 ha0_MB
    have h2 := hC_dist a0 ha0_C y hyC
    have hlip := (abs_le.mp (hRW_1lip (r a0) (r x))).2
    rw [dist_comm] at hlip
    have htri := dist_triangle (r x) (r a0) (r y)
    have hpos := R_W.pos (r x)
    linarith
  · have h := hMB_dist x hxM y hyM; have hpos := R_W.pos (r x); linarith

end Sub24PreSlabStarDiameter

/-! ## Section 4: Round-1 First Contraction Sphere Family & Unconditional Closure -/

section Sub24FirstSphereFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Round-1 first contraction sphere family `S_m` (generic free-radius version), clearing full
`v0Stage4Obs Qv` (including BOTH `b_A k` AND `b_B k`), all Stage-1 tori, all foreign Whitney cores
and foreign retained bases, all closed `.localFill` balls, all outer collars, all parallel tori
`swarmLiftParTorus` (`0 < α ≤ 1/200, 0 < ρ ≤ α/8`), and locked `V0_01B`'s `v0ModelArchedCrescent`. -/
structure Sub24FirstSphereFamilyGen
    {η : ControlRadius} (η_sph : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type where
  sphere : Qv.Q.S.κ → CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  hBij : ∀ m (y : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((sphere m).framing (y, v)) ∘ sphereLocalFramedMap4D (sphere m) y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
  hSmall : ∀ m, HasControlDiameter r η_sph (Set.range (sphere m).framing)
  hDisj_tor : ∀ m l j,
    Disjoint (Set.range (sphere m).core) ((S1.t l).torusMap j '' modelPuncturedTorus4D)
  hDisj_foreignWhitney : ∀ m l, m ≠ l →
    Disjoint (Set.range (sphere m).core) (Set.range (Qv.Q.S.whitney l).core)
  hDisj_foreignRetBase : ∀ m l, m ≠ l →
    Disjoint (Set.range (sphere m).core) (S1.B.swarmRetainedBase S1.ρ l)
  hDisj_localFill_closed : ∀ m l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (Set.range (sphere m).core)
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
  hDisj_v0Stage4Obs : ∀ m,
    Disjoint (Set.range (sphere m).core) (v0Stage4Obs Qv)
  hDisj_collar : ∀ m l,
    Disjoint (Set.range (sphere m).core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hDisj_parTorus : ∀ m l (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    Disjoint (Set.range (sphere m).core)
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
        swarmFullThickTorus4D)
  hDisj_crescent : ∀ m l,
    Disjoint (Set.range (sphere m).core)
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent)
  u_hit : Qv.Q.S.κ → SphereS2
  x_hit : Qv.Q.S.κ → ClosedD2
  hx_open : ∀ m, (x_hit m : Euc 2) ∈ OpenD2
  hx_inner : ∀ m, ‖(x_hit m : Euc 2)‖ < 1 / 2
  hx_retained : ∀ m (j : Fin (S1.C m).g), (S1.δ m).1 j < ‖(x_hit m : Euc 2) - (S1.C m).u j‖
  hHit_eq : ∀ m, (sphere m).core (u_hit m) = (Qv.Q.S.whitney m).core (x_hit m)
  hHit_mem_base : ∀ m, (sphere m).core (u_hit m) ∈ S1.B.swarmRetainedBase S1.ρ m
  hHit_unique : ∀ m (y : SphereS2),
    (sphere m).core y ∈ Set.range (Qv.Q.S.whitney m).core → y = u_hit m
  hHit_transv : ∀ m,
    manifoldTransverseSign4D P.orient (discCoreMap4D (Qv.Q.S.whitney m))
      (sphereLocalCoreMap4D (sphere m) (u_hit m)) (x_hit m).1 (sphereLocalCoord4D (u_hit m)) ≠ 0

/-- Canonical Round-1 first contraction sphere family at
`chainControlRadius (extra05_r1PreSlabRadius η_fill) 2` (`= extra05_r1PreSlabRadius / 8`). -/
abbrev Sub24FirstSphereFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type :=
  Sub24FirstSphereFamilyGen (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
    Qv hLift S1

private lemma sub24_cliffRhoSq_le_mem_carrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) {w : Euc4} (hw : cliffRhoSq w ≤ cliffR0 ^ 2) :
    (Qv.Q.cornerChart m).chart.scaledEmbed w ∈ Qv.swarmClosedTorusCarrier m := by
  rcases cliffRhoSq_le_mem_stage_union_puncture hw with hD | ⟨p, hp⟩
  · left; rw [hLift.body_thickening_eq m]; exact ⟨w, hD, rfl⟩
  · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq m p, hp]

private lemma sub24_cliffRhoSq_scale1_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδc : δ < cliffR0 / 4) {w0 : Euc4} (hw2 : ‖w0‖ ≤ 2)
    (hw0_rho : cliffRhoSq w0 < (cliffR0 / 2) ^ 2) (hw0_n1 : ‖euc4FstCLM w0‖ ≤ 1) :
    cliffRhoSq (v0Scale1 δ w0) ≤ cliffR0 ^ 2 := by
  have h1d : 0 ≤ 1 - δ := by linarith
  have hf_n : ‖euc4FstCLM (v0Scale1 δ w0)‖ = (1 - δ) * ‖euc4FstCLM w0‖ := by
    rw [v0Scale1_fst_of_le2 δ hw2, norm_smul, Real.norm_of_nonneg h1d]
  have hs_n : ‖euc4SndCLM (v0Scale1 δ w0)‖ = ‖euc4SndCLM w0‖ := by rw [v0Scale1_snd]
  have h1_diff : |1 - ‖euc4FstCLM w0‖| ≤ cliffR0 / 2 := by
    have hsq : (1 - ‖euc4FstCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
      unfold cliffRhoSq at hw0_rho; nlinarith [sq_nonneg (1 - ‖euc4SndCLM w0‖)]
    rw [← sq_abs] at hsq; nlinarith [abs_nonneg (1 - ‖euc4FstCLM w0‖), cliffR0_pos]
  have h2_diff : (1 - ‖euc4SndCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
    unfold cliffRhoSq at hw0_rho; nlinarith [sq_nonneg (1 - ‖euc4FstCLM w0‖)]
  have h1_sc : |1 - ‖euc4FstCLM (v0Scale1 δ w0)‖| ≤ 3 * cliffR0 / 4 := by
    rw [hf_n]
    have h1 : 1 - (1 - δ) * ‖euc4FstCLM w0‖ = (1 - ‖euc4FstCLM w0‖) + δ * ‖euc4FstCLM w0‖ := by ring
    rw [h1]
    have hpos_d : 0 ≤ δ * ‖euc4FstCLM w0‖ := mul_nonneg hδ0.le (norm_nonneg _)
    have hle_d : δ * ‖euc4FstCLM w0‖ ≤ cliffR0 / 4 := by nlinarith [norm_nonneg (euc4FstCLM w0)]
    rw [abs_le] at h1_diff ⊢
    constructor <;> linarith
  unfold cliffRhoSq
  rw [hs_n]
  have h1sq : (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖) ^ 2 ≤ (3 * cliffR0 / 4) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖), cliffR0_pos]
  nlinarith [cliffR0_pos]

private lemma sub24_cliffordParam_zero_norm3 :
    DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 3 := by
  rw [mem_closedBall_zero_iff]
  have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
  nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]

private lemma sub24_cliffordParam_zero_snd1 :
    ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
  have hsq : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
  nlinarith [norm_nonneg (euc4SndCLM (DiffTop.cliffordParam 1 (0, 0)))]

private lemma sub24_sphereReflectTo_hitPole_zero :
    sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0) = swarmContractionHitPole.1 := by
  rw [sphereReflectTo_hitPole]
  ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, swarmContractionHitPole]

set_option maxHeartbeats 600000 in
/-- **UNCONDITIONAL Round-1 First Contraction Sphere Factory (`sub24_exists_firstSphereFamily_uncond`)**:
Given `oc : Sub24OutwardCaps`, `probe : Sub24ForeignBaseProbe`, and ANY Stage-1 handoff `S1`
clearing `Z_extra := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ sub24_Ksup_union Qv`,
unconditionally produces `Sub24FirstSphereFamily η_fill Qv hLift S1` at
`chainControlRadius (extra05_r1PreSlabRadius η_fill) 2`! -/
theorem sub24_exists_firstSphereFamily_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hParBounds : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
      0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8)
    (hExtraClear : SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ sub24_Ksup_union Qv))
    (hRetClear : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ sub24_Ksup_union Qv)) :
    Nonempty (Sub24FirstSphereFamily η_fill Qv hLift S1) := by
  classical
  have hCorner_pw := hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAtt_cpt : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hRet_forObs : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) (sub24_foreignBodyNeckObs Qv l) :=
    probe.hForce_retBase S1 fun l => (hRetClear l).mono_right (subset_union_right.trans subset_union_left)
  have hLoc_forObs : ∀ l (j : Fin (S1.C l).g),
      Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
        (sub24_foreignBodyNeckObs Qv l) :=
    probe.hForce_localFill S1 fun l => (hRetClear l).mono_right (subset_union_right.trans subset_union_left)
  -- Common `exactNeckAndSlab` compact/imgBall facts:
  have hNS_eq_img (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k =
        (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨z, (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hModelNS_cpt : IsCompact v0ModelNeckAndSlab := by
    have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
      isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
    have hNeck_cpt : IsCompact v0ModelExactNeck :=
      hne_cl.isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const))
    have hsl_cl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)
    exact hNeck_cpt.union (hsl_cl.isCompact.image swarmModelMeridianB.framing.continuous)
  have hNS_cpt (k : Qv.Q.S.κ) : IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
    rw [hNS_eq_img k]
    exact hModelNS_cpt.image_of_continuousOn
      (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).mono
        fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelNeckAndSlab_subset_ball2 hz)))
  have hNS_sub_img (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
    rw [hNS_eq_img k]
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 hz)), rfl⟩
  have hCar_cpt (k : Qv.Q.S.κ) : IsCompact (Qv.swarmClosedTorusCarrier k) :=
    (Qv.Q.transverseSurface k).body.isCompact_thickening.union
      (isCompact_range (Qv.Q.torusPuncture k).framing.continuous)
  have hCar_sub_img (k : Qv.Q.S.κ) : Qv.swarmClosedTorusCarrier k ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
    rintro x (hB | ⟨p, rfl⟩)
    · rw [hLift.body_thickening_eq k] at hB
      rcases hB with ⟨z, hz, rfl⟩
      exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
        ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelStage_thickening_subset_ball2 hz)), rfl⟩
    · rw [hLift.puncture_framing_eq k p]
      exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (by rw [← swarmModelPuncture.extMap_eq p]; exact swarmModelPunctureExt_mem_ball2 (handleToEuc4 p))), rfl⟩
  -- Build each sphere `S_fin m` independently!
  have hEach (m : Qv.Q.S.κ) :
      ∃ (S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')) (x_hit : ClosedD2),
        (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
          (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
            (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
        HasControlDiameter r (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
          (Set.range S_fin.framing) ∧
        (∀ l j, Disjoint (Set.range S_fin.core) ((S1.t l).torusMap j '' modelPuncturedTorus4D)) ∧
        (∀ l, m ≠ l → Disjoint (Set.range S_fin.core) (Set.range (Qv.Q.S.whitney l).core)) ∧
        (∀ l, m ≠ l → Disjoint (Set.range S_fin.core) (S1.B.swarmRetainedBase S1.ρ l)) ∧
        (∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
          Disjoint (Set.range S_fin.core)
            ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))) ∧
        Disjoint (Set.range S_fin.core) (v0Stage4Obs Qv) ∧
        (∀ l, Disjoint (Set.range S_fin.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
        (∀ l (sgn : Bool) {α ρ : ℝ}
          (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
          Disjoint (Set.range S_fin.core)
            ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
              (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
              swarmFullThickTorus4D)) ∧
        (∀ l, Disjoint (Set.range S_fin.core)
          ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
        (x_hit : Euc 2) ∈ OpenD2 ∧
        ‖(x_hit : Euc 2)‖ < 1 / 2 ∧
        (∀ j : Fin (S1.C m).g, (S1.δ m).1 j < ‖(x_hit : Euc 2) - (S1.C m).u j‖) ∧
        S_fin.core swarmContractionHitPole = (Qv.Q.S.whitney m).core x_hit ∧
        S_fin.core swarmContractionHitPole ∈ S1.B.swarmRetainedBase S1.ρ m ∧
        (∀ y : SphereS2, S_fin.core y ∈ Set.range (Qv.Q.S.whitney m).core →
          y = swarmContractionHitPole) ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D (Qv.Q.S.whitney m))
          (sphereLocalCoreMap4D S_fin swarmContractionHitPole)
          x_hit.1 (sphereLocalCoord4D swarmContractionHitPole) ≠ 0 := by
    let C := (Qv.Q.cornerChart m).chart
    have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart m).scale_four
    let M_B := oc.toF3S2.clean.capB m
    have hMB_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        M_B.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p) :=
      oc.toF3S2.clean.capB_outer_eq m
    have hMB_core_sub_cu : Set.range M_B.disc.core ⊆ oc.toF3S2.clean.carrierUnion :=
      M_B.disc.range_core_subset.trans (subset_union_right.trans
        (Set.subset_iUnion (fun k => Set.range (oc.toF3S2.clean.capA k).disc.framing ∪
          Set.range (oc.toF3S2.clean.capB k).disc.framing) m))
    -- Step 1: Assemble closed external obstacles `Z_ext` disjoint from `exactNeckAndSlab m`,
    -- `Set.range M_B.disc.core`, AND `C.scaledEmbed '' sub24_Ksup_model`!
    let Z_col : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
    let Z_w_for : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ m}, Set.range (Qv.Q.S.whitney l.1).core
    let Z_tor : Set M := ⋃ l : Qv.Q.S.κ, ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
    let Z_ret_for : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ m}, S1.B.swarmRetainedBase S1.ρ l.1
    let Z_loc : Set M := ⋃ l : Qv.Q.S.κ, ⋃ j : {j : Fin (S1.C l).g // ¬ S1.isParTorus l j},
      (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j.1‖ ≤ (S1.δ l).1 j.1})
    let Z_ns_for : Set M := ⋃ k : {k : Qv.Q.S.κ // k ≠ m}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k.1
    let Z_car_for : Set M := ⋃ k : {k : Qv.Q.S.κ // k ≠ m}, Qv.swarmClosedTorusCarrier k.1
    let Z_ext : Set M := (Z_col ∪ Z_w_for) ∪ (Z_tor ∪ Z_ret_for ∪ Z_loc) ∪ (Z_ns_for ∪ Z_car_for)
    have hZwfor_cl : IsClosed Z_w_for :=
      ((Qv.Q.S.whitney_lf.comp_injective Subtype.val_injective).subset fun l =>
        (Qv.Q.S.whitney l.1).range_core_subset).isClosed_iUnion
        fun l => (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
    have hZnsfor_cl : IsClosed Z_ns_for :=
      ((Qv.swarm_corner_balls_lf.comp_injective Subtype.val_injective).subset fun k =>
        hNS_sub_img k.1).isClosed_iUnion fun k => (hNS_cpt k.1).isClosed
    have hZcarfor_cl : IsClosed Z_car_for :=
      ((Qv.swarm_corner_balls_lf.comp_injective Subtype.val_injective).subset fun k =>
        hCar_sub_img k.1).isClosed_iUnion fun k => (hCar_cpt k.1).isClosed
    have hZext_cl : IsClosed Z_ext :=
      (((SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv).union hZwfor_cl).union
        (((sub24_isClosed_allStage1Tori S1).union (sub24_isClosed_foreignRetBase S1 m)).union
          (sub24_isClosed_allLocalFillClosed S1))).union (hZnsfor_cl.union hZcarfor_cl)
    let Z_ns_m : Set M := SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Qv.swarmClosedTorusCarrier m
    have hZns_m_cl : IsClosed Z_ns_m := (hNS_cpt m).isClosed.union (hCar_cpt m).isClosed
    have hHalfSlab_eq : M_B.disc.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} =
        C.scaledEmbed '' v0ModelOuterSlab := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, (hMB_collar p hp.1).symm⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, hMB_collar p hp.1⟩
    -- Helper: `S1.t l .torusMap j '' modelPuncturedTorus4D` avoids `C.scaledEmbed '' sub24_Ksup_model` AND `M_B.core`!
    have hTor_disj_Ksup (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
        Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (C.scaledEmbed '' sub24_Ksup_model) := by
      have hEx := hExtraClear l j
      cases hk : S1.kind l j with
      | localFill =>
        rw [hk] at hEx
        exact hEx.2.mono_right ((Set.subset_iUnion (fun k =>
          (Qv.Q.cornerChart k).chart.scaledEmbed '' sub24_Ksup_model) m).trans
          (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      | parallelTorus k sgn α ρ hα hρ0 hρ _ _ =>
        rw [hk] at hEx
        obtain ⟨K_n, _, hsub, hKn_disj⟩ := hEx
        refine Disjoint.mono_left hsub (Disjoint.union_left
          (hKn_disj.mono_right ((Set.subset_iUnion (fun k' =>
            (Qv.Q.cornerChart k').chart.scaledEmbed '' sub24_Ksup_model) m).trans
            (subset_union_right.trans (subset_union_left.trans subset_union_left)))) ?_)
        by_cases hkm : k = m
        · subst hkm
          have hPar : S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
          have hbd := hParBounds ⟨l, j, hPar⟩
          have hα_eq : S1.parTorusAlpha l j hPar = α := by
            unfold SwarmV5.SwarmTorusStage1NeckHandoff.parTorusAlpha; split <;> simp_all
          have hρ_eq : S1.parTorusRho l j hPar = ρ := by
            unfold SwarmV5.SwarmTorusStage1NeckHandoff.parTorusRho; split <;> simp_all
          have hα0 : 0 < α := hα_eq ▸ hbd.1
          have hα200 : α ≤ 1 / 200 := hα_eq ▸ hbd.2.1
          have hρα : ρ ≤ α / 8 := hρ_eq ▸ hα_eq ▸ hbd.2.2
          rw [Set.disjoint_left]; rintro x ⟨z, hz, rfl⟩ ⟨w, hwK, hwEq⟩
          have hz_eq : (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap z =
              C.scaledEmbed (swarmParTorusMap sgn α ρ z) := rfl
          rw [hz_eq] at hwEq
          have hz4 : swarmParTorusMap sgn α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn hα hρ0 hρ hz)
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (sub24_Ksup_model_subset_ball2 hwK))
          have hEqw : swarmParTorusMap sgn α ρ z = w := C.scaledEmbed_injOn hR4.le hz4 hw4 hwEq.symm
          exact Set.disjoint_left.mp (sub24_Ksup_model_disj_parTorus sgn hα0 hα200 hρ0 hρα)
            hwK ⟨z, hz, hEqw⟩
        · exact (hCorner_pw hkm).mono
            ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).subset_body_union_puncture.trans
              (hCar_sub_img k))
            (sub24_Ksup_image_subset_imgBall Qv m)
    -- `Z_ext` avoids `C.scaledEmbed '' sub24_Ksup_model`:
    have hKsup_disj_Zext : Disjoint (C.scaledEmbed '' sub24_Ksup_model) Z_ext := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_)
        (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)) (Disjoint.union_right ?_ ?_)
      · exact disjoint_iUnion_right.mpr fun l =>
          ((sub24_Ksup_union_disj_collar Qv hLift l).mono_right
            (Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' sub24_Ksup_model) m)).symm
      · exact disjoint_iUnion_right.mpr fun l =>
          ((sub24_Ksup_union_disj_whitney Qv hLift l.1).mono_right
            (Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' sub24_Ksup_model) m)).symm
      · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j => (hTor_disj_Ksup l j).symm
      · exact disjoint_iUnion_right.mpr fun l =>
          ((hRetClear l.1).mono_right ((Set.subset_iUnion (fun k =>
            (Qv.Q.cornerChart k).chart.scaledEmbed '' sub24_Ksup_model) m).trans subset_union_right)).symm
      · refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun ⟨j, hj⟩ => ?_
        have hEx := hExtraClear l j
        cases hk : S1.kind l j with
        | parallelTorus => exact False.elim (hj (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
        | localFill =>
          rw [hk] at hEx
          exact (hEx.1.mono_right ((Set.subset_iUnion (fun k =>
            (Qv.Q.cornerChart k).chart.scaledEmbed '' sub24_Ksup_model) m).trans
            (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm
      · exact disjoint_iUnion_right.mpr fun k =>
          (hCorner_pw k.2.symm).mono (sub24_Ksup_image_subset_imgBall Qv m) (hNS_sub_img k.1)
      · exact disjoint_iUnion_right.mpr fun k =>
          (hCorner_pw k.2.symm).mono (sub24_Ksup_image_subset_imgBall Qv m) (hCar_sub_img k.1)
    -- `exactNeckAndSlab Qv m` avoids `Z_ext`:
    have hNS_disj_Zext : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) Z_ext := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_)
        (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)) (Disjoint.union_right ?_ ?_)
      · refine disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun x hx hCol => ?_
        rcases hx with ⟨u, hu, rfl⟩ | hSlab
        · have h1 := v0ModelExactNeck_fst_snd hu
          have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
            have hr1b := swarmR1_bounds (u.1 2)
            unfold cliffRhoSq cliffR0; rw [h1.2.1, h1.2.2.1]
            have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
            have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
              nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith
          exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m l)
            (sub24_cliffRhoSq_le_mem_carrier Qv hLift m hrho) hCol
        · have hSlab' : x ∈ M_B.disc.framing ''
              {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
            rw [hHalfSlab_eq]; exact hSlab
          have h1 := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m M_B hMB_collar
          exact Set.disjoint_left.mp h1 (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
            (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (fun _ hp => hp.1) hSlab')
            (Or.inl (Set.mem_iUnion.mpr ⟨l, hCol⟩))
      · refine disjoint_iUnion_right.mpr fun ⟨l, hlm⟩ => Set.disjoint_left.mpr fun x hx hW => ?_
        rcases hx with ⟨u, hu, rfl⟩ | hSlab
        · have h1 := v0ModelExactNeck_fst_snd hu
          have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
            have hr1b := swarmR1_bounds (u.1 2)
            unfold cliffRhoSq cliffR0; rw [h1.2.1, h1.2.2.1]
            have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
            have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
              nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith
          exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hlm.symm)
            (sub24_cliffRhoSq_le_mem_carrier Qv hLift m hrho) hW
        · have hSlab' : x ∈ M_B.disc.framing ''
              {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
            rw [hHalfSlab_eq]; exact hSlab
          have h1 := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m M_B hMB_collar
          exact Set.disjoint_left.mp h1 (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
            (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (fun _ hp => hp.1) hSlab')
            (Or.inr (Set.mem_iUnion.mpr ⟨l, hW⟩))
      · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j => (hTorNS m l j).symm
      · exact disjoint_iUnion_right.mpr fun ⟨l, hlm⟩ =>
          Set.disjoint_left.mpr fun x hx hret =>
            Set.disjoint_left.mp (hRet_forObs l) hret
              (Set.mem_iUnion.mpr ⟨⟨m, hlm.symm⟩, Or.inr hx⟩)
      · refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun ⟨j, hj⟩ => ?_
        have hEx := hExtraClear l j
        cases hk : S1.kind l j with
        | parallelTorus => exact False.elim (hj (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
        | localFill =>
          rw [hk] at hEx
          exact (hEx.1.mono_right ((Set.subset_iUnion (fun k =>
            SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) m).trans
            (subset_union_right.trans subset_union_left))).symm
      · exact disjoint_iUnion_right.mpr fun k => (hCorner_pw k.2.symm).mono (hNS_sub_img m) (hNS_sub_img k.1)
      · exact disjoint_iUnion_right.mpr fun k => (hCorner_pw k.2.symm).mono (hNS_sub_img m) (hCar_sub_img k.1)
    -- `Set.range M_B.disc.core` avoids `Z_ext`:
    have hMB_core_disj_Zext : Disjoint (Set.range M_B.disc.core) Z_ext := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_)
        (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)) (Disjoint.union_right ?_ ?_)
      · exact disjoint_iUnion_right.mpr fun l =>
          (oc.toF3S2.clean.capB_disj_collar m l).mono_left M_B.disc.range_core_subset
      · exact disjoint_iUnion_right.mpr fun l =>
          (oc.toF3S2.clean.capB_disj_whitney m l.1).mono_left M_B.disc.range_core_subset
      · refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j => ?_
        have hEx := hExtraClear l j
        cases hk : S1.kind l j with
        | localFill =>
          rw [hk] at hEx
          exact (hEx.2.mono_right (hMB_core_sub_cu.trans
            (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))).symm
        | parallelTorus k sgn α ρ hα hρ0 hρ _ _ =>
          rw [hk] at hEx; obtain ⟨K_n, _, hsub, hKn_disj⟩ := hEx
          refine (Disjoint.mono_left hsub (Disjoint.union_left
            (hKn_disj.mono_right (hMB_core_sub_cu.trans
              (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))) ?_)).symm
          have hPar : S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
          have hbd := hParBounds ⟨l, j, hPar⟩
          have hα_eq : S1.parTorusAlpha l j hPar = α := by
            unfold SwarmV5.SwarmTorusStage1NeckHandoff.parTorusAlpha; split <;> simp_all
          have hρ_eq : S1.parTorusRho l j hPar = ρ := by
            unfold SwarmV5.SwarmTorusStage1NeckHandoff.parTorusRho; split <;> simp_all
          have hα0 : 0 < α := hα_eq ▸ hbd.1
          have hα200 : α ≤ 1 / 200 := hα_eq ▸ hbd.2.1
          have hρα : ρ ≤ α / 8 := hρ_eq ▸ hα_eq ▸ hbd.2.2
          exact (oc.toF3S2.validB.hCoreDisjPar m k sgn hα0 hα200 hρ0 hρα).symm
      · exact disjoint_iUnion_right.mpr fun l =>
          ((hRetClear l.1).mono_right (hMB_core_sub_cu.trans (subset_union_left.trans subset_union_left))).symm
      · refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun ⟨j, hj⟩ => ?_
        have hEx := hExtraClear l j
        cases hk : S1.kind l j with
        | parallelTorus => exact False.elim (hj (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
        | localFill =>
          rw [hk] at hEx
          exact (hEx.1.mono_right (hMB_core_sub_cu.trans
            (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))).symm
      · refine disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ => Set.disjoint_left.mpr fun x ⟨u, hu⟩ hk => ?_
        by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
        · exact Set.disjoint_left.mp (oc.toF3S2.validB.hInner_clear_neckSlab m k) ⟨u, hu_half, hu⟩ hk
        · have hslab : x ∈ C.scaledEmbed '' v0ModelOuterSlab := by
            rw [← hHalfSlab_eq]
            exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨not_lt.mp hu_half, rfl⟩, hu⟩
          exact Set.disjoint_left.mp (hCorner_pw hkm.symm)
            (hNS_sub_img m (by rw [hNS_eq_img m]; exact Set.image_mono Set.subset_union_right hslab))
            (hNS_sub_img k hk)
      · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
          Disjoint.union_right
            ((oc.toF3S2.clean.capB_disj_foreign_body m k hkm.symm).mono_left M_B.disc.range_core_subset)
            ((oc.toF3S2.clean.capB_disj_punc m k).mono_left M_B.disc.range_core_subset)
    -- `M_B.disc.core '' {u | ‖u‖ < 1/2}` avoids `Z_ns_m = exactNeckAndSlab m ∪ swarmClosedTorusCarrier m`!
    have hMB_inner_disj_Zns : Disjoint (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z_ns_m := by
      refine Disjoint.union_right (oc.toF3S2.validB.hInner_clear_neckSlab m m) (Disjoint.union_right ?_ ?_)
      · refine (oc.toF3S2.clean.capB_open_disj_own_body m).mono_left ?_
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (by linarith [show ‖(u : Euc 2)‖ < 1 / 2 from hu]), rfl⟩
      · exact (oc.toF3S2.clean.capB_disj_punc m m).mono_left
          ((Set.image_subset_range _ _).trans M_B.disc.range_core_subset)
    -- Step 2: Two-step slab-preserving thinning of `M_B` against `Z_ext_sheets := Z_ext ∪ whitney m .core`
    -- and `Z_ns_m := exactNeckAndSlab m ∪ swarmClosedTorusCarrier m`!
    let Z_ext_sheets : Set M := Z_ext ∪ Set.range (Qv.Q.S.whitney m).core
    have hZextS_cl : IsClosed Z_ext_sheets :=
      hZext_cl.union (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed
    have hSlab_disj_ZextS : Disjoint (M_B.disc.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_ext_sheets := by
      refine Disjoint.union_right (by
        rw [hHalfSlab_eq]
        exact hNS_disj_Zext.mono_left (by rw [hNS_eq_img m]; exact Set.image_mono Set.subset_union_right)) ?_
      have h1 := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m M_B hMB_collar
      exact (h1.mono_left (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
        (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) fun _ hp => hp.1)).mono_right
        fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩)
    have hCore_disj_ZextS : Disjoint (Set.range M_B.disc.core) Z_ext_sheets :=
      Disjoint.union_right hMB_core_disj_Zext
        ((oc.toF3S2.clean.capB_disj_whitney m m).mono_left M_B.disc.range_core_subset)
    obtain ⟨M_B_thin, r₀, hr₀_pos, hr₀_lt, hThin_collar, hThin_sub, hThin_ext, hThin_ns_in, hThin_snd_collar⟩ :=
      exists_capB_twoStep_slabThin C hR4 M_B hMB_collar
        hZextS_cl hZns_m_cl hSlab_disj_ZextS hCore_disj_ZextS hMB_inner_disj_Zns
    -- Step 3: Build exact-neck contraction sphere `D_m` at `η_sph := extra05_r1PreSlabRadius η_fill`!
    have hChart_small : ∀ t : HalfLine,
        stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
          chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t := fun t =>
      (sub24_pieceTwoRound_le_chain3_preSlab2 η_fill t).trans
        (chainControlRadius_le_self (sub24_r1PreSlab2 η_fill) (by omega) t)
    obtain ⟨D_m, hDm_neck, _, hDm_core_eq⟩ :=
      SwarmV5.exists_swarmRound2_exact_contraction_of_capB Qv hLift m M_B_thin hThin_collar
        (fun s l => (hThin_ext s).mono_right fun _ hy =>
          Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩)))))
        (fun s l => (hThin_ext s).mono_right fun _ hy => by
          by_cases hlm : l = m
          · subst hlm; exact Or.inr hy
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlm⟩, hy⟩)))))
        ((oc.capB_small_preSlab2 m).mono hThin_sub) hChart_small
    have hDm_core_mem : ∀ x ∈ Set.range D_m.sphere.core,
        (∃ u ∈ swarmContractionNeck,
          C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) = x) ∨
        (∃ (s : Bool) (u : ClosedD2), M_B_thin.disc.framing (u, swarmContractionOffset s) = x) := by
      intro x hx
      rw [hDm_core_eq] at hx
      rcases hx with (⟨u, hu, hEq⟩ | ⟨u, hEq⟩) | ⟨u, hEq⟩
      · exact Or.inl ⟨u, hu, hEq⟩
      · exact Or.inr ⟨true, u, hEq⟩
      · exact Or.inr ⟨false, u, hEq⟩
    have hDm_core_sub_star : Set.range D_m.sphere.core ⊆ C.imgBall ∪ Set.range M_B.disc.framing := by
      intro x hx
      rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
      · exact Or.inl (hNS_sub_img m (by rw [hNS_eq_img m]; exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩))
      · exact Or.inr (hThin_sub ⟨(u, swarmContractionOffset s), rfl⟩)
    have hDm_disj_Zext : Disjoint (Set.range D_m.sphere.core) Z_ext := by
      rw [Set.disjoint_left]; intro x hx hz
      rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
      · exact Set.disjoint_left.mp hNS_disj_Zext
          (by rw [hNS_eq_img m]; exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩) hz
      · exact Set.disjoint_left.mp (hThin_ext s) ⟨u, rfl⟩ (Or.inl hz)
    -- Step 4: Choose `sub24ChartAngSlide` fixing `Z_fix := Z_ext ∪ whitney m .core ∪ A_in ∪ stage3WhitneyObstacle`!
    let A_in : Set M := ⋃ s : Bool, (fun u : ClosedD2 => M_B_thin.disc.framing (u, swarmContractionOffset s)) ''
      {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀}
    have hAin_cpt : IsCompact A_in := by
      refine isCompact_iUnion fun s => ?_
      have hcl : IsClosed {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀} :=
        isClosed_le continuous_subtype_val.norm continuous_const
      exact hcl.isCompact.image
        (M_B_thin.disc.framing.continuous.comp (continuous_id.prodMk continuous_const))
    have hAin_disj_Zns : Disjoint A_in Z_ns_m := by
      refine disjoint_iUnion_left.mpr fun s => Set.disjoint_left.mpr fun x ⟨u, hu, hEq⟩ hns => ?_
      dsimp only at hEq; rw [← hEq] at hns
      exact hThin_ns_in s u hu hns
    have hKsup_sub_Zns : C.scaledEmbed '' sub24_Ksup_model ⊆ Z_ns_m := by
      intro x hx
      rcases sub24_Ksup_image_subset_body_union_outerSlab Qv hLift m hx with hB | hS
      · exact Or.inr (Or.inl hB)
      · exact Or.inl (by rw [hNS_eq_img m]; exact Set.image_mono Set.subset_union_right hS)
    let Z_fix : Set M := Z_ext ∪ Set.range (Qv.Q.S.whitney m).core ∪ A_in ∪ stage3WhitneyObstacle P Qv.Q.S.F'
    have hZfix_cl : IsClosed Z_fix :=
      ((hZext_cl.union (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed).union
        hAin_cpt.isClosed).union Qv.Q.S.isClosed_obstacleW
    have hKsup_disj_Zfix : Disjoint (C.scaledEmbed '' sub24_Ksup_model) Z_fix :=
      Disjoint.union_right (Disjoint.union_right (Disjoint.union_right hKsup_disj_Zext
        ((sub24_Ksup_union_disj_whitney Qv hLift m).mono_right
          (Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' sub24_Ksup_model) m)).symm)
        (hAin_disj_Zns.mono_right hKsup_sub_Zns).symm)
        ((sub24_Ksup_union_disj_stage3Obs Qv hLift).mono_left
          (Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' sub24_Ksup_model) m))
    let Z_euc_fix : Set Euc4 := Metric.closedBall (0 : Euc4) 3 ∩ C.scaledEmbed ⁻¹' Z_fix
    have hZeuc_cl : IsClosed Z_euc_fix := by
      have hcont : ContinuousOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 3) :=
        (C.scaledEmbed_continuousOn hR4.le).mono (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4))
      exact hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hZfix_cl
    have hZeuc_disj : Disjoint sub24_Ksup_model Z_euc_fix := by
      rw [Set.disjoint_left]; rintro z hzK ⟨_, hzF⟩
      exact Set.disjoint_left.mp hKsup_disj_Zfix ⟨z, hzK, rfl⟩ hzF
    obtain ⟨ε, η_s, hε0, hε, hη0, hη, hAng_fix⟩ :=
      sub24_exists_angSlide_params_fixing_closed hZeuc_cl hZeuc_disj
    obtain ⟨Φ_sl, hΦ_K, hΦ_out, hΦ_img⟩ := sub24ChartAngSlide_exists C hR4 hε0 hε hη0 hη
    have hΦ_fixes_Zfix : ∀ x ∈ Z_fix, Φ_sl x = x := fun x hx => by
      by_cases h3 : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 3
      · rcases h3 with ⟨z, hz, rfl⟩
        rw [hΦ_K z (Metric.ball_subset_closedBall hz), hAng_fix z ⟨Metric.ball_subset_closedBall hz, hx⟩]
      · exact hΦ_out x h3
    -- `Φ_sl '' Set.range D_m.sphere.core` avoids `b_B m`!
    let bB_m : Set M := Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map
    have hbB_m_eq : bB_m = C.scaledEmbed ''
        (swarmModelMeridianB.framing '' (Subtype.val '' (Set.univ : Set attachingRegion))) := by
      ext x; constructor
      · rintro ⟨p, rfl⟩
        refine ⟨swarmModelMeridianB.framing p.1, ⟨p.1, ⟨p, trivial, rfl⟩, rfl⟩, ?_⟩
        unfold extra05_capBIdx
        rw [hLift.basisB_map_eq m p, swarmModelMeridianB.agrees_boundary p]
      · rintro ⟨_, ⟨_, ⟨p, -, rfl⟩, rfl⟩, rfl⟩
        refine ⟨p, ?_⟩
        unfold extra05_capBIdx
        rw [hLift.basisB_map_eq m p, swarmModelMeridianB.agrees_boundary p]
    have hbB_m_cl : IsClosed bB_m :=
      (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.continuous).isClosed
    have hΦ_core_disj_bB : Disjoint (Φ_sl '' Set.range D_m.sphere.core) bB_m := by
      rw [Set.disjoint_left]; rintro y ⟨x, hx, rfl⟩ hyB
      rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
      · have hz3 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 3 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)
            (v0ModelExactNeck_fst_snd hu).2.2.2.2.2)
        rw [hΦ_K _ hz3] at hyB
        rw [hbB_m_eq] at hyB
        rcases hyB with ⟨w, hw, hwEq⟩
        have hsw4 : (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ∈
            Metric.closedBall (0 : Euc4) 4 := by
          rw [mem_closedBall_zero_iff, sub24AngSlide_norm]
          exact (mem_closedBall_zero_iff.mp hz3).trans (by norm_num)
        have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 := by
          rcases hw with ⟨_, ⟨p, -, rfl⟩, rfl⟩
          exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
        have hEqw := C.scaledEmbed_injOn hR4.le hsw4 hw4 hwEq.symm
        exact sub24AngSlide_neckAndContractionSlab_disj_bdyB hε0 hε hη0 hη
          (Or.inl ⟨u, hu, rfl⟩) (hEqw ▸ hw)
      · by_cases hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
        · let p_h : StandardHandle := (u, swarmContractionOffset s)
          rw [hThin_collar p_h hge] at hyB
          have hz3 : swarmModelMeridianB.framing p_h ∈ Metric.closedBall (0 : Euc4) 3 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p_h, rfl⟩))
          rw [hΦ_K _ hz3] at hyB
          rw [hbB_m_eq] at hyB
          rcases hyB with ⟨w, hw, hwEq⟩
          have hsw4 : (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv (swarmModelMeridianB.framing p_h) ∈
              Metric.closedBall (0 : Euc4) 4 := by
            rw [mem_closedBall_zero_iff, sub24AngSlide_norm]
            exact (mem_closedBall_zero_iff.mp hz3).trans (by norm_num)
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 := by
            rcases hw with ⟨_, ⟨p, -, rfl⟩, rfl⟩
            exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
          have hEqw := C.scaledEmbed_injOn hR4.le hsw4 hw4 hwEq.symm
          exact sub24AngSlide_neckAndContractionSlab_disj_bdyB hε0 hε hη0 hη
            (Or.inr ⟨s, u, hge, rfl⟩) (hEqw ▸ hw)
        · push Not at hge
          by_cases hmid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
          · obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, hz_snd_lt⟩ := hThin_snd_collar s u hmid hge
            have hz0_3 : z0 ∈ Metric.closedBall (0 : Euc4) 3 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hz0_b2)
            have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4) hz0_3
            rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz_snd_lt
            rw [← hz0_eq, hΦ_K z0 hz0_3, hbB_m_eq] at hyB
            rcases hyB with ⟨_, ⟨_, ⟨p, -, rfl⟩, rfl⟩, hwEq⟩
            have hsw4 : (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z0 ∈ Metric.closedBall (0 : Euc4) 4 := by
              rw [mem_closedBall_zero_iff, sub24AngSlide_norm]
              exact (mem_closedBall_zero_iff.mp hz0_3).trans (by norm_num)
            have hw4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
            have hEqw := C.scaledEmbed_injOn hR4.le hsw4 hw4 hwEq.symm
            have hlo := (sub24_meridianB_bdy_bounds p).2.2.1
            rw [← hEqw, sub24AngSlide_snd] at hlo
            linarith
          · push Not at hmid
            have hxA : M_B_thin.disc.framing (u, swarmContractionOffset s) ∈ A_in :=
              Set.mem_iUnion.mpr ⟨s, u, hmid.le, rfl⟩
            rw [hΦ_fixes_Zfix _ (Or.inl (Or.inr hxA))] at hyB
            exact Set.disjoint_left.mp hAin_disj_Zns hxA
              (Or.inr (Or.inl ((Qv.Q.transverseSurface m).body.basisB_subset _ hyB)))
    -- Apply `Φ_sl` to `D_m.sphere` to obtain `S_sl`:
    have hΦ_obs : Disjoint (Φ_sl '' Set.range D_m.sphere.framing) (stage3WhitneyObstacle P Qv.Q.S.F') := by
      rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hyK
      have hEq : Φ_sl (Φ_sl x) = Φ_sl x := hΦ_fixes_Zfix (Φ_sl x) (Or.inr hyK)
      have hxx : Φ_sl x = x := Φ_sl.toHomeomorph.injective hEq
      exact Set.disjoint_left.mp D_m.sphere.disjoint_K hx (hxx ▸ hyK)
    obtain ⟨S_sl, hSsl_fr, hSsl_ext, hSsl_reg⟩ :=
      exists_regular_sphere_mapDiffeo_M D_m.sphere Φ_sl hΦ_obs D_m.regular
    have hSsl_core : ∀ q : SphereS2, S_sl.core q = Φ_sl (D_m.sphere.core q) := fun q => by
      change S_sl.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _; rw [hSsl_fr]; rfl
    have hSsl_disj_Zext_bB : Disjoint (Set.range S_sl.core) (Z_ext ∪ bB_m) := by
      refine Disjoint.union_right ?_ (by
        have hEq : Set.range S_sl.core = Φ_sl '' Set.range D_m.sphere.core := by
          ext y; simp [hSsl_core]
        rw [hEq]; exact hΦ_core_disj_bB)
      rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hz
      rw [hSsl_core q] at hz
      have hEq := hΦ_fixes_Zfix _ (Or.inl (Or.inl (Or.inl hz)))
      have hxx : Φ_sl (D_m.sphere.core q) = D_m.sphere.core q := Φ_sl.toHomeomorph.injective hEq
      exact Set.disjoint_left.mp hDm_disj_Zext ⟨q, rfl⟩ (hxx ▸ hz)
    -- Step 5: Compactness thresholds for `v0ChartPush C δ` applied to `S_sl`!
    obtain ⟨δ_diffeo, hδd_pos, _, hδd_mk⟩ := exists_v0Scale1_diffeo_thresh
    obtain ⟨δ_ext, hδext_pos, _, hδext_clear⟩ := v0ChartPush_compact_avoids_closed C hR4
      (isCompact_range S_sl.core.continuous) (hZext_cl.union hbB_m_cl) hSsl_disj_Zext_bB
    obtain ⟨δ_obs, hδobs_pos, _, hδobs_clear⟩ := v0ChartPush_compact_avoids_closed C hR4
      (isCompact_range S_sl.framing.continuous) Qv.Q.S.isClosed_obstacleW S_sl.disjoint_K
    obtain ⟨δ_in, hδin_pos, _, hδin_clear⟩ := v0ChartPush_compact_avoids_closed C hR4
      hAin_cpt hZns_m_cl hAin_disj_Zns
    -- Pole neighborhood `U_pole` (unchanged from `V0_01`!):
    let U_pole : Set SphereS2 := {y : SphereS2 | |y.1 2| < 1 / 2 ∧
      cliffRhoSq (swarmBlendNeckShifted (1 / 16) (y.1, 0)) < (cliffR0 / 2) ^ 2}
    have hUpole_open : IsOpen U_pole :=
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const).inter
        (isOpen_lt (continuous_cliffRhoSq.comp
          ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const)))
          continuous_const)
    have hpole_mem_U : swarmContractionHitPole ∈ U_pole := by
      refine ⟨by simp [swarmContractionHitPole], ?_⟩
      rw [swarmBlendNeckShifted_hitPole (1 / 16)]
      have h0 : cliffRhoSq (DiffTop.cliffordParam 1 (0, 0)) = 0 := by
        have hn1 : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
          have hsq : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
          nlinarith [norm_nonneg (euc4FstCLM (DiffTop.cliffordParam 1 (0, 0)))]
        have hn2 : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
          have hsq : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
          nlinarith [norm_nonneg (euc4SndCLM (DiffTop.cliffordParam 1 (0, 0)))]
        unfold cliffRhoSq; rw [hn1, hn2]; norm_num
      rw [h0]; nlinarith [cliffR0_pos]
    have hAout_cpt : IsCompact (S_sl.core '' U_poleᶜ) :=
      hUpole_open.isClosed_compl.isCompact.image S_sl.core.continuous
    have hAout_disj_W : Disjoint (S_sl.core '' U_poleᶜ) (Set.range (Qv.Q.S.whitney m).core) := by
      rw [Set.disjoint_left]; rintro _ ⟨y, hyU, rfl⟩ ⟨x, hx⟩
      rw [hSsl_core y] at hx
      have hfix := hΦ_fixes_Zfix ((Qv.Q.S.whitney m).core x) (Or.inl (Or.inl (Or.inr ⟨x, rfl⟩)))
      have hx' : (Qv.Q.S.whitney m).core x = D_m.sphere.core y :=
        Φ_sl.toHomeomorph.injective (hfix.trans hx)
      have hEq := (D_m.unique_whitney_hit m x y hx').2.2
      exact hyU (hEq ▸ hpole_mem_U)
    obtain ⟨δ_uniq, hδuniq_pos, _, hδuniq_clear⟩ := v0ChartPush_compact_avoids_closed C hR4 hAout_cpt
      (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed hAout_disj_W
    -- Shifted pole avoids `B_bad` of `Qv.Q.S.whitney m`:
    let B_bad : Set ClosedD2 := {x : ClosedD2 | 1 / 2 ≤ ‖(x : Euc 2)‖} ∪
      ⋃ j : Fin (S1.C m).g, {x : ClosedD2 | ‖(x : Euc 2) - (S1.C m).u j‖ ≤ (S1.δ m).1 j}
    have hBbad_cl : IsClosed B_bad :=
      (isClosed_le continuous_const continuous_subtype_val.norm).union
        (isClosed_iUnion_of_finite fun j =>
          isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)
    let Z_bad : Set M := (Qv.Q.S.whitney m).core '' B_bad
    have hZbad_cl : IsClosed Z_bad := (hBbad_cl.isCompact.image (Qv.Q.S.whitney m).core.continuous).isClosed
    have hq_not_Zbad : Disjoint ({Qv.Q.q m} : Set M) Z_bad := by
      rw [Set.disjoint_singleton_left]; rintro ⟨x, hx_bad, hx_eq⟩
      obtain ⟨x₀, hx₀_eq, _, hx₀_band, hx₀_uniq⟩ := Qv.Q.private_hit_room m
      have hxx0 : x = x₀ := congrArg Prod.snd (hx₀_uniq m x hx_eq)
      subst hxx0
      rcases hx_bad with hge | hj_mem
      · change (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ at hge
        linarith [Qv.Q.bandStart_lt_half m, hx₀_band]
      · rcases Set.mem_iUnion.mp hj_mem with ⟨j, hj⟩
        change ‖(x : Euc 2) - (S1.C m).u j‖ ≤ (S1.δ m).1 j at hj
        linarith [(S1.C m).private_hit_clear x hx₀_eq j, ((S1.δ m).2 j).2]
    obtain ⟨δ_bad, hδbad_pos, _, hδbad_clear⟩ :=
      v0ChartPush_compact_avoids_closed C hR4 isCompact_singleton hZbad_cl hq_not_Zbad
    let δ_min : ℝ := min (min (min δ_diffeo (cliffR0 / 8)) (min δ_ext δ_obs)) (min δ_in (min δ_uniq δ_bad))
    let δ : ℝ := δ_min / 2
    have hδmin_pos : 0 < δ_min :=
      lt_min (lt_min (lt_min hδd_pos (by linarith [cliffR0_pos])) (lt_min hδext_pos hδobs_pos))
        (lt_min hδin_pos (lt_min hδuniq_pos hδbad_pos))
    have hδ_pos : 0 < δ := half_pos hδmin_pos
    have hδ_lt_min : δ < δ_min := half_lt_self hδmin_pos
    have hδ_lt_d : δ < δ_diffeo :=
      hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hδ_lt_cliff : δ < cliffR0 / 4 := by
      have h1 : δ < cliffR0 / 8 :=
        hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
      linarith [cliffR0_pos]
    have hδ_lt_ext : δ < δ_ext :=
      hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hδ_lt_obs : δ < δ_obs :=
      hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hδ_lt_in : δ < δ_in :=
      hδ_lt_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_lt_uniq : δ < δ_uniq :=
      hδ_lt_min.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hδ_lt_bad : δ < δ_bad :=
      hδ_lt_min.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hδ1 : δ < 1 := by linarith [cliffR0_lt_16]
    -- Step 6: Lift `v0Scale1 δ` to `Ψ_δ`, apply to `S_sl`, and shrink normal fibers via `V0_01`!
    obtain ⟨ψ_δ, hψ_δ⟩ := hδd_mk δ hδ_pos.le hδ_lt_d.le
    obtain ⟨Ψ_δ, hΨ_δ⟩ := v0ChartPush_diffeo C hR4 ψ_δ hψ_δ
    have hΨ_obs : Disjoint (Ψ_δ '' Set.range S_sl.framing) (stage3WhitneyObstacle P Qv.Q.S.F') := by
      have hEq : Ψ_δ '' Set.range S_sl.framing = v0ChartPush C δ '' Set.range S_sl.framing := by
        ext y; simp [hΨ_δ]
      rw [hEq]; exact hδobs_clear δ hδ_pos.le hδ_lt_obs.le
    obtain ⟨S_raw, hSraw_fr, hSraw_ext, hSraw_reg⟩ :=
      exists_regular_sphere_mapDiffeo_M S_sl Ψ_δ hΨ_obs hSsl_reg
    have hSraw_core : ∀ q : SphereS2, S_raw.core q = v0ChartPush C δ (Φ_sl (D_m.sphere.core q)) := fun q => by
      change S_raw.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [hSraw_fr, hΨ_δ, ← hSsl_core q]; rfl
    have hSraw_core_sub_star : Set.range S_raw.core ⊆ C.imgBall ∪ Set.range M_B.disc.framing := by
      rintro _ ⟨q, rfl⟩
      rw [hSraw_core q]
      have hSsl_sub : Φ_sl (D_m.sphere.core q) ∈ C.imgBall ∪ Set.range M_B.disc.framing := by
        by_cases h3 : D_m.sphere.core q ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 3
        · exact Or.inl (hΦ_img _ (C.scaledEmbed_subset_imgBall hR4.le
            ((Set.image_mono (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4)))) h3)))
        · rw [hΦ_out _ h3]; exact hDm_core_sub_star ⟨q, rfl⟩
      by_cases h3 : Φ_sl (D_m.sphere.core q) ∈ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3
      · exact Or.inl (v0ChartPush_maps_imgBall C hR4 hδ_pos.le hδ1.le
          (C.scaledEmbed_subset_imgBall hR4.le
            ((Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4))) h3)))
      · rw [v0ChartPush_eq_self_outside C hR4 δ h3]; exact hSsl_sub
    have hPre_1lip : ∀ a b : HalfLine,
        |extra05_r1PreSlabRadius η_fill a - extra05_r1PreSlabRadius η_fill b| ≤ dist a b := by
      unfold extra05_r1PreSlabRadius; exact chainControlRadius_one_lipschitz _ (by omega)
    obtain ⟨S_fin, hSfin_core_eq, hSfin_ext0, hSfin_reg, hSfin_small⟩ :=
      v0_exists_normalShrink_hasControlDiameter P.continuous_r (extra05_r1PreSlabRadius η_fill) hPre_1lip
        S_raw hSraw_reg fun x hx y hy =>
          sub24_star_union_tight_diameter_preSlab Qv oc m x (hSraw_core_sub_star hx) y (hSraw_core_sub_star hy)
    have hSfin_core : ∀ q : SphereS2, S_fin.core q = v0ChartPush C δ (Φ_sl (D_m.sphere.core q)) := fun q =>
      (hSfin_core_eq q).trans (hSraw_core q)
    -- Step 7: Verify ALL clearances on `Set.range S_fin.core`!
    have hSfin_disj_Zext_bB : Disjoint (Set.range S_fin.core) (Z_ext ∪ bB_m) := by
      rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hx
      rw [hSfin_core q, ← hSsl_core q] at hx
      exact Set.disjoint_left.mp (hδext_clear δ hδ_pos.le hδ_lt_ext.le) ⟨S_sl.core q, ⟨q, rfl⟩, rfl⟩ hx
    -- Helper: classify every `x ∈ Set.range S_fin.core` into either `C.scaledEmbed (v0Scale1 δ (sub24AngSlide z))`
    -- for `z ∈ v0ModelNeckAndSlab`, OR `C.scaledEmbed (v0Scale1 δ (sub24AngSlide z0))` with `‖snd z0‖ < 63/128`,
    -- OR `v0ChartPush C δ a` for `a ∈ A_in`!
    have hSfin_cases : ∀ q : SphereS2,
        (∃ z ∈ v0ModelNeckAndSlab,
          S_fin.core q = C.scaledEmbed (v0Scale1 δ ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z))) ∨
        (∃ z0 ∈ Metric.ball (0 : Euc4) 2, ‖euc4SndCLM z0‖ < 63 / 128 ∧
          S_fin.core q = C.scaledEmbed (v0Scale1 δ ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z0))) ∨
        (∃ a ∈ A_in, S_fin.core q = v0ChartPush C δ a) := by
      intro q
      rcases hDm_core_mem (D_m.sphere.core q) ⟨q, rfl⟩ with ⟨u, hu, huEq⟩ | ⟨s, u, huEq⟩
      · left
        have hz2 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.ball (0 : Euc4) 2 :=
          (v0ModelExactNeck_fst_snd hu).2.2.2.2.2
        have hz3 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 3 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hz2)
        have hsz4 : (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ∈
            Metric.closedBall (0 : Euc4) 4 := by
          rw [mem_closedBall_zero_iff, sub24AngSlide_norm]
          exact (mem_closedBall_zero_iff.mp hz3).trans (by norm_num)
        refine ⟨swarmBlendNeckShifted (1 / 16) (u.1, 0), Or.inl ⟨u, hu, rfl⟩, ?_⟩
        rw [hSfin_core q, ← huEq, hΦ_K _ hz3, v0ChartPush_scaledEmbed C hR4 δ hsz4]
      · by_cases hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
        · left
          let p_h : StandardHandle := (u, swarmContractionOffset s)
          have hp_w1 : (p_h.2 : Euc 2) 1 = 0 := by cases s <;> simp [p_h, swarmContractionOffset]
          have hz2 : swarmModelMeridianB.framing p_h ∈ Metric.ball (0 : Euc4) 2 :=
            swarmModelMeridianB_framing_subset_ball2 ⟨p_h, rfl⟩
          have hz3 : swarmModelMeridianB.framing p_h ∈ Metric.closedBall (0 : Euc4) 3 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hz2)
          have hsz4 : (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv (swarmModelMeridianB.framing p_h) ∈
              Metric.closedBall (0 : Euc4) 4 := by
            rw [mem_closedBall_zero_iff, sub24AngSlide_norm]
            exact (mem_closedBall_zero_iff.mp hz3).trans (by norm_num)
          refine ⟨swarmModelMeridianB.framing p_h, Or.inr ⟨p_h, ⟨hge, hp_w1⟩, rfl⟩, ?_⟩
          rw [hSfin_core q, ← huEq, hThin_collar p_h hge, hΦ_K _ hz3, v0ChartPush_scaledEmbed C hR4 δ hsz4]
        · push Not at hge
          by_cases hmid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
          · right; left
            obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, hz_snd_lt⟩ := hThin_snd_collar s u hmid hge
            have hz0_3 : z0 ∈ Metric.closedBall (0 : Euc4) 3 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hz0_b2)
            have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4) hz0_3
            have hsz4 : (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z0 ∈ Metric.closedBall (0 : Euc4) 4 := by
              rw [mem_closedBall_zero_iff, sub24AngSlide_norm]
              exact (mem_closedBall_zero_iff.mp hz0_3).trans (by norm_num)
            rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz_snd_lt
            refine ⟨z0, hz0_b2, hz_snd_lt, ?_⟩
            rw [hSfin_core q, ← huEq, ← hz0_eq, hΦ_K z0 hz0_3, v0ChartPush_scaledEmbed C hR4 δ hsz4]
          · right; right
            push Not at hmid
            have ha : M_B_thin.disc.framing (u, swarmContractionOffset s) ∈ A_in :=
              Set.mem_iUnion.mpr ⟨s, u, hmid.le, rfl⟩
            refine ⟨_, ha, ?_⟩
            rw [hSfin_core q, ← huEq, hΦ_fixes_Zfix _ (Or.inl (Or.inr ha))]
    -- Helper: `‖v0Scale1 δ (sub24AngSlide z)‖ ≤ 4` for `z ∈ ball 0 2`:
    have hSS_mem4 {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2) :
        v0Scale1 δ ((sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv z) ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      exact (v0Scale1_norm_le hδ_pos.le hδ1.le _).trans
        (by rw [sub24AngSlide_norm]; exact (mem_ball_zero_iff.mp hz).le.trans (by norm_num))
    -- (1) Disjoint from `exactNeckAndSlab Qv m`:
    have hSfin_disj_NS_m : Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hns
      rcases hSfin_cases q with ⟨z, hz, hEq⟩ | ⟨z0, hz0_b2, hz0_lt, hEq⟩ | ⟨a, ha, hEq⟩
      · rw [hEq, hNS_eq_img m] at hns
        rcases hns with ⟨w, hw, hwEq⟩
        have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelNeckAndSlab_subset_ball2 hw))
        have hEqw := C.scaledEmbed_injOn hR4.le (hSS_mem4 (v0ModelNeckAndSlab_subset_ball2 hz)) hw4 hwEq.symm
        exact sub24_slideScale1_disj_neckAndSlab hε0 hε hη0 hη hδ_pos hδ1 hz (hEqw ▸ hw)
      · rw [hEq, hNS_eq_img m] at hns
        rcases hns with ⟨w, hw, hwEq⟩
        have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelNeckAndSlab_subset_ball2 hw))
        have hEqw := C.scaledEmbed_injOn hR4.le (hSS_mem4 hz0_b2) hw4 hwEq.symm
        have h63 := (v0ModelNeckAndSlab_norm_bounds hw).2
        rw [← hEqw, v0Scale1_snd, sub24AngSlide_snd] at h63; linarith
      · rw [hEq] at hns
        exact Set.disjoint_left.mp (hδin_clear δ hδ_pos.le hδ_lt_in.le) ⟨a, ha, rfl⟩ (Or.inl hns)
    -- (2) Disjoint from `b_A m`:
    have hSfin_disj_bA_m : Disjoint (Set.range S_fin.core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map) := by
      rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ ⟨p, hpEq⟩
      have hp_mod : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map p =
          C.scaledEmbed (swarmModelMeridianA.framing p.1) := by
        rw [hLift.basisA_map_eq m p, swarmModelMeridianA.agrees_boundary p]
      have hw4 : swarmModelMeridianA.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩))
      rcases hSfin_cases q with ⟨z, hz, hEq⟩ | ⟨z0, hz0_b2, hz0_lt, hEq⟩ | ⟨a, ha, hEq⟩
      · have hEqw := C.scaledEmbed_injOn hR4.le (hSS_mem4 (v0ModelNeckAndSlab_subset_ball2 hz)) hw4
          (hEq.symm.trans hpEq.symm |>.trans hp_mod)
        exact sub24_slideScale1_disj_bdyA hε0 hε hη0 hη hz ⟨_, ⟨p, trivial, rfl⟩, hEqw.symm⟩
      · have hEqw := C.scaledEmbed_injOn hR4.le (hSS_mem4 hz0_b2) hw4
          (hEq.symm.trans hpEq.symm |>.trans hp_mod)
        have hgt1 := sub24_meridianA_bdy_snd_gt_one p
        rw [← hEqw, v0Scale1_snd, sub24AngSlide_snd] at hgt1; linarith
      · exact Set.disjoint_left.mp (hδin_clear δ hδ_pos.le hδ_lt_in.le) ⟨a, ha, rfl⟩
          (Or.inr (Or.inl ((Qv.Q.transverseSurface m).body.basisA_subset _ ⟨p, hpEq.trans hEq⟩)))
    -- (3) Disjoint from full `v0Stage4Obs Qv`:
    have hSfin_disj_v0Stage4Obs : Disjoint (Set.range S_fin.core) (v0Stage4Obs Qv) := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (S_fin.disjoint_K.mono_left S_fin.range_core_subset) ?_) ?_) ?_
      · exact disjoint_iUnion_right.mpr fun l =>
          (hSfin_disj_Zext_bB.mono_right fun _ hy =>
            Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, Set.image_subset_range _ _ hy⟩)))))
      · refine disjoint_iUnion_right.mpr fun k => ?_
        by_cases hkm : k = m
        · subst hkm
          exact Disjoint.union_right hSfin_disj_bA_m (hSfin_disj_Zext_bB.mono_right subset_union_right)
        · refine Disjoint.union_right ?_ ?_
          · exact Set.disjoint_left.mpr fun x hx hy =>
              Set.disjoint_left.mp hSfin_disj_Zext_bB hx <|
                show x ∈ Z_ext ∪ bB_m from Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr
                  ⟨⟨k, hkm⟩, Or.inl ((Qv.Q.transverseSurface k).body.basisA_subset _ hy)⟩)))
          · exact Set.disjoint_left.mpr fun x hx hy =>
              Set.disjoint_left.mp hSfin_disj_Zext_bB hx <|
                show x ∈ Z_ext ∪ bB_m from Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr
                  ⟨⟨k, hkm⟩, Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ hy)⟩)))
      · refine disjoint_iUnion_right.mpr fun k => ?_
        by_cases hkm : k = m
        · subst hkm; exact hSfin_disj_NS_m
        · exact hSfin_disj_Zext_bB.mono_right fun _ hy =>
            Or.inl (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hkm⟩, hy⟩)))
    -- (4) Disjoint from ALL `swarmLiftParTorus l sgn α ρ` (`0 < α ≤ 1/200, 0 < ρ ≤ α/8`):
    have hSfin_disj_parTorus : ∀ l (sgn : Bool) {α ρ : ℝ}
        (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
        Disjoint (Set.range S_fin.core)
          ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
            (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
            swarmFullThickTorus4D) := fun l sgn α ρ hα0 hα hρ0 hρ => by
      by_cases hlm : l = m
      · subst hlm
        rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ ⟨w, hw, hwEq⟩
        have hpar_eq : (SwarmV5.swarmLiftParTorus Qv hLift l sgn
            (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap w =
            C.scaledEmbed (swarmParTorusMap sgn α ρ w) := rfl
        have hw4 : swarmParTorusMap sgn α ρ w ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn
            (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ) hw)
        rcases hSfin_cases q with ⟨z, hz, hEq⟩ | ⟨z0, hz0_b2, hz0_lt, hEq⟩ | ⟨a, ha, hEq⟩
        · have hEqw := C.scaledEmbed_injOn hR4.le (hSS_mem4 (v0ModelNeckAndSlab_subset_ball2 hz)) hw4
            (hEq.symm.trans hwEq.symm |>.trans hpar_eq)
          exact sub24_slideScale1_disj_parTorus hε0 hε hη0 hη hδ_pos hδ1 sgn hα0 hα hρ0 hρ hz
            ⟨w, hw, hEqw.symm⟩
        · have hEqw := C.scaledEmbed_injOn hR4.le (hSS_mem4 hz0_b2) hw4
            (hEq.symm.trans hwEq.symm |>.trans hpar_eq)
          rcases hw with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
          have hns := (swarmParTorusMap_norms sgn (extra05_abs_le_16_of_le hα0 hα) hρ0
            (extra05_rho_le_32_of_le hα hρ) hθ hφ hv).2
          have hvn : ‖normalStripMap α ρ (swarmParFlipV1 sgn v)‖ ≤ 1 :=
            normalStripMap_maps_closedD2 (extra05_abs_le_16_of_le hα0 hα) hρ0
              (extra05_rho_le_32_of_le hα hρ) (by rw [norm_swarmParFlipV1]; exact hv)
          have hvn0 : -(1 : ℝ) ≤ (normalStripMap α ρ (swarmParFlipV1 sgn v)) 0 := by
            have h0 := PiLp.norm_apply_le (normalStripMap α ρ (swarmParFlipV1 sgn v)) (0 : Fin 2)
            rw [Real.norm_eq_abs] at h0; exact (abs_le.mp (h0.trans hvn)).1
          have hvn1 : (normalStripMap α ρ (swarmParFlipV1 sgn v)) 1 ≤ 1 := by
            have h1 := PiLp.norm_apply_le (normalStripMap α ρ (swarmParFlipV1 sgn v)) (1 : Fin 2)
            rw [Real.norm_eq_abs] at h1; exact (abs_le.mp (h1.trans hvn)).2
          rw [← hEqw, v0Scale1_snd, sub24AngSlide_snd] at hns
          linarith
        · have hmem_car : v0ChartPush C δ a ∈ Qv.swarmClosedTorusCarrier l :=
            (SwarmV5.swarmLiftParTorus Qv hLift l sgn
              (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).subset_body_union_puncture
              ⟨w, hw, hwEq.trans hEq⟩
          exact Set.disjoint_left.mp (hδin_clear δ hδ_pos.le hδ_lt_in.le) ⟨a, ha, rfl⟩ (Or.inr hmem_car)
      · exact hSfin_disj_Zext_bB.mono_right fun _ hy =>
          Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlm⟩,
            (SwarmV5.swarmLiftParTorus Qv hLift l sgn
              (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).subset_body_union_puncture hy⟩)))
    -- (5) Disjoint from ALL `C_l.scaledEmbed '' v0ModelArchedCrescent`:
    have hSfin_disj_crescent : ∀ l, Disjoint (Set.range S_fin.core)
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent) := fun l => by
      have hcr_sub_car (k : Qv.Q.S.κ) :
          (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent ⊆ Qv.swarmClosedTorusCarrier k := by
        rintro _ ⟨w, hw, rfl⟩
        have hcr_b := v0ModelArchedCrescent_bounds hw
        have hrho : cliffRhoSq w ≤ cliffR0 ^ 2 := by
          unfold cliffRhoSq cliffR0
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          nlinarith [hcr_b.2.2.2.1]
        exact sub24_cliffRhoSq_le_mem_carrier Qv hLift k hrho
      by_cases hlm : l = m
      · subst hlm
        rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ ⟨w, hw, hwEq⟩
        have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelArchedCrescent_bounds hw).2.2.2.2.2.1)
        rcases hSfin_cases q with ⟨z, hz, hEq⟩ | ⟨z0, hz0_b2, hz0_lt, hEq⟩ | ⟨a, ha, hEq⟩
        · have hEqw := C.scaledEmbed_injOn hR4.le (hSS_mem4 (v0ModelNeckAndSlab_subset_ball2 hz)) hw4
            (hEq.symm.trans hwEq.symm)
          exact sub24_slideScale1_disj_archedCrescent hε0 hε hη0 hη hδ_pos hδ1 hz (hEqw ▸ hw)
        · have hEqw := C.scaledEmbed_injOn hR4.le (hSS_mem4 hz0_b2) hw4 (hEq.symm.trans hwEq.symm)
          have hcr_b := v0ModelArchedCrescent_bounds hw
          rw [← hEqw, v0Scale1_snd, sub24AngSlide_snd] at hcr_b
          linarith [hcr_b.1, hcr_b.2.1]
        · exact Set.disjoint_left.mp (hδin_clear δ hδ_pos.le hδ_lt_in.le) ⟨a, ha, rfl⟩
            (Or.inr (hcr_sub_car l ⟨w, hw, hwEq.trans hEq⟩))
      · exact hSfin_disj_Zext_bB.mono_right fun _ hy =>
          Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlm⟩, hcr_sub_car l hy⟩)))
    -- Step 8: Unique transverse hit at `(u_hit := swarmContractionHitPole, x_hit)`!
    obtain ⟨_, hz_rho, hz_W, _⟩ := v0Scale1_cliffordParam_zero hδ_pos hδ1
    have hcl_norm3 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 3 :=
      sub24_cliffordParam_zero_norm3
    have hcl_snd1 : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 :=
      sub24_cliffordParam_zero_snd1
    have hHit_S : S_fin.core swarmContractionHitPole =
        C.scaledEmbed (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))) := by
      rw [hSfin_core swarmContractionHitPole, hDm_neck swarmContractionHitPole
        (by simp [swarmContractionNeck, swarmContractionHitPole]),
        swarmBlendNeckShifted_hitPole (1 / 16), hΦ_K _ hcl_norm3,
        sub24AngSlide_eq_self_of_snd_eq_one hε0 hε hη0 hη hcl_snd1]
      exact v0ChartPush_scaledEmbed C hR4 δ
        (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4) hcl_norm3)
    obtain ⟨x_hit, hx_hit_eq⟩ :=
      SwarmV5Geom.v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift m
        (by rw [hz_rho]; nlinarith [cliffR0_pos]) hz_W
    have hHit_not_bad : x_hit ∉ B_bad := by
      intro hbad
      obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse m
      have hpush_q : v0ChartPush C δ (Qv.Q.q m) = (Qv.Q.S.whitney m).core x_hit := by
        rw [hx_hit_eq, hq_eq]
        exact v0ChartPush_scaledEmbed C hR4 δ
          (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4) hcl_norm3)
      exact Set.disjoint_left.mp (hδbad_clear δ hδ_pos.le hδ_lt_bad.le)
        ⟨Qv.Q.q m, rfl, hpush_q⟩ ⟨x_hit, hbad, rfl⟩
    have hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2 := by
      by_contra hle; push Not at hle; exact hHit_not_bad (Or.inl hle)
    have hx_open : (x_hit : Euc 2) ∈ OpenD2 := by rw [mem_ball_zero_iff]; linarith
    have hx_ret : ∀ j : Fin (S1.C m).g, (S1.δ m).1 j < ‖(x_hit : Euc 2) - (S1.C m).u j‖ := fun j => by
      by_contra hle; push Not at hle; exact hHit_not_bad (Or.inr (Set.mem_iUnion.mpr ⟨j, hle⟩))
    have hHit_mem_base : S_fin.core swarmContractionHitPole ∈ S1.B.swarmRetainedBase S1.ρ m := by
      rw [hHit_S, ← hx_hit_eq]
      refine ⟨handleToEuc4 (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨(x_hit, ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (hx_ret j).le, rfl⟩, ?_⟩
      change (Qv.Q.S.whitney m).extMap (preparedThinMap (S1.ρ m).1 (S1.B.a m)
        (euc2ProdToEuc4 (x_hit.1, (0 : Euc 2)))) = (Qv.Q.S.whitney m).core x_hit
      rw [preparedThinMap_product_eq_v3, smul_zero]
      exact (Qv.Q.S.whitney m).extMap_eq (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hHit_uniq : ∀ y : SphereS2, S_fin.core y ∈ Set.range (Qv.Q.S.whitney m).core →
        y = swarmContractionHitPole := by
      intro y hyW
      by_cases hyU : y ∈ U_pole
      · have hy_neck : y ∈ swarmContractionNeck := hyU.1.le
        have hyn_eq := hDm_neck y hy_neck
        let w0 : Euc4 := swarmBlendNeckShifted (1 / 16) (y.1, 0)
        have hw0_b2 : w0 ∈ Metric.ball (0 : Euc4) 2 := (v0ModelExactNeck_fst_snd hy_neck).2.2.2.2.2
        have hw0_3 : w0 ∈ Metric.closedBall (0 : Euc4) 3 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hw0_b2)
        let w1 : Euc4 := (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv w0
        have hw1_2 : ‖w1‖ ≤ 2 := by rw [sub24AngSlide_norm]; exact (mem_ball_zero_iff.mp hw0_b2).le
        have hw1_4 : w1 ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) (mem_closedBall_zero_iff.mpr hw1_2)
        have hSy : S_fin.core y = C.scaledEmbed (v0Scale1 δ w1) := by
          rw [hSfin_core y, hyn_eq, hΦ_K w0 hw0_3, v0ChartPush_scaledEmbed C hR4 δ hw1_4]
        have hw1_rho : cliffRhoSq w1 < (cliffR0 / 2) ^ 2 := by
          have : cliffRhoSq w1 = cliffRhoSq w0 := by
            unfold cliffRhoSq; rw [sub24AngSlide_fst_norm, sub24AngSlide_snd]
          rw [this]; exact hyU.2
        have hw1_n1 : ‖euc4FstCLM w1‖ ≤ 1 := by
          rw [sub24AngSlide_fst_norm, (v0ModelExactNeck_fst_snd hy_neck).2.1]
          exact (swarmR1_bounds (y.1 2)).2
        have hrho_sc : cliffRhoSq (v0Scale1 δ w1) ≤ cliffR0 ^ 2 :=
          sub24_cliffRhoSq_scale1_le hδ_pos hδ1 hδ_lt_cliff hw1_2 hw1_rho hw1_n1
        have hmem_car : S_fin.core y ∈ Qv.swarmClosedTorusCarrier m := by
          rw [hSy]; exact sub24_cliffRhoSq_le_mem_carrier Qv hLift m hrho_sc
        obtain ⟨w', ⟨hw'Q, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model m ⟨hyW, hmem_car⟩
        have hsc_w' : v0Scale1 δ w1 = w' := C.scaledEmbed_injOn hR4.le
          (hSS_mem4 hw0_b2) hw'4 (hSy.symm.trans hw'Eq.symm)
        have hw1_Q : w1 ∈ DiffTop.ModelWhitneyQuarter :=
          (v0Scale1_mem_modelWhitneyQuarter_iff hδ_pos hδ1 hw1_2).mp (hsc_w'.symm ▸ hw'Q)
        have hw0_Q : w0 ∈ DiffTop.ModelWhitneyQuarter := by
          have hfix := sub24AngSlide_eq_self_of_whitneyQuarter hε0 hε hη0 hη hw1_Q
          have hEq : w0 = w1 := (sub24AngSlideDiffeo hε0 hε hη0 hη).toEquiv.injective hfix.symm
          exact hEq.symm ▸ hw1_Q
        exact (swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hy_neck).mp hw0_Q
      · exfalso
        rw [hSfin_core y, ← hSsl_core y] at hyW
        exact Set.disjoint_left.mp (hδuniq_clear δ hδ_pos.le hδ_lt_uniq.le)
          ⟨S_sl.core y, ⟨y, hyU, rfl⟩, rfl⟩ hyW
    -- Local agreement near `(swarmContractionHitPole, 0)` (where `|q 2| < 1/3 → ‖snd‖ = 1 → Φ_sl = id`!):
    have hExt_near : (fun v : Euc 2 => S_fin.extMap
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) =ᶠ[𝓝 (0 : Euc 2)]
        fun v : Euc 2 => C.scaledEmbed
          (v0Scale1 δ (swarmBlendNeckShifted (1 / 16)
            (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))) := by
      have hcont_z2 : Continuous (fun v : Euc 2 =>
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v)) 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          ((contDiff_sphereReflectTo _).continuous.comp contDiff_sphereS2HemispherePlus.continuous)
      have h0_lt : |(sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0)) 2| < 1 / 3 := by
        rw [sub24_sphereReflectTo_hitPole_zero]; simp [swarmContractionHitPole]
      filter_upwards [(isOpen_lt hcont_z2.abs continuous_const).mem_nhds h0_lt] with v hv
      let q : SphereS2 := ⟨sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v),
        sphereReflectTo_mem_sphere swarmContractionHitPole (sphereS2HemispherePlus_mem_sphere v)⟩
      have hq_neck : q ∈ swarmContractionNeck := le_trans hv.le (by norm_num)
      have hz3 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) 3 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)
          (v0ModelExactNeck_fst_snd hq_neck).2.2.2.2.2)
      have hsq : (q.1 2) ^ 2 ≤ 235 / 1000 := by
        have hab := abs_lt.mp hv
        change -(1 / 3 : ℝ) < q.1 2 ∧ q.1 2 < 1 / 3 at hab
        nlinarith
      have hsnd1 : ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (q.1, 0))‖ = 1 := by
        rw [(v0ModelExactNeck_fst_snd hq_neck).2.2.1, swarmBeta_eq_zero hsq]; ring
      change S_fin.extMap (q.1, 0) = C.scaledEmbed (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
      rw [hSfin_ext0 q, hSraw_ext (q.1, 0), hΨ_δ, hSsl_ext (q.1, 0),
        D_m.sphere.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
      change v0ChartPush C δ (Φ_sl (D_m.sphere.core q)) = _
      rw [hDm_neck q hq_neck, hΦ_K _ hz3,
        sub24AngSlide_eq_self_of_snd_eq_one hε0 hε hη0 hη hsnd1,
        v0ChartPush_scaledEmbed C hR4 δ (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4) hz3)]
    have hTransv := v0_shifted_hit_transverse Qv hLift m S_fin hδ_pos hδ_lt_cliff
      hx_open hx_hit_eq hHit_S hExt_near
    refine ⟨S_fin, x_hit, hSfin_reg, hSfin_small,
      fun l j => hSfin_disj_Zext_bB.mono_right fun _ hy =>
        Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨l, j, hy⟩))))),
      fun l hml => hSfin_disj_Zext_bB.mono_right fun _ hy =>
        Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hml.symm⟩, hy⟩)))),
      fun l hml => hSfin_disj_Zext_bB.mono_right fun _ hy =>
        Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hml.symm⟩, hy⟩))))),
      fun l j hj => hSfin_disj_Zext_bB.mono_right fun _ hy =>
        Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨l, ⟨j, hj⟩, hy⟩)))),
      hSfin_disj_v0Stage4Obs,
      fun l => hSfin_disj_Zext_bB.mono_right fun _ hy =>
        Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩)))),
      hSfin_disj_parTorus, hSfin_disj_crescent,
      hx_open, hx_inner, hx_ret, hHit_S.trans hx_hit_eq.symm, hHit_mem_base, hHit_uniq, hTransv⟩
  choose sph x_hit hBij hSmall hTor hForW hForRet hLoc hStage4 hCol hPar hCresc
    hxO hxI hxR hHitE hHitB hHitU hTr using hEach
  exact ⟨{
    sphere := sph
    hBij := hBij
    hSmall := hSmall
    hDisj_tor := hTor
    hDisj_foreignWhitney := hForW
    hDisj_foreignRetBase := hForRet
    hDisj_localFill_closed := hLoc
    hDisj_v0Stage4Obs := hStage4
    hDisj_collar := hCol
    hDisj_parTorus := hPar
    hDisj_crescent := hCresc
    u_hit := fun _ => swarmContractionHitPole
    x_hit := x_hit
    hx_open := hxO
    hx_inner := hxI
    hx_retained := hxR
    hHit_eq := hHitE
    hHit_mem_base := hHitB
    hHit_unique := hHitU
    hHit_transv := hTr
  }⟩

end Sub24FirstSphereFamily

#print axioms sub24_isClosed_Ksup_union
#print axioms sub24_Ksup_union_disj_whitney
#print axioms sub24_Ksup_union_disj_collar
#print axioms sub24_slideScale1_disj_neckAndSlab
#print axioms sub24_slideScale1_disj_parTorus
#print axioms sub24_slideScale1_disj_archedCrescent
#print axioms sub24_exists_firstSphereFamily_uncond

end Poincare4DModern.Core
