import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# CaseASep Module 03A: `sep.C_parB` Replacement & Combined Inner Push-Off Obstacle

Supplies the replacement constructor and closed inner obstacle analysis for `CaseASep_03B`:
1. **`caseASep_swarmParSubCap_framing_congr_half`**, **`caseASep_swarmParSubCap_range_subset`**,
   and **`caseASep_swarmParSubCap_core_eq_framing`**: exact outer-collar, range, and core formulas
   for `SmoothCap4D.swarmParSubCap`.
2. **`caseASep_replace_sep_CparB`**: replaces `sep.C_parB` in `Extra05Round1SeparatedCapsV2Gen`
   without altering `hG_eq`, `M_A1`, `M_B1`, `C_parA`, or pairings.
3. **`caseASepInnerPushoffObs`**: combined closed inner obstacle covering all `(S1.T k)` thickenings,
   `v5cStage1ExtObstacle S1 l`, outer collars, `stage3WhitneyObstacle`, `b_A ∪ b_B`,
   `extra05E_crescentUnion`, `sep.M_A1` cores, own `neck l`, and foreign `exactNeckAndSlab m`
   (`m ≠ l`), proved closed (`caseASep_innerPushoffObs_isClosed`) and disjoint from
   `(sep.M_B1 l).disc.framing '' caseASepSInner` (`caseASep_innerPushoffObs_disj_SInner`).
4. **`caseASep_MB1_half_inj_and_pw`**: proves individual injectivity and pairwise disjointness of
   `sep.M_B1` on `caseASepSHalf`, ready for `CaseASep_02`'s family thinning theorem.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SubCapHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- `SmoothCap4D.swarmParSubCap` preserves outer-half-collar agreement pointwise. -/
lemma caseASep_swarmParSubCap_framing_congr_half
    {K : Set M} {b : FramedDiskBoundary M K} (C₁ C₂ : SmoothCap4D b)
    (hHalf : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C₁.disc.framing p = C₂.disc.framing p)
    (s : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    (C₁.swarmParSubCap s ho hρ0 hρ).disc.framing p =
      (C₂.swarmParSubCap s ho hρ0 hρ).disc.framing p := by
  have hu_ge : (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv p.1.1‖ := by
    rwa [norm_swarmPuncDiskDiffeo2D]
  exact hHalf _ hu_ge

/-- The full framing range of `C.swarmParSubCap` is contained in `Set.range C.disc.framing`. -/
lemma caseASep_swarmParSubCap_range_subset
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (s : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Set.range (C.swarmParSubCap s ho hρ0 hρ).disc.framing ⊆ Set.range C.disc.framing := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, rfl⟩

/-- Explicit framing formula for the core of `C.swarmParSubCap`. -/
lemma caseASep_swarmParSubCap_core_eq_framing
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (s : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (u : ClosedD2) :
    (C.swarmParSubCap s ho hρ0 hρ).disc.core u =
      C.disc.framing
        (⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
          rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
          exact mem_closedBall_zero_iff.mp u.2⟩,
         ⟨SwarmV5.swarmCapOffset o, by
          rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
          exact ho.trans (by norm_num)⟩) := by
  let D := C.swarmParSubCap s ho hρ0 hρ
  let q : StandardHandle :=
    (⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
      rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
      exact mem_closedBall_zero_iff.mp u.2⟩,
     ⟨SwarmV5.swarmCapOffset o, by
      rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
      exact ho.trans (by norm_num)⟩)
  change D.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = C.disc.framing q
  rw [← D.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
  exact (C.swarm_parallel_coreMap_eq_v5 s ho hρ0 hρ u.1).trans (C.disc.extMap_eq q)

end SubCapHelpers

section ReplaceAndObs

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Replace `sep.C_parB` in `Extra05Round1SeparatedCapsV2Gen` while keeping `hG_eq`, `M_A1`, `M_B1`,
`C_parA`, and all pairings unchanged. -/
def caseASep_replace_sep_CparB
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (C_parB' : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
      S1.isParTorus k (j.cast (sep.hG_eq k)) → SmoothCap4D ((S1.T k).stage.toThickened.basisB j))
    (hCollar : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))) (p : StandardHandle),
      (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      let j' := j.cast (sep.hG_eq k)
      let l := S1.parTorusLabel k j' h
      let sgn := S1.parTorusSgn k j' h
      let hb := S1.parTorus_bounds k j' h
      (C_parB' k j h).disc.framing p =
        ((outCaps.toF3S2.clean.capB l).swarmParSubCap sgn
          (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.framing p)
    (hSmall : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      HasControlDiameter r η_sep (Set.range (C_parB' k j h).disc.framing))
    (hDisjM1 : ∀ m k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      Disjoint (Set.range (C_parB' k j h).disc.core)
        (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hOwnStage1 : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      Disjoint ((C_parB' k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening)
    (hExt : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      Disjoint (Set.range (C_parB' k j h).disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 k))
    (hObs : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      Disjoint ((C_parB' k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv))
    (hCresc : ∀ m k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      Disjoint ((C_parB' k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) :
    Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1 where
  hG_eq := sep.hG_eq
  M_A1 := sep.M_A1
  M_B1 := sep.M_B1
  validMB1 := sep.validMB1
  hMA1_collar := sep.hMA1_collar
  hMA1_small := sep.hMA1_small
  hMA1_outerCollar := sep.hMA1_outerCollar
  hMA1_whitney := sep.hMA1_whitney
  hMA1_inner_clear_neckSlab := sep.hMA1_inner_clear_neckSlab
  hMA1_inner_clear_capBdy := sep.hMA1_inner_clear_capBdy
  hMA1_finDP := sep.hMA1_finDP
  hMB1_inner_clear_crescent := sep.hMB1_inner_clear_crescent
  hMB1_inner_clear_capBdy := sep.hMB1_inner_clear_capBdy
  hM1_clear_stage1Tor := sep.hM1_clear_stage1Tor
  hM1_clear_retBase := sep.hM1_clear_retBase
  hM1_clear_localFill_closed := sep.hM1_clear_localFill_closed
  hM1_hit_inner := sep.hM1_hit_inner
  hM1_hit_transv := sep.hM1_hit_transv
  C_parA := sep.C_parA
  C_parB := C_parB'
  hCpar_collar := fun k j h p hp => ⟨(sep.hCpar_collar k j h p hp).1, hCollar k j h p hp⟩
  hCpar_small := fun k j h => ⟨(sep.hCpar_small k j h).1, hSmall k j h⟩
  hCpar_disj_M1 := fun m k j h => ⟨(sep.hCpar_disj_M1 m k j h).1, hDisjM1 m k j h⟩
  hCpar_open_disj_ownStage1 := fun k j h =>
    ⟨(sep.hCpar_open_disj_ownStage1 k j h).1, hOwnStage1 k j h⟩
  hCpar_clear_ext := fun k j h => ⟨(sep.hCpar_clear_ext k j h).1, hExt k j h⟩
  hCpar_open_clear_v0Stage4Obs := fun k j h =>
    ⟨(sep.hCpar_open_clear_v0Stage4Obs k j h).1, hObs k j h⟩
  hCpar_open_clear_crescent := fun m k j h =>
    ⟨(sep.hCpar_open_clear_crescent m k j h).1, hCresc m k j h⟩
  Z_fill_sep := sep.Z_fill_sep
  hZfill_closed := sep.hZfill_closed
  hZfill_disj := sep.hZfill_disj
  hM1_pair := sep.hM1_pair

/-- Combined closed inner push-off obstacle for `sep.M_B1 l`. -/
def caseASepInnerPushoffObs
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) : Set M :=
  (⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening) ∪
  SwarmV5Close.v5cStage1ExtObstacle S1 l ∪
  (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
  stage3WhitneyObstacle P Qv.Q.S.F' ∪
  (⋃ m : Qv.Q.S.κ,
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ∪
  extra05E_crescentUnion Qv ∪
  (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core) ∪
  ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) ∪
  (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1)

private lemma caseASep_exactNeckAndSlab_subset_imgBall (m : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
  rintro x (⟨u, hu, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
  · refine (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 (Or.inl ⟨u, hu, rfl⟩))), rfl⟩
  · exact caseASep_modelMeridianB_mem_imgBall m p

private lemma caseASep_exactNeck_isCompact (l : Qv.Q.S.κ) :
    IsCompact ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
    isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      continuous_subtype_val).abs continuous_const
  have hNeck_cpt : IsCompact v0ModelExactNeck :=
    hne_cl.isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
      (continuous_subtype_val.prodMk continuous_const))
  have hEq : ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) =
      (Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelExactNeck := by
    ext x; simp [v0ModelExactNeck]
  rw [hEq]
  exact hNeck_cpt.image_of_continuousOn
    (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
      fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 (Or.inl hz))))

private lemma caseASep_exactNeckAndSlab_isCompact (m : Qv.Q.S.κ) :
    IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have hsl_cl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)
  have hSlab_cpt : IsCompact ((Qv.Q.cornerChart m).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) :=
    (hsl_cl.isCompact.image swarmModelMeridianB.framing.continuous).image_of_continuousOn
      (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
        fun z ⟨p, _, hp⟩ => hp ▸ Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)))
  exact (caseASep_exactNeck_isCompact m).union hSlab_cpt

theorem caseASep_innerPushoffObs_isClosed
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) (l : Qv.Q.S.κ) :
    IsClosed (caseASepInnerPushoffObs sep l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have h1 : IsClosed (⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening) :=
    (extra05E_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed
  have h2 : IsClosed (SwarmV5Close.v5cStage1ExtObstacle S1 l) :=
    SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 l
  have h3 : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  have h4 : IsClosed (stage3WhitneyObstacle P Qv.Q.S.F') := Qv.Q.S.isClosed_obstacleW
  have h5 : IsClosed (⋃ m : Qv.Q.S.κ,
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) :=
    (Qv.Q.transverse_lf.subset fun m => Set.union_subset
      (((Qv.Q.transverseSurface m).body.basisA_subset _).trans (subset_union_left.trans subset_union_left))
      (((Qv.Q.transverseSurface m).body.basisB_subset _).trans (subset_union_left.trans subset_union_left))).isClosed_iUnion
      fun m =>
        (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).isEmbedding.continuous).isClosed.union
        (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.continuous).isClosed
  have h6 : IsClosed (extra05E_crescentUnion Qv) := extra05E_crescentUnion_isClosed Qv hLift hFull
  have h7 : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core) :=
    ((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed
  have h8 : IsClosed ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) :=
    (caseASep_exactNeck_isCompact l).isClosed
  have h9 : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) :=
    ((hFull.cornerChart_lf.subset caseASep_exactNeckAndSlab_subset_imgBall).comp_injective
      Subtype.val_injective).isClosed_iUnion fun m => (caseASep_exactNeckAndSlab_isCompact m.1).isClosed
  exact (((((((h1.union h2).union h3).union h4).union h5).union h6).union h7).union h8).union h9

lemma caseASep_MB1_half_eq_capB
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    (sep.M_B1 l).disc.framing p = (outCaps.toF3S2.clean.capB l).disc.framing p :=
  (sep.validMB1.hCollar l p hp).trans (outCaps.toF3S2.clean.capB_outer_eq l p hp).symm

private lemma caseASep_MB1_half_eq_origCapB
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    (sep.M_B1 l).disc.framing p = (Qv.capSmooth l (extra05_capBIdx Qv l)).disc.framing p := by
  rw [caseASep_MB1_half_eq_capB sep l p hp, outCaps.toF3S2.capB_eq_orig l]

private lemma caseASep_capB_half_disj_body_union_punc
    (l m : Qv.Q.S.κ) (p : StandardHandle) (hp_open : (p.1 : Euc 2) ∈ OpenD2) :
    (outCaps.toF3S2.clean.capB l).disc.framing p ∉
      (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing := by
  rintro (hB | hP)
  · by_cases hlm : l = m
    · subst hlm
      exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l) ⟨p, hp_open, rfl⟩ hB
    · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_foreign_body l m hlm) ⟨p, rfl⟩ hB
  · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l m) ⟨p, rfl⟩ hP

theorem caseASep_innerPushoffObs_disj_SInner
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hMB1_disj_MA1 : ∀ k m, Disjoint (Set.range (sep.M_B1 k).disc.core) (Set.range (sep.M_A1 m).disc.core))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (l : Qv.Q.S.κ) :
    Disjoint ((sep.M_B1 l).disc.framing '' caseASepSInner) (caseASepInnerPushoffObs sep l) := by
  have hStage1_hit (p : StandardHandle) (hp : p ∈ caseASepSInner) (k : Qv.Q.S.κ) :
      (sep.M_B1 l).disc.framing p ∉ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq k]
    by_cases hlt : ‖(p.1 : Euc 2)‖ < 1 / 2
    · have hp2 : (p.2 : Euc 2) = 0 := by rcases hp with ⟨h0, _⟩ | heq; exact h0; linarith
      have hcore : (sep.M_B1 l).disc.framing p = (sep.M_B1 l).disc.core p.1 := by
        change (sep.M_B1 l).disc.framing p = (sep.M_B1 l).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        congr 1; exact Prod.ext rfl (Subtype.ext hp2)
      rw [hcore]
      rintro (hRet | hTor)
      · exact Set.disjoint_left.mp (sep.hM1_clear_retBase l k) hRet (Or.inr ⟨p.1, rfl⟩)
      · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
        exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor l k j) hj (Or.inr (Or.inr ⟨p.1, rfl⟩))
    · have heq : ‖(p.1 : Euc 2)‖ = 1 / 2 := by rcases hp with ⟨_, hle⟩ | heq; linarith; exact heq
      have hge : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := le_of_eq heq.symm
      have hopen : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith)
      rintro (hRet | hTor)
      · rw [caseASep_MB1_half_eq_origCapB sep l p hge] at hRet
        exact Set.disjoint_left.mp (hClear.2.2.2.2.2 k l (extra05_capBIdx Qv l)) hRet ⟨p, rfl⟩
      · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
        have hEx := hClear.2.2.2.1 k j
        cases hk : S1.kind k j with
        | localFill =>
          simp only [hk] at hEx
          rw [caseASep_MB1_half_eq_origCapB sep l p hge] at hj
          exact Set.disjoint_left.mp hEx.2 hj (Or.inr (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨extra05_capBIdx Qv l, p, rfl⟩⟩))
        | parallelTorus l' sgn α ρ hα hρ0 hρ _ _ =>
          simp only [hk] at hEx
          obtain ⟨K_n, _, hSub, hKn_disj⟩ := hEx
          rcases hSub hj with hK | hPar
          · rw [caseASep_MB1_half_eq_origCapB sep l p hge] at hK
            exact Set.disjoint_left.mp hKn_disj hK (Or.inr (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨extra05_capBIdx Qv l, p, rfl⟩⟩))
          · rw [caseASep_MB1_half_eq_capB sep l p hge] at hPar
            by_cases hll' : l' = l
            · subst l'
              exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_par l sgn hα hρ0 hρ)
                ⟨p, hopen, rfl⟩ hPar
            · exact caseASep_capB_half_disj_body_union_punc l l' p hopen
                ((SwarmV5.swarmLiftParTorus Qv hLift l' sgn hα hρ0 hρ).subset_body_union_puncture hPar)
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hObs
  have hInnerOrEq : (‖(p.1 : Euc 2)‖ < 1 / 2 ∧ (sep.M_B1 l).disc.framing p = (sep.M_B1 l).disc.core p.1) ∨
      ‖(p.1 : Euc 2)‖ = 1 / 2 := by
    by_cases hlt : ‖(p.1 : Euc 2)‖ < 1 / 2
    · left; refine ⟨hlt, ?_⟩
      have hp2 : (p.2 : Euc 2) = 0 := by rcases hp with ⟨h0, _⟩ | heq; exact h0; linarith
      change (sep.M_B1 l).disc.framing p = (sep.M_B1 l).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext hp2)
    · right; rcases hp with ⟨_, hle⟩ | heq; linarith; exact heq
  rcases hObs with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
  · rcases mem_iUnion.mp h1 with ⟨k, hk⟩; exact hStage1_hit p hp k hk
  · rcases h2 with (hFor | hLoc) | (hOwnCol | hForCol)
    · rcases mem_iUnion.mp hFor with ⟨k, hk⟩; exact hStage1_hit p hp k.1 hk
    · rcases mem_iUnion.mp hLoc with ⟨k₂, hk₂⟩
      rcases mem_iUnion.mp hk₂ with ⟨j₂, hj₂⟩
      cases hk : S1.kind k₂ j₂ with
      | parallelTorus => simp [hk] at hj₂
      | localFill =>
        simp only [hk] at hj₂
        rcases hInnerOrEq with ⟨_, hcore⟩ | heq
        · rw [hcore] at hj₂
          have hnot : ¬ S1.isParTorus k₂ j₂ := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
          exact Set.disjoint_left.mp (sep.hM1_clear_localFill_closed l k₂ j₂ hnot) hj₂ (Or.inr (Or.inr ⟨p.1, rfl⟩))
        · have hEx := hClear.2.2.2.1 k₂ j₂
          simp only [hk] at hEx
          rw [caseASep_MB1_half_eq_origCapB sep l p (le_of_eq heq.symm)] at hj₂
          exact Set.disjoint_left.mp hEx.1 hj₂ (Or.inr (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨extra05_capBIdx Qv l, p, rfl⟩⟩))
    · rcases hInnerOrEq with ⟨_, hcore⟩ | heq
      · rw [hcore] at hOwnCol
        exact Set.disjoint_left.mp (sep.validMB1.hOuterCollarCore l l) ⟨p.1, rfl⟩ (Set.image_subset_range _ _ hOwnCol)
      · rw [caseASep_MB1_half_eq_capB sep l p (le_of_eq heq.symm)] at hOwnCol
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_collar l l) ⟨p, rfl⟩ (Set.image_subset_range _ _ hOwnCol)
    · rcases mem_iUnion.mp hForCol with ⟨m, hm⟩
      rcases hInnerOrEq with ⟨_, hcore⟩ | heq
      · rw [hcore] at hm; exact Set.disjoint_left.mp (sep.validMB1.hOuterCollarCore l m.1) ⟨p.1, rfl⟩ hm
      · rw [caseASep_MB1_half_eq_capB sep l p (le_of_eq heq.symm)] at hm
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_collar l m.1) ⟨p, rfl⟩ hm
  · rcases mem_iUnion.mp h3 with ⟨m, hm⟩
    rcases hInnerOrEq with ⟨_, hcore⟩ | heq
    · rw [hcore] at hm; exact Set.disjoint_left.mp (sep.validMB1.hOuterCollarCore l m) ⟨p.1, rfl⟩ hm
    · rw [caseASep_MB1_half_eq_capB sep l p (le_of_eq heq.symm)] at hm
      exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_collar l m) ⟨p, rfl⟩ hm
  · exact Set.disjoint_left.mp (sep.M_B1 l).disc.disjoint_K ⟨p, rfl⟩ h4
  · rcases mem_iUnion.mp h5 with ⟨m, hm⟩
    rcases hInnerOrEq with ⟨hlt, hcore⟩ | heq
    · rw [hcore] at hm; exact Set.disjoint_left.mp (sep.hMB1_inner_clear_capBdy l m) ⟨p.1, hlt, rfl⟩ hm
    · rw [caseASep_MB1_half_eq_capB sep l p (le_of_eq heq.symm)] at hm
      have hSubB : (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ⊆
          (Qv.Q.transverseSurface m).body.thickening :=
        Set.union_subset ((Qv.Q.transverseSurface m).body.basisA_subset _) ((Qv.Q.transverseSurface m).body.basisB_subset _)
      exact caseASep_capB_half_disj_body_union_punc l m p (mem_ball_zero_iff.mpr (by linarith)) (Or.inl (hSubB hm))
  · rcases mem_iUnion.mp h6 with ⟨m, hm⟩
    rcases hInnerOrEq with ⟨hlt, hcore⟩ | heq
    · rw [hcore] at hm; exact Set.disjoint_left.mp (sep.hMB1_inner_clear_crescent l m) ⟨p.1, hlt, rfl⟩ hm
    · rw [caseASep_MB1_half_eq_capB sep l p (le_of_eq heq.symm)] at hm
      exact caseASep_capB_half_disj_body_union_punc l m p (mem_ball_zero_iff.mpr (by linarith))
        (extra05E_crescent_sub_body_union_punc Qv hLift m hm)
  · rcases mem_iUnion.mp h7 with ⟨m, u, hu⟩
    rcases hInnerOrEq with ⟨_, hcore⟩ | heq
    · rw [hcore] at hu; exact Set.disjoint_left.mp (hMB1_disj_MA1 l m) ⟨p.1, rfl⟩ ⟨u, hu⟩
    · by_cases hu_lt : ‖(u : Euc 2)‖ < 1 / 2
      · rw [sep.validMB1.hCollar l p (le_of_eq heq.symm)] at hu
        exact hMA1_inner_outerB m l u hu_lt ⟨_, ⟨p, le_of_eq heq.symm, rfl⟩, hu.symm⟩
      · have hge_u : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := not_lt.mp hu_lt
        have hAu : (sep.M_A1 m).disc.core u = (outCaps.toF3S2.clean.capA m).disc.core u :=
          sep.hMA1_collar m (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge_u
        rw [hAu, caseASep_MB1_half_eq_capB sep l p (le_of_eq heq.symm)] at hu
        by_cases hml : m = l
        · subst hml
          exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB m)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge_u, hu⟩ ⟨p, rfl⟩
        · rw [outCaps.toF3S2.capB_eq_orig l] at hu
          exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps m l hml)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge_u, hu⟩ (Or.inr ⟨p, rfl⟩)
  · rcases hInnerOrEq with ⟨hlt, hcore⟩ | heq
    · rw [hcore] at h8
      exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab l l) ⟨p.1, hlt, rfl⟩ (Or.inl h8)
    · rcases h8 with ⟨u, hu, huEq⟩
      rw [caseASep_MB1_half_eq_capB sep l p (le_of_eq heq.symm)] at huEq
      have hbp : (outCaps.toF3S2.clean.capB l).disc.framing p ∈
          (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing := by
        rw [← huEq]
        rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨qP, hP⟩
        · left; rw [hLift.body_thickening_eq l]; exact ⟨_, hB, rfl⟩
        · right; exact ⟨qP, by rw [hLift.puncture_framing_eq l qP, hP]⟩
      exact caseASep_capB_half_disj_body_union_punc l l p (mem_ball_zero_iff.mpr (by linarith)) hbp
  · rcases mem_iUnion.mp h9 with ⟨m, hm⟩
    rcases hInnerOrEq with ⟨hlt, hcore⟩ | heq
    · rw [hcore] at hm; exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab l m.1) ⟨p.1, hlt, rfl⟩ hm
    · rw [sep.validMB1.hCollar l p (le_of_eq heq.symm)] at hm
      exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint m.2.symm)
        (caseASep_modelMeridianB_mem_imgBall l p) (caseASep_exactNeckAndSlab_subset_imgBall m.1 hm)

theorem caseASep_MB1_half_inj_and_pw
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (hMB1_inj : ∀ k l (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})) :
    (∀ l, Set.InjOn (sep.M_B1 l).disc.framing caseASepSHalf) ∧
    Pairwise (fun l₁ l₂ : Qv.Q.S.κ =>
      Disjoint ((sep.M_B1 l₁).disc.framing '' caseASepSHalf)
        ((sep.M_B1 l₂).disc.framing '' caseASepSHalf)) := by
  have hcore_of_lt (l : Qv.Q.S.κ) {p : StandardHandle} (hp : p ∈ caseASepSHalf)
      (hlt : ‖(p.1 : Euc 2)‖ < 1 / 2) :
      (p.2 : Euc 2) = 0 ∧ (sep.M_B1 l).disc.framing p = (sep.M_B1 l).disc.core p.1 := by
    have hp2 : (p.2 : Euc 2) = 0 := by rcases hp with h0 | hge; exact h0; linarith
    refine ⟨hp2, ?_⟩
    change (sep.M_B1 l).disc.framing p = (sep.M_B1 l).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext hp2)
  refine ⟨fun l p hp q hq hEq => ?_, fun l₁ l₂ hne => ?_⟩
  · by_cases hp1 : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · by_cases hq1 : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖
      · rw [caseASep_MB1_half_eq_capB sep l p hp1, caseASep_MB1_half_eq_capB sep l q hq1] at hEq
        exact caseASep_capB_outer_injOn l ⟨hp1, mem_closedBall_zero_iff.mp p.2.2⟩
          ⟨hq1, mem_closedBall_zero_iff.mp q.2.2⟩ hEq
      · obtain ⟨_, hqc⟩ := hcore_of_lt l hq (not_le.mp hq1)
        rw [sep.validMB1.hCollar l p hp1, hqc] at hEq
        exact False.elim (hMB1_inner_outerB l l q.1 (not_le.mp hq1) ⟨_, ⟨p, hp1, rfl⟩, hEq⟩)
    · obtain ⟨hp2, hpc⟩ := hcore_of_lt l hp (not_le.mp hp1)
      by_cases hq1 : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖
      · rw [hpc, sep.validMB1.hCollar l q hq1] at hEq
        exact False.elim (hMB1_inner_outerB l l p.1 (not_le.mp hp1) ⟨_, ⟨q, hq1, rfl⟩, hEq.symm⟩)
      · obtain ⟨hq2, hqc⟩ := hcore_of_lt l hq (not_le.mp hq1)
        rw [hpc, hqc] at hEq
        exact Prod.ext (congrArg Prod.snd (hMB1_inj l l p.1 q.1 hEq)) (Subtype.ext (hp2.trans hq2.symm))
  · dsimp only
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩
    by_cases hp1 : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · by_cases hq1 : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖
      · rw [sep.validMB1.hCollar l₁ p hp1, sep.validMB1.hCollar l₂ q hq1] at hEq
        exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hne)
          (caseASep_modelMeridianB_mem_imgBall l₁ p) (hEq ▸ caseASep_modelMeridianB_mem_imgBall l₂ q)
      · obtain ⟨_, hqc⟩ := hcore_of_lt l₂ hq (not_le.mp hq1)
        rw [sep.validMB1.hCollar l₁ p hp1, hqc] at hEq
        exact hMB1_inner_outerB l₂ l₁ q.1 (not_le.mp hq1) ⟨_, ⟨p, hp1, rfl⟩, hEq.symm⟩
    · obtain ⟨_, hpc⟩ := hcore_of_lt l₁ hp (not_le.mp hp1)
      by_cases hq1 : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖
      · rw [hpc, sep.validMB1.hCollar l₂ q hq1] at hEq
        exact hMB1_inner_outerB l₁ l₂ p.1 (not_le.mp hp1) ⟨_, ⟨q, hq1, rfl⟩, hEq⟩
      · obtain ⟨_, hqc⟩ := hcore_of_lt l₂ hq (not_le.mp hq1)
        rw [hpc, hqc] at hEq
        exact hne (congrArg Prod.fst (hMB1_inj l₁ l₂ p.1 q.1 hEq.symm))

end ReplaceAndObs

#print axioms caseASep_swarmParSubCap_framing_congr_half
#print axioms caseASep_swarmParSubCap_range_subset
#print axioms caseASep_swarmParSubCap_core_eq_framing
#print axioms caseASep_replace_sep_CparB
#print axioms caseASepInnerPushoffObs
#print axioms caseASep_innerPushoffObs_isClosed
#print axioms caseASep_MB1_half_eq_capB
#print axioms caseASep_innerPushoffObs_disj_SInner
#print axioms caseASep_MB1_half_inj_and_pw

end Poincare4DModern.Core
