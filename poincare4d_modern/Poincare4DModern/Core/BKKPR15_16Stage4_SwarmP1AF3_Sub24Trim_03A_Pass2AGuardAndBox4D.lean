import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02D_Pass2BFamilySep4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 03A: Pass 2A Guard, Obstacle Split & Box Pre-Clear
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_03A_Pass2AGuardAndBox4D`)

Provides the modular Pass-2A contract and Step-0 Clifford radial push-out:
1. `Sub24TrimPass2AGuard`: generic (fast-elaborating!) narrow-shell geometric guard at corner `l`.
2. `sub24TrimBaseObsWithoutCarrier` & closed splitting outside `Qv.swarmClosedTorusCarrier l`.
3. `sub24Trim_pass2A_shell_30_to_35`: tight `< (3 / 10) * R → < (7 / 20) * R` shell control.
4. `sub24Trim_pass2A_to_convexBaseGuard`: direct upgrade to `Sub24TrimConvexBaseGuard` (for Pass 2B!).
5. `sub24Trim_pass2A_preclear_box`: Step 0 clearing `B_box(l)` via `sub24_cliffRadPush_clear_box_one`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section Pass2AGuardAndSplit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Generic geometric narrow-shell guard data at corner `l` for Pass 2A (and Pass 2B via
`sub24Trim_pass2A_to_convexBaseGuard`). Parameterized over generic `η`, `sphCore : Set M`, and
`x_hit : Euc 2` for instantaneous elaboration. -/
structure Sub24TrimPass2AGuard
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (c_out : ℝ) (Z_bdry : Set M)
    (l : Qv.Q.S.κ) (sphCore : Set M) (x_hit : Euc 2) : Type where
  D_body : EmbeddedDisc2D
  hDsmall : D_body.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16)
  S_w : Set (Euc 2)
  hSw_cpt : IsCompact S_w
  hSw_ne : S_w.Nonempty
  hSw_conv : Convex ℝ S_w
  hSw_sub : S_w ⊆ Metric.closedBall (0 : Euc 2) (1 / 2)
  hPunc_part : ∀ j : Fin (S1.C l).g,
    Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ⊆ D_body.φ '' S_w ∨
    Disjoint (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j)) (D_body.φ '' S_w)
  hPar_disj : ∀ j : Fin (S1.C l).g, S1.isParTorus l j →
    Disjoint (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j)) (D_body.φ '' S_w)
  ε_r : ℝ
  y_lo : ℝ
  y_hi : ℝ
  D_dir : Set Euc4
  hε0 : 0 < ε_r
  hε16 : cliffR0 + 2 * ε_r ≤ 1 / 16
  hylo : y_lo ≤ 0
  hyhi : 0 ≤ y_hi
  hD_cl : IsClosed D_dir
  r_nar : ℝ
  ε_box : ℝ
  hrnar0 : 0 < r_nar
  hεbox0 : 0 < ε_box
  hNar_in_box : ∀ u : Euc 2, Metric.infDist u (D_body.φ '' S_w) ≤ 2 * r_nar →
    ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_box →
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∈
        (Qv.Q.cornerChart l).chart.scaledEmbed ''
          sub24CliffordRadBox (cliffR0 + ε_r) y_lo y_hi D_dir
  hBout_disj_static : Disjoint
    ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir)
    (sub24BodyNeckObsWithoutCarrier Qv l ∪ Z_bdry)
  hBout_disj_forRet : ∀ m : Qv.Q.S.κ, m ≠ l →
    Disjoint
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir)
      (S1.B.swarmRetainedBase S1.ρ m)
  hBout_disj_loc : ∀ (m : Qv.Q.S.κ) (j : Fin (S1.C m).g), ¬ S1.isParTorus m j →
    ¬ (s24cPunctureClosedBall S1 m j ⊆
        Qv.swarmClosedTorusCarrier l ∪
          (Qv.Q.cornerChart l).chart.scaledEmbed ''
            sub24CliffordRadBox (cliffR0 + ε_r) y_lo y_hi D_dir) →
    Disjoint
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir)
      (s24cPunctureClosedBall S1 m j)
  hBout_disj_sph : Disjoint
    ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir)
    sphCore
  hOutside_Bnar_clear : ∀ u : Euc 2, ‖u‖ ≤ 1 →
    (∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) →
    u ∉ D_body.φ '' S_w →
    ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC c_out) ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l
  hx_not_Bnar : x_hit ∉ D_body.φ '' S_w

/-- Closed complement of `Qv.swarmClosedTorusCarrier l` inside
`s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out)`. -/
def sub24TrimBaseObsWithoutCarrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (c_out : ℝ) (l : Qv.Q.S.κ) : Set M :=
  stage3WhitneyObstacle P Qv.Q.S.F' ∪
    (⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ l},
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m.1) (extra05_capAIdx Qv m.1)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m.1) (extra05_capBIdx Qv m.1)).map)) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) ∪
    ((Qv.Q.cornerChart l).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (Qv.Q.cornerChart m.1).chart.scaledEmbed '' v0ModelArchedCrescent) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (Qv.Q.cornerChart m.1).chart.scaledEmbed '' sub24ModelNarrowClosedShellC c_out)

lemma sub24Trim_baseObsWithoutCarrier_subset_baseObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (c_out : ℝ) (l : Qv.Q.S.κ) :
    sub24TrimBaseObsWithoutCarrier Qv c_out l ⊆
      s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) := by
  rintro y ((((((hW | hCol) | hCap) | hNS) | hSlab) | hCr) | hNar)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCol))))
  · rcases Set.mem_iUnion.mp hCap with ⟨m, hm⟩
    exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩))))
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩)))
  · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr hSlab⟩)))
  · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩))
  · rcases Set.mem_iUnion.mp hNar with ⟨m, hm⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩)

lemma sub24Trim_baseObsWithoutCarrier_subset_bodyNeckWithoutCarrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (c_out : ℝ) (l : Qv.Q.S.κ) :
    sub24TrimBaseObsWithoutCarrier Qv c_out l ⊆ sub24BodyNeckObsWithoutCarrier Qv l := by
  rintro y ((((((hW | hCol) | hCap) | hNS) | hSlab) | hCr) | hNar)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hW)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hCol)))
  · rcases Set.mem_iUnion.mp hCap with ⟨m, hA | hB⟩
    · rcases hA with ⟨p, rfl⟩
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m,
        Or.inl ((Qv.Q.transverseSurface m.1).body.basisA_subset _ ⟨p, rfl⟩)⟩)))
    · rcases hB with ⟨p, rfl⟩
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m,
        Or.inl ((Qv.Q.transverseSurface m.1).body.basisB_subset _ ⟨p, rfl⟩)⟩)))
  · exact Or.inl (Or.inr hNS)
  · exact Or.inr hSlab
  · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
    exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, extra05E_crescent_sub_body_union_punc Qv hLift m.1 hm⟩)))
  · rcases Set.mem_iUnion.mp hNar with ⟨m, z, hz, rfl⟩
    exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, s24cParTorusShell_sub_carrier Qv hLift m.1 ⟨z, hz.1, rfl⟩⟩)))

lemma sub24Trim_baseObs_subset_withoutCarrier_union_carrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (c_out : ℝ) (l : Qv.Q.S.κ) :
    s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ⊆
      sub24TrimBaseObsWithoutCarrier Qv c_out l ∪ Qv.swarmClosedTorusCarrier l := by
  rintro y (((((hW | hCol) | hCap) | hNS) | hCr) | hNar)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCol))))))
  · rcases Set.mem_iUnion.mp hCap with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml; right
      rcases hm with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inl ((Qv.Q.transverseSurface m).body.basisA_subset _ ⟨p, rfl⟩)
      · exact Or.inl ((Qv.Q.transverseSurface m).body.basisB_subset _ ⟨p, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩))))))
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml
      rcases hm with hNeck | hSlab
      · exact Or.inr (sub24_exactNeck_subset_carrier Qv hLift m hNeck)
      · exact Or.inl (Or.inl (Or.inl (Or.inr hSlab)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩)))))
  · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml; exact Or.inr (extra05E_crescent_sub_body_union_punc Qv hLift m hm)
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩)))
  · rcases Set.mem_iUnion.mp hNar with ⟨m, z, hz, rfl⟩
    by_cases hml : m = l
    · subst hml; exact Or.inr (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, rfl⟩)
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, z, hz, rfl⟩))

lemma sub24Trim_baseObsWithoutCarrier_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_lf : LocallyFinite fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall)
    (c_out : ℝ) (l : Qv.Q.S.κ) :
    IsClosed (sub24TrimBaseObsWithoutCarrier Qv c_out l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hCol_cl : IsClosed (⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) := by
    refine (Qv.Q.S.outerCollar_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m => ?_
    have hHalf_cpt : IsCompact outerCollarClosedHalf := by
      have : CompactSpace outerCollarAnnulus :=
        isCompact_iff_compactSpace.mp (isClosed_le continuous_const
          (continuous_subtype_val.comp continuous_fst).norm).isCompact
      exact (isClosed_le continuous_const
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).isCompact
    have hcm_cont : Continuous (Qv.Q.S.outerCollar m).collarMap := by
      have hEq : (Qv.Q.S.outerCollar m).collarMap =
          fun p => Qv.Q.collarExt m (handleToEuc4 p.1) := funext fun p => (Qv.Q.collarExt_eq m p).symm
      rw [hEq]
      exact (Qv.Q.collarExt_smooth m).continuousOn.comp_continuous
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) (Qv.Q.collarDomain_contains m)
    exact (hHalf_cpt.image hcm_cont).isClosed
  have hFor_lf : LocallyFinite fun m : {m : Qv.Q.S.κ // m ≠ l} => (Qv.Q.cornerChart m.1).chart.imgBall :=
    hCorner_lf.comp_injective Subtype.val_injective
  have hCar_sub_img (m : Qv.Q.S.κ) : Qv.swarmClosedTorusCarrier m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
    rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz).2.2.2.2), rfl⟩
  have hCap_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l},
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m.1) (extra05_capAIdx Qv m.1)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m.1) (extra05_capBIdx Qv m.1)).map)) := by
    refine (hFor_lf.subset fun m => by
      rintro y (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact hCar_sub_img m.1 (Or.inl ((Qv.Q.transverseSurface m.1).body.basisA_subset _ ⟨p, rfl⟩))
      · exact hCar_sub_img m.1 (Or.inl ((Qv.Q.transverseSurface m.1).body.basisB_subset _ ⟨p, rfl⟩))).isClosed_iUnion fun m => ?_
    have hAtt_cl : IsClosed attachingRegion :=
      (isClosed_sphere (x := (0 : Euc2)) (ε := (1 : ℝ))).preimage (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hAtt_cl.isCompact
    exact (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m.1) (extra05_capAIdx Qv m.1)).isEmbedding.continuous).isClosed.union
      (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m.1) (extra05_capBIdx Qv m.1)).isEmbedding.continuous).isClosed
  have hSlab_cpt (m : Qv.Q.S.κ) : IsCompact ((Qv.Q.cornerChart m).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) := by
    have : CompactSpace StandardHandle := inferInstance
    have hSet_cpt : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact
    exact (hSet_cpt.image swarmModelMeridianB.framing.continuous).image_of_continuousOn
      (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono fun z hz =>
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 (Set.image_subset_range _ _ hz))))
  have hNS_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) := by
    refine (hFor_lf.subset fun m => by
      rintro y (hNeck | hSlab)
      · exact hCar_sub_img m.1 (sub24_exactNeck_subset_carrier Qv hLift m.1 hNeck)
      · rcases hSlab with ⟨_, ⟨p, _, rfl⟩, rfl⟩
        exact (Qv.Q.cornerChart m.1).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m.1).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩).isClosed_iUnion fun m => ?_
    unfold SwarmV5.swarmRound2ModelExactNeckAndSlab
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    have hCN_cpt : IsCompact swarmContractionNeck :=
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val).abs continuous_const).isCompact
    have hNeck_cpt : IsCompact ((fun u : SphereS2 => (Qv.Q.cornerChart m.1).chart.scaledEmbed
        (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) :=
      hCN_cpt.image_of_continuousOn
        (((Qv.Q.cornerChart m.1).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m.1).scale_four.le).comp
          ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
            (continuous_subtype_val.prodMk continuous_const)).continuousOn fun u hu =>
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelExactNeck_fst_snd hu).2.2.2.2.2))
    exact hNeck_cpt.isClosed.union (hSlab_cpt m.1).isClosed
  have hCr_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (Qv.Q.cornerChart m.1).chart.scaledEmbed '' v0ModelArchedCrescent) := by
    refine (hFor_lf.subset fun m => fun _ hm =>
      hCar_sub_img m.1 (extra05E_crescent_sub_body_union_punc Qv hLift m.1 hm)).isClosed_iUnion fun m => ?_
    exact (isCompact_v0ModelArchedCrescent.image_of_continuousOn
      (((Qv.Q.cornerChart m.1).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m.1).scale_four.le).mono
        fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelArchedCrescent_bounds hz).2.2.2.2.2.1))).isClosed
  have hNar_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (Qv.Q.cornerChart m.1).chart.scaledEmbed '' sub24ModelNarrowClosedShellC c_out) := by
    have hball {z : Euc4} (hz : z ∈ sub24ModelNarrowClosedShellC c_out) : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (s24cModelParTorusShell_subset_ball2 hz.1))
    refine (hFor_lf.subset fun m => by
      rintro _ ⟨z, hz, rfl⟩
      exact (Qv.Q.cornerChart m.1).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m.1).scale_four.le
        ⟨z, hball hz, rfl⟩).isClosed_iUnion fun m => ?_
    exact ((isCompact_sub24ModelNarrowClosedShellC c_out).image_of_continuousOn
      (((Qv.Q.cornerChart m.1).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m.1).scale_four.le).mono
        fun _ hz => hball hz)).isClosed
  exact (((((Qv.Q.S.isClosed_obstacleW.union hCol_cl).union hCap_cl).union hNS_cl).union
    (hSlab_cpt l).isClosed).union hCr_cl).union hNar_cl

/-- Tight `< (3 / 10) * R → < (7 / 20) * R` shell containment for `S1.T l`, `sph l`, and `cornerChart l`. -/
lemma sub24Trim_pass2A_shell_30_to_35
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (l : Qv.Q.S.κ) {p₀ y₁ : M}
    (hy₁ : y₁ ∈ S1.B.swarmRetainedBase S1.ρ l)
    (hy₁_sh : dist (r p₀) (r y₁) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} ∧
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} ∧
    (Qv.Q.cornerChart l).chart.imgBall ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hRet_sub : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  have hS1_sm : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T l).stage.toThickened.thickening :=
    hasControlDiameter_mono_radius
      (fun t => (stage4CapSepRadius_le_target_A3 _ t).trans (stage4TargetRadius_lt_etaFill_A3 _ t).le)
      (S1.stage1_small_capSep l)
  have hSph_sm : HasControlDiameter r (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
      (Set.range (sph l).sphere.core) :=
    (sph l).small.mono (sph l).sphere.range_core_subset
  have hR_le (x : M) (hx : dist (r p₀) (r x) < (32 / 100 : ℝ) * R) :
      extra05_r1SlabClearRadius η_fill (r x) ≤ (4 / 3 : ℝ) * R := by
    have hlip := s24c_r1SlabClear_lipschitz η_fill (r p₀) (r x)
    linarith [(abs_le.mp hlip).1, (abs_le.mp hlip).2]
  have hT_32 : ∀ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < (32 / 100 : ℝ) * R := fun y hy => by
    have hη₁ := hR_le y₁ (hy₁_sh.trans (by linarith))
    have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
      have h := (hS1_sm y₁ (hRet_sub hy₁) y hy).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
      rwa [s24c_r1PreSlab2_eq_div] at h
    linarith [dist_triangle (r p₀) (r y₁) (r y)]
  refine ⟨fun y hy => (hT_32 y hy).trans (by linarith), fun y hy => ?_, fun y hy => ?_⟩
  · have hHit_T : (sph l).sphere.core swarmContractionHitPole ∈ (S1.T l).stage.toThickened.thickening :=
      hRet_sub (sph l).hit_in_base
    have hηh := hR_le _ (hT_32 _ hHit_T)
    have hd : dist (r ((sph l).sphere.core swarmContractionHitPole)) (r y) <
        extra05_r1SlabClearRadius η_fill (r ((sph l).sphere.core swarmContractionHitPole)) / 96 := by
      have h := hSph_sm _ (Set.mem_range_self swarmContractionHitPole) y hy
      rwa [s24c_r1SphRadius_eq_div] at h
    have htri := dist_triangle (r p₀) (r ((sph l).sphere.core swarmContractionHitPole)) (r y)
    have hHit32 := hT_32 _ hHit_T
    change dist (r p₀) (r y) < (7 / 20 : ℝ) * R; linarith
  · obtain ⟨x_q, hxq_hit, _, _, _⟩ := Qv.Q.private_hit_room l
    obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse l
    have hq_ret : Qv.Q.q l ∈ S1.B.swarmRetainedBase S1.ρ l := by
      let p_q : StandardHandle := (x_q, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine ⟨handleToEuc4 p_q, ⟨p_q, fun j => by linarith [(S1.C l).private_hit_clear x_q hxq_hit j, ((S1.δ l).2 j).2], rfl⟩, ?_⟩
      exact (s32c_baseF_zero_eq_whitney_core Qv hLift S1 l x_q).trans hxq_hit
    have hq_img : Qv.Q.q l ∈ (Qv.Q.cornerChart l).chart.imgBall := by
      rw [hq_eq]
      refine (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨DiffTop.cliffordParam 1 (0, 0), ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    have hηq := hR_le (Qv.Q.q l) (hT_32 (Qv.Q.q l) (hRet_sub hq_ret))
    have hd : dist (r (Qv.Q.q l)) (r y) < extra05_r1SlabClearRadius η_fill (r (Qv.Q.q l)) / 144 := by
      have h1 := (Qv.Q.cornerChart l).imgBall_small (Qv.Q.q l) hq_img y hy
      have h2 : stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) (r (Qv.Q.q l)) ≤
          stage4TwoRoundEta_v4 η_fill (r (Qv.Q.q l)) := by
        rw [stage4PieceRadius_eq_div_A3]
        have hdiv := div_le_div_of_nonneg_right
          (stage4TargetRadius_lt_etaFill_A3 (stage4TwoRoundEta_v4 η_fill) (r (Qv.Q.q l))).le
          (by norm_num : (0 : ℝ) ≤ 7680)
        linarith [(stage4TwoRoundEta_v4 η_fill).pos (r (Qv.Q.q l))]
      have h3 := (h1.trans_le h2).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r (Qv.Q.q l)))
      rwa [s24c_r1PreSlab2_eq_div] at h3
    have htri := dist_triangle (r p₀) (r (Qv.Q.q l)) (r y)
    have hq32 := hT_32 (Qv.Q.q l) (hRet_sub hq_ret)
    change dist (r p₀) (r y) < (7 / 20 : ℝ) * R; linarith

/-- Direct conversion of a Pass-2A guard `Sub24TrimPass2AGuard` into `Sub24TrimConvexBaseGuard`
for Pass 2B (`s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out)`). -/
def sub24Trim_pass2A_to_convexBaseGuard
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    {c_out : ℝ} {Z_bdry : Set M} {l : Qv.Q.S.κ} {sphCore : Set M} {x_hit : Euc 2}
    (G : Sub24TrimPass2AGuard Qv hLift S1 c_out Z_bdry l sphCore x_hit) :
    Sub24TrimConvexBaseGuard Qv hLift S1 l sphCore x_hit
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out)) where
  D_body := G.D_body
  hDsmall := G.hDsmall
  S_w := G.S_w
  hSw_cpt := G.hSw_cpt
  hSw_conv := G.hSw_conv
  hSw_sub := G.hSw_sub
  hPunc_part := G.hPunc_part
  hPar_disj := G.hPar_disj
  hBex_miss_sph := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨_, huB⟩, hv⟩, rfl⟩, rfl⟩ hS
    have hbox := G.hNar_in_box u (by rw [Metric.infDist_zero_of_mem huB]; positivity [G.hrnar0]) v
      (by linarith [mem_closedBall_zero_iff.mp hv, G.hεbox0])
    rcases hbox with ⟨z, hz, hEq⟩
    have hlam_ge1 : 1 ≤ (cliffR0 + 2 * G.ε_r) / cliffR0 :=
      (one_le_div cliffR0_pos).mpr (by linarith [G.hε0])
    have hz_out : z ∈ sub24CliffordRadBoxOut G.ε_r G.y_lo G.y_hi G.D_dir := by
      refine ⟨hz.1.trans ?_, ?_, ?_, hz.2.2.2⟩
      · have h1 : cliffR0 + G.ε_r ≤ (cliffR0 + 2 * G.ε_r) / cliffR0 * (cliffR0 + G.ε_r) := by
          nlinarith [cliffR0_pos, G.hε0]
        nlinarith [cliffR0_pos, G.hε0]
      · nlinarith [hz.2.1, G.hylo]
      · nlinarith [hz.2.2.1, G.hyhi]
    exact Set.disjoint_left.mp G.hBout_disj_sph ⟨z, hz_out, hEq⟩ hS
  hBase_avoid := fun u hu1 huret hunot v hK => by
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
    have hy_ret : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
      ⟨handleToEuc4 p_u, ⟨p_u, fun j => (huret j).le, rfl⟩, rfl⟩
    have hS1_for := probe.hForce_retBase S1 (fun m => (hClear.2.2.2.2.1 m).mono_right hProbe_sub) l
    rcases hK with (((((hW | hCol) | hCap) | hNS) | hCr) | hNar)
    · exact Set.disjoint_left.mp ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.2.1 hy_ret hW
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; exact (((S1.B.base m).collarOK (S1.ρ m).1 (S1.ρ m).2.1 (S1.ρ m).2.2).1 p_u hu1) hm
      · exact (((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).2 m (Ne.symm hml) p_u)
          (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hCap with ⟨m, ⟨pa, hpa⟩ | ⟨pa, hpa⟩⟩
      · exact Set.disjoint_left.mp (hClear.2.2.2.2.1 l) hy_ret (hCar_sub
          (Set.mem_iUnion.mpr ⟨m, Or.inl ⟨pa.1, ((outCaps.toF3S2.clean.capA m).disc.agrees_boundary pa).trans hpa⟩⟩))
      · exact Set.disjoint_left.mp (hClear.2.2.2.2.1 l) hy_ret (hCar_sub
          (Set.mem_iUnion.mpr ⟨m, Or.inr ⟨pa.1, ((outCaps.toF3S2.clean.capB m).disc.agrees_boundary pa).trans hpa⟩⟩))
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; exact G.hOutside_Bnar_clear u hu1.le (fun j => (huret j).le) hunot v (Or.inr hm)
      · exact Set.disjoint_left.mp hS1_for hy_ret (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inr hm⟩)
    · exact Set.disjoint_left.mp (hClear.2.2.2.2.1 l) hy_ret (hCresc_sub hCr)
    · rcases Set.mem_iUnion.mp hNar with ⟨m, z, hz, hEq⟩
      by_cases hml : m = l
      · subst hml; exact G.hOutside_Bnar_clear u hu1.le (fun j => (huret j).le) hunot v (Or.inl ⟨z, hz, hEq⟩)
      · exact Set.disjoint_left.mp hS1_for hy_ret
          (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inl (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hEq⟩)⟩)
  hx_notS := G.hx_not_Bnar

/-- Step 0 of Pass 2A: clears `B_box(l)` via `sub24_cliffRadPush_clear_box_one` preserving
`K_cur ∪ Qv.swarmClosedTorusCarrier l` inside `U_shell` and fixing `parabLensBdry2D`. -/
theorem sub24Trim_pass2A_preclear_box
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {c_out : ℝ} {Z_bdry : Set M} {l : Qv.Q.S.κ} {sphCore : Set M} {x_hit : Euc 2}
    (G : Sub24TrimPass2AGuard Qv hLift S1 c_out Z_bdry l sphCore x_hit)
    {K_cur K_cur_out U_shell : Set M}
    (hKout_cl : IsClosed K_cur_out) (hU_open : IsOpen U_shell)
    (hImg_shell : (Qv.Q.cornerChart l).chart.imgBall ⊆ U_shell)
    (hKout_sub_K : K_cur_out ⊆ K_cur)
    (hK_split_shell : K_cur ∩ U_shell ⊆
      K_cur_out ∪ Qv.swarmClosedTorusCarrier l ∪
        ((Qv.Q.cornerChart l).chart.scaledEmbed ''
          sub24CliffordRadBox (cliffR0 + G.ε_r) G.y_lo G.y_hi G.D_dir))
    (hBout_disj_Kout : Disjoint
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBoxOut G.ε_r G.y_lo G.y_hi G.D_dir)
      K_cur_out)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry_Z : f '' parabLensBdry2D ⊆ Z_bdry)
    (hf_disj_K : Disjoint (f '' parabLens2D) (K_cur ∪ Qv.swarmClosedTorusCarrier l))
    (hf_shell : f '' parabLens2D ⊆ U_shell) :
    ∃ f_pre : Euc 2 → M,
      ContinuousOn f_pre parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_pre p = f p) ∧
      Disjoint (f_pre '' parabLens2D) K_cur ∧
      Disjoint (f_pre '' parabLens2D)
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBox (cliffR0 + G.ε_r) G.y_lo G.y_hi G.D_dir) ∧
      f_pre '' parabLens2D ⊆ U_shell := by
  have hBout_img : (Qv.Q.cornerChart l).chart.scaledEmbed ''
      sub24CliffordRadBoxOut G.ε_r G.y_lo G.y_hi G.D_dir ⊆ (Qv.Q.cornerChart l).chart.imgBall := by
    rintro _ ⟨z, hz, rfl⟩
    have hlam_le3 : (cliffR0 + 2 * G.ε_r) / cliffR0 ≤ 3 := by
      rw [div_le_iff₀ cliffR0_pos]
      have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
      have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
      linarith [G.hε16]
    have hlam_r : (cliffR0 + 2 * G.ε_r) / cliffR0 * (cliffR0 + G.ε_r) ≤ 1 / 4 := by
      have h1 : cliffR0 + G.ε_r ≤ 1 / 16 := by linarith [G.hε0, G.hε16]
      nlinarith [cliffR0_pos, G.hε0]
    exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (sub24_cliffordRadBox_subset_ball2 (by positivity [cliffR0_pos, G.hε0]) hlam_r hz)), rfl⟩
  have hf_avoid_car : Disjoint (f '' parabLens2D)
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2}) := by
    rw [← sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
    exact hf_disj_K.mono_right Set.subset_union_right
  obtain ⟨f_pre, hfpre_c, hfpre_b_eq, hfpre_d_raw, hfpre_u⟩ :=
    sub24_cliffRadPush_clear_box_one (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four
      G.hε0 G.hε16 G.hylo G.hyhi G.hD_cl hKout_cl hU_open hf_cont
      (hf_disj_K.mono_right (hKout_sub_K.trans Set.subset_union_left))
      hf_avoid_car hf_shell hBout_disj_Kout
      (G.hBout_disj_static.mono_right (hf_bdry_Z.trans Set.subset_union_right))
      (hBout_img.trans hImg_shell)
  refine ⟨f_pre, hfpre_c, hfpre_b_eq, ?_, hfpre_d_raw.mono_right Set.subset_union_right, hfpre_u⟩
  rw [Set.disjoint_left]; intro y hy hK
  rcases hK_split_shell ⟨hK, hfpre_u hy⟩ with (hKo | hCar) | hBox
  · exact Set.disjoint_left.mp hfpre_d_raw hy (Or.inl (Or.inl hKo))
  · rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l] at hCar
    exact Set.disjoint_left.mp hfpre_d_raw hy (Or.inl (Or.inr hCar))
  · exact Set.disjoint_left.mp hfpre_d_raw hy (Or.inr hBox)

end Pass2AGuardAndSplit

#print axioms sub24Trim_baseObsWithoutCarrier_subset_baseObs
#print axioms sub24Trim_baseObsWithoutCarrier_subset_bodyNeckWithoutCarrier
#print axioms sub24Trim_baseObs_subset_withoutCarrier_union_carrier
#print axioms sub24Trim_baseObsWithoutCarrier_isClosed
#print axioms sub24Trim_pass2A_shell_30_to_35
#print axioms sub24Trim_pass2A_to_convexBaseGuard
#print axioms sub24Trim_pass2A_preclear_box

end Poincare4DModern.Core
