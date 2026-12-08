/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_01A_ParSubCapPrimitivesAndStatic4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

/-!
# Frontier #3 Path Alpha (`SwPosGenus_01`): Multi-Donor Both-Sides Top Caps, Open-Caps-Avoid-All-Bodies & `V3B`-Compatible Round-1 V2 Assembly

Built cleanly atop `SwPosGenus_01A` and already-compiled `R2B_03A`:

1. **`swPosGenus_M1_half_offset_thresholds_clear_bodies`**: generalizes `Sub25BInj_08C2` to ANY
   parametric narrow shell `sub24NarrowClosedShellUnionC Qv c` (`1/5120 ≤ c`, matching
   `Sub24Prot_03A`'s `c = 1 / 512`!) AND ANY closed body obstacle `Z_bodies` avoided by
   `sep.M_A1` and `sep.M_B1` cores.
2. **`swPosGenus_exists_reservedDonor_topCaps_clear_bodies_v3`**: produces a single per-label
   cutoff `α_top : Qv.Q.S.κ → ℝ` (`0 < α_top l ≤ 1 / 200`) depending ONLY on `Z_bodies`
   (e.g., `swPosGenus_staticObs Qv S1 ∪ Z_stage2_baseAndTubes`), such that for EVERY donor `T`
   (`0 < α < α_top l`, `0 < ρ ≤ α / 8`, `d ∈ (0, 1)`), EVERY closed obstacle
   `Z_obs ⊆ Z_bodies ∪ sub24NarrowClosedShellUnionC Qv c` avoiding `T.torusMap '' modelPuncturedTorus4D`,
   and BOTH `side : Bool`, builds `C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side)`
   satisfying `CdxUltra25TopCapGood`, open-cap disjointness from `D_thin` and `Z_obs`, and
   `doublePoints.Finite`!
3. **`swPosGenus_family_reservedDonor_topCaps_clear_all`**: 1-call multi-donor family builder
   equipping ANY pairwise-disjoint locally finite family of reserved donors `T i` with BOTH top
   caps `(CA_ext i, CB_ext i)` simultaneously clearing `D_thin i`, ALL of `Z_bodies` (Stage-1 +
   `.localFill` + outer collars + Stage-2 base & tubes), AND every other donor full thick torus
   `(T j).torusMap '' swarmFullThickTorus4D` (`j ≠ i`, covering both same-branch `hCA_disj/hCB_disj`
   and foreign-branch `parOpenCaps_disj_otherParBodies`!).
4. **`swPosGenus_round1V2_of_carrier_resolution`**: `V3B`-compatible carrier-only Round-1 V2
   assembler (ZERO `hOpen_bB` requirement!) returning `S2_r1`, exact `bodyCarrier`/`openCapsCarrier`
   containment, and `Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Generalized Narrow-Shell & Arbitrary-Body Both-Sides Reserved Donor Top Caps -/

section GeneralizedDonorTopCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- Generalized per-label inner-disk `{‖u‖ ≤ 1/2}` offset threshold clearing `v0AllCapBdy Qv`,
`Z_ns`, ANY closed `Z_bodies` avoided by `M_A1`/`M_B1` cores, and ANY parametric narrow shell
`sub24NarrowClosedShellUnionC Qv c` (including `Sub24Prot_03A`'s `c = 1 / 512`!). -/
theorem swPosGenus_M1_half_offset_thresholds_clear_bodies
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (c : ℝ)
    (hM1_inner_clear_narrowC : ∀ l : Qv.Q.S.κ,
      Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        (sub24NarrowClosedShellUnionC Qv c) ∧
      Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        (sub24NarrowClosedShellUnionC Qv c))
    {Z_bodies : Set M} (hZb_cl : IsClosed Z_bodies)
    (hM1_clear_Zb : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range (sep.M_A1 l).disc.core) Z_bodies ∧
      Disjoint (Set.range (sep.M_B1 l).disc.core) Z_bodies)
    (l : Qv.Q.S.κ) :
    let Z_ns := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
    let S_nar := sub24NarrowClosedShellUnionC Qv c
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 64 ∧
      (∀ u : ClosedD2, ‖(u : Euc2)‖ ≤ 1 / 2 → ∀ w : ClosedD2, ‖(w : Euc2)‖ < δ →
        (sep.M_A1 l).disc.framing (u, w) ∉ v0AllCapBdy Qv ∧
        (sep.M_A1 l).disc.framing (u, w) ∉ Z_ns ∧
        (sep.M_A1 l).disc.framing (u, w) ∉ S_nar ∧
        (sep.M_B1 l).disc.framing (u, w) ∉ v0AllCapBdy Qv ∧
        (sep.M_B1 l).disc.framing (u, w) ∉ S_nar) ∧
      (∀ (o : ℝ), -δ < o → o < 0 → ∀ u : ClosedD2, ‖(u : Euc2)‖ ≤ 1 / 2 →
        (sep.M_B1 l).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o)) ∉ Z_ns) ∧
      (∀ u w : ClosedD2, ‖(w : Euc2)‖ < δ →
        (sep.M_A1 l).disc.framing (u, w) ∉ Z_bodies ∧ (sep.M_B1 l).disc.framing (u, w) ∉ Z_bodies) := by
  intro Z_ns S_nar
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc3) 1)
  have hCorner_pw := hFull.cornerChart_imgBall_pairwise_disjoint
  have hHalf_cpt : IsCompact {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2} :=
    (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have hZns_cl : IsClosed Z_ns := (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hZbdy_cl : IsClosed (v0AllCapBdy Qv) := v0AllCapBdy_isClosed Qv
  have hSnar_cl : IsClosed S_nar :=
    sub24_narrowClosedShellUnionC_isClosed Qv c hFull.cornerChart_lf
  have hCapA_open_outer_clear_Snar :
      ∀ (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
        (outCaps.toF3S2.clean.capA l).disc.framing p ∉ S_nar := by
    intro p hp_ge hp_open hmem
    rcases Set.mem_iUnion.mp (sub24_narrowClosedShellUnionC_sub_shell Qv c hmem) with ⟨m, z, hz, hzEq⟩
    by_cases hlm : l = m
    · subst hlm
      rcases s24cParTorusShell_sub_carrier Qv hLift l ⟨z, hz, hzEq⟩ with hB | hP
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l) ⟨p, hp_open, rfl⟩ hB
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l) ⟨p, rfl⟩ hP
    · exact disjoint_left.mp (hCorner_pw hlm)
        (outCaps.toF3S2.capA_outer_mem_imgBall l p hp_ge)
        ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz)), hzEq⟩)
  have hCapB_open_outer_clear_Snar :
      ∀ (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
        (outCaps.toF3S2.clean.capB l).disc.framing p ∉ S_nar := by
    intro p hp_ge hp_open hmem
    rcases Set.mem_iUnion.mp (sub24_narrowClosedShellUnionC_sub_shell Qv c hmem) with ⟨m, z, hz, hzEq⟩
    by_cases hlm : l = m
    · subst hlm
      rcases s24cParTorusShell_sub_carrier Qv hLift l ⟨z, hz, hzEq⟩ with hB | hP
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l) ⟨p, hp_open, rfl⟩ hB
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l l) ⟨p, rfl⟩ hP
    · have h1 : (outCaps.toF3S2.clean.capB l).disc.framing p ∈ (Qv.Q.cornerChart l).chart.imgBall := by
        rw [← outCaps.toF3S2.clean.capB_outer_eq l p hp_ge]
        exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩
      have h2 : (outCaps.toF3S2.clean.capB l).disc.framing p ∈ (Qv.Q.cornerChart m).chart.imgBall :=
        (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz)), hzEq⟩
      exact disjoint_left.mp (hCorner_pw hlm) h1 h2
  have hMA_half : Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2})
      (v0AllCapBdy Qv ∪ Z_ns ∪ S_nar) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ((hbdy | hns) | hnar)
    · rcases mem_iUnion.mp hbdy with ⟨m, hm⟩
      by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (sep.hMA1_inner_clear_capBdy l m) ⟨u, hlt, rfl⟩ hm
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.core u :=
          sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rw [hEq] at hm
        by_cases hlm : l = m
        · subst hlm; rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), rfl⟩
              (hp ▸ (Qv.Q.transverseSurface l).body.basisA_subset _ ⟨p, rfl⟩)
          · exact disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
              ⟨p.1, ((outCaps.toF3S2.clean.capB l).disc.agrees_boundary p).trans hp⟩
        · refine disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps l m hlm)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩ ?_
          rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
          · exact Or.inl ⟨p.1, ((Qv.capSmooth m (extra05_capAIdx Qv m)).disc.agrees_boundary p).trans hp⟩
          · exact Or.inr ⟨p.1, ((Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary p).trans hp⟩
    · rcases mem_iUnion.mp hns with ⟨m, hm⟩
      by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (sep.hMA1_inner_clear_neckSlab l m) ⟨u, hlt, rfl⟩ hm
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.core u :=
          sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rw [hEq] at hm
        by_cases hlm : l = m
        · subst hlm; rcases hm with ⟨z, hz, hzEq⟩ | ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
          · rcases swPosGenus_exactNeck_sub_body_union_punc hLift l ⟨_, ⟨z, hz, rfl⟩, hzEq⟩ with hB | hP
            · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l)
                ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), rfl⟩ hB
            · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l)
                ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hP
          · exact disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
              ⟨p, (outCaps.toF3S2.clean.capB_outer_eq l p hp.1).trans hpEq⟩
        · exact disjoint_left.mp (hCorner_pw hlm)
            (outCaps.toF3S2.capA_outer_mem_imgBall l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge)
            (swPosGenus_neckSlab_sub_imgBall m hm)
    · by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (hM1_inner_clear_narrowC l).1 ⟨u, hlt, rfl⟩ hnar
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.core u :=
          sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rw [hEq] at hnar
        exact hCapA_open_outer_clear_Snar (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
          (mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num))) hnar
  have hMB_half : Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2})
      (v0AllCapBdy Qv ∪ S_nar) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ (hbdy | hnar)
    · rcases mem_iUnion.mp hbdy with ⟨m, hm⟩
      by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (sep.hMB1_inner_clear_capBdy l m) ⟨u, hlt, rfl⟩ hm
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq := sep.validMB1.hCollar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        by_cases hlm : l = m
        · subst hlm
          have hmemB : (sep.M_B1 l).disc.core u ∈
              (outCaps.toF3S2.clean.capB l).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)),
              (outCaps.toF3S2.clean.capB_outer_eq l _ hge).trans hEq.symm⟩
          rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l) hmemB
              (hp ▸ (Qv.Q.transverseSurface l).body.basisA_subset _ ⟨p, rfl⟩)
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l) hmemB
              (hp ▸ (Qv.Q.transverseSurface l).body.basisB_subset _ ⟨p, rfl⟩)
        · have h1 : (sep.M_B1 l).disc.core u ∈ (Qv.Q.cornerChart l).chart.imgBall :=
            hEq ▸ (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
              ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)), rfl⟩
          have h2 : (sep.M_B1 l).disc.core u ∈ (Qv.Q.cornerChart m).chart.imgBall := by
            rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
            · rw [← hp, hLift.basisA_map_eq m p]
              exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
                ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                  (by rw [← swarmModelMeridianA.agrees_boundary p]; exact swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
            · rw [← hp, hLift.basisB_map_eq m p]
              exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
                ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                  (by rw [← swarmModelMeridianB.agrees_boundary p]; exact swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
          exact disjoint_left.mp (hCorner_pw hlm) h1 h2
    · by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (hM1_inner_clear_narrowC l).2 ⟨u, hlt, rfl⟩ hnar
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq : (sep.M_B1 l).disc.core u = (outCaps.toF3S2.clean.capB l).disc.core u :=
          (sep.validMB1.hCollar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge).trans
            (outCaps.toF3S2.clean.capB_outer_eq l _ hge).symm
        rw [hEq] at hnar
        exact hCapB_open_outer_clear_Snar (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
          (mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num))) hnar
  obtain ⟨δA1, hδA10, hδA1⟩ := sub25BInj_compact_offset_clear_closed (sep.M_A1 l) hHalf_cpt
    ((hZbdy_cl.union hZns_cl).union hSnar_cl) hMA_half
  obtain ⟨δB1, hδB10, hδB1⟩ := sub25BInj_compact_offset_clear_closed (sep.M_B1 l) hHalf_cpt
    (hZbdy_cl.union hSnar_cl) hMB_half
  obtain ⟨δAZb, hδAZb0, hδAZb⟩ := sub25BInj_compact_offset_clear_closed (sep.M_A1 l) isCompact_univ hZb_cl
    (by rw [Set.image_univ]; exact (hM1_clear_Zb l).1)
  obtain ⟨δBZb, hδBZb0, hδBZb⟩ := sub25BInj_compact_offset_clear_closed (sep.M_B1 l) isCompact_univ hZb_cl
    (by rw [Set.image_univ]; exact (hM1_clear_Zb l).2)
  let K_slab : Set Euc4 := handleToEuc4 '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ (p.2 : Euc2) 1 = 0}
  have hKslab_cpt : IsCompact K_slab :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
      isEmbedding_handleToEuc4.continuous
  have hKslab_inj : Set.InjOn (sep.M_B1 l).disc.extMap K_slab := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    rw [(sep.M_B1 l).disc.extMap_eq p₁, (sep.M_B1 l).disc.extMap_eq p₂,
      sep.validMB1.hCollar l p₁ hp₁.1, sep.validMB1.hCollar l p₂ hp₂.1] at hEq
    exact congrArg handleToEuc4 <| swarmMeridianB_handle_injective <|
      (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))) hEq
  obtain ⟨U_B, hUB_open, hUB_sub, hUB_bij⟩ := (sep.M_B1 l).exists_open_bij_fderiv
  have hKslab_U : K_slab ⊆ U_B := by
    rintro _ ⟨p, _, rfl⟩
    exact hUB_sub ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2,
      by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨δ_s, hδs0, _, hWslab_inj⟩ := r2b_injOn_open_nhds_of_compact hUB_open hKslab_cpt hKslab_U
    (sep.M_B1 l).disc.contMDiff_extMap.contMDiffOn hUB_bij hKslab_inj
  let Z_nf : Set M := ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelExactNeck) ∪
    ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1
  have hZnf_cl : IsClosed Z_nf := by
    have hNeck_cpt : IsCompact ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelExactNeck) :=
      ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
        continuous_const).isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
          (continuous_subtype_val.prodMk continuous_const))).image_of_continuousOn
        (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
          fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelNeckAndSlab_subset_ball2 (Or.inl hz))))
    have hFor_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) := by
      have hNS_cl (m : Qv.Q.S.κ) : IsClosed (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
        have h1 : IsCompact v0ModelExactNeck :=
          (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
            continuous_const).isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
              (continuous_subtype_val.prodMk continuous_const))
        have h2 : IsCompact v0ModelOuterSlab :=
          ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
            (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
            swarmModelMeridianB.framing.continuous
        have hEq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m =
            (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelNeckAndSlab := by
          ext x; constructor
          · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
            · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
            · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
          · rintro ⟨_, (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
            · exact Or.inl ⟨u, hu, rfl⟩
            · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        rw [hEq]
        exact ((h1.union h2).image_of_continuousOn
          (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
            fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (v0ModelNeckAndSlab_subset_ball2 hz)))).isClosed
      exact ((Qv.swarm_corner_balls_lf.comp_injective Subtype.val_injective).subset
        fun m => swPosGenus_neckSlab_sub_imgBall m.1).isClosed_iUnion fun m => hNS_cl m.1
    exact hNeck_cpt.isClosed.union hFor_cl
  let K_half : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1 / 2}
  have hKhalf_sub : K_half ⊆ (sep.M_B1 l).disc.extMap ⁻¹' Z_nfᶜ := by
    rintro _ ⟨u, hu, rfl⟩ hmem
    let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    change (sep.M_B1 l).disc.extMap (handleToEuc4 p0) ∈ Z_nf at hmem
    rw [(sep.M_B1 l).disc.extMap_eq p0, sep.validMB1.hCollar l p0 hu.ge] at hmem
    rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hzEq⟩ | hfor
    · have hmod := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelExactNeck_fst_snd hz).2.2.2.2.2))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p0, rfl⟩))) hzEq
      have h1 : 63 / 64 ≤ ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (z.1, 0))‖ := by
        rw [(v0ModelExactNeck_fst_snd hz).2.2.1]; exact (v0ModelExactNeck_fst_snd hz).2.2.2.1
      have h2 : ‖euc4SndCLM (swarmModelMeridianB.framing p0)‖ = 63 / 128 := by
        change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p0))‖ = _
        unfold swarmMeridianBExt
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod_euc2ProdToEuc4, handleToEuc4, p0, PiLp.zero_apply, zero_div,
          Real.cos_zero, Real.sin_zero, sub_zero]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_swarmDiskShift2D, norm_neg, hu]; norm_num
      rw [hmod, h2] at h1; norm_num at h1
    · rcases mem_iUnion.mp hfor with ⟨⟨m, hml⟩, hm⟩
      exact disjoint_left.mp (hCorner_pw hml.symm)
        ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p0, rfl⟩)), rfl⟩)
        (swPosGenus_neckSlab_sub_imgBall m hm)
  obtain ⟨δ_nf, hδnf0, hδnf_sub⟩ :=
    ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image
      (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))).exists_thickening_subset_open
      (hZnf_cl.isOpen_compl.preimage (sep.M_B1 l).disc.contMDiff_extMap.continuous) hKhalf_sub
  let δ_half : ℝ := min δ_s δ_nf
  have hδhalf0 : 0 < δ_half := lt_min hδs0 hδnf0
  let r_in : ℝ := max (1 / 4) (1 / 2 - δ_half / 2)
  have hrin_lt : r_in < 1 / 2 := max_lt (by norm_num) (by linarith)
  obtain ⟨δ_in, hδin0, hδin⟩ := sub25BInj_compact_offset_clear_closed (sep.M_B1 l)
    (isClosed_le continuous_subtype_val.norm continuous_const : IsClosed {u : ClosedD2 | ‖(u : Euc2)‖ ≤ r_in}).isCompact
    hZns_cl (by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hm; rcases mem_iUnion.mp hm with ⟨m, hm⟩
      exact disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab l m) ⟨u, hu.trans_lt hrin_lt, rfl⟩ hm)
  let δ : ℝ := min (min (min δA1 δB1) (min δAZb δBZb)) (min (1 / 64) (min (δ_half / 4) δ_in))
  have hδ0 : 0 < δ := lt_min (lt_min (lt_min hδA10 hδB10) (lt_min hδAZb0 hδBZb0))
    (lt_min (by norm_num) (lt_min (by positivity) hδin0))
  refine ⟨δ, hδ0, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
  · intro u hu w hw
    have hA := hδA1 u hu w (hw.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hB := hδB1 u hu w (hw.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    exact ⟨fun h => hA (Or.inl (Or.inl h)), fun h => hA (Or.inl (Or.inr h)), fun h => hA (Or.inr h),
      fun h => hB (Or.inl h), fun h => hB (Or.inr h)⟩
  · intro o ho_gt ho_neg u hu
    by_cases hle : ‖(u : Euc2)‖ ≤ r_in
    · let ww : ClosedD2 := ⟨SwarmV5.swarmCapOffset o, mem_closedBall_zero_iff.mpr (by
        rw [SwarmV5.swarmCapOffset_norm, abs_of_neg ho_neg]
        have h64 : δ ≤ 1 / 64 := (min_le_right _ _).trans (min_le_left _ _); linarith)⟩
      have hww : ‖(ww : Euc2)‖ < δ_in := by
        change ‖SwarmV5.swarmCapOffset o‖ < δ_in
        rw [SwarmV5.swarmCapOffset_norm, abs_of_neg ho_neg]
        exact (by linarith : -o < δ).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h := hδin u hle ww hww
      rwa [← (sep.M_B1 l).disc.extMap_eq (u, ww)] at h
    · push Not at hle
      have hu_pos : 0 < ‖(u : Euc2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hle.le)
      let u_h : ClosedD2 := ⟨(1 / (2 * ‖(u : Euc2)‖)) • u.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_inv, inv_mul_cancel_right₀ hu_pos.ne']; norm_num)⟩
      have huh_n : ‖(u_h : Euc2)‖ = 1 / 2 := by
        change ‖(1 / (2 * ‖(u : Euc2)‖)) • u.1‖ = 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_inv, inv_mul_cancel_right₀ hu_pos.ne']; norm_num
      have hdist_u : ‖u.1 - u_h.1‖ < δ_half / 2 := by
        have hsub : u.1 - u_h.1 = (1 - 1 / (2 * ‖(u : Euc2)‖)) • u.1 := by dsimp only [u_h]; rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by rw [sub_nonpos, one_le_div (by positivity)]; linarith)]
        have hval : -(1 - 1 / (2 * ‖(u : Euc2)‖)) * ‖(u : Euc2)‖ = 1 / 2 - ‖(u : Euc2)‖ := by field_simp [hu_pos.ne']; ring
        rw [hval]; linarith [le_max_right (1 / 4 : ℝ) (1 / 2 - δ_half / 2)]
      have hdist_z : dist (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o)) (euc2ProdToEuc4 (u_h.1, 0)) < δ_half := by
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o) - euc2ProdToEuc4 (u_h.1, 0) =
            euc2ProdToEuc4 (u.1 - u_h.1, SwarmV5.swarmCapOffset o) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (u.1 - u_h.1, SwarmV5.swarmCapOffset o)‖ ^ 2 = ‖u.1 - u_h.1‖ ^ 2 + o ^ 2 := by
          have := EuclideanSpace.norm_sq_eq (u.1 - u_h.1)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; rw [Fin.sum_univ_two] at this
          simp only [euc2ProdToEuc4, mkEuc4, SwarmV5.swarmCapOffset, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp] at this ⊢; linarith
        have ho_bd : -o < δ_half / 4 :=
          (by linarith : -o < δ).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have ho2 : o ^ 2 < (δ_half / 4) ^ 2 := by nlinarith
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u.1 - u_h.1, SwarmV5.swarmCapOffset o)), norm_nonneg (u.1 - u_h.1)]
      intro hmem; rcases mem_iUnion.mp hmem with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; rcases hm with ⟨z_n, hz_n, hz_eq⟩ | ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
        · exact hδnf_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_h.1, 0), ⟨u_h, huh_n, rfl⟩,
            hdist_z.trans_le (min_le_right _ _)⟩) (Or.inl ⟨_, ⟨z_n, hz_n, rfl⟩, hz_eq⟩)
        · have hz_W := Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_h.1, 0),
            ⟨(u_h, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨huh_n.ge, rfl⟩, rfl⟩, hdist_z.trans_le (min_le_left _ _)⟩
          have hEq_z := hWslab_inj hz_W (Metric.self_subset_thickening hδs0 K_slab ⟨p, hp, rfl⟩)
            (by rw [(sep.M_B1 m).disc.extMap_eq p, sep.validMB1.hCollar m p hp.1]; exact hpEq.symm)
          have hw1 := congrArg (fun z : Euc4 => (euc4SndCLM z) 1) hEq_z
          simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            euc4ToEuc2Prod_euc2ProdToEuc4, SwarmV5.swarmCapOffset, WithLp.ofLp_toLp,
            Matrix.cons_val_one, Matrix.cons_val_zero, handleToEuc4] at hw1
          rw [hp.2] at hw1; linarith
      · exact hδnf_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_h.1, 0), ⟨u_h, huh_n, rfl⟩,
          hdist_z.trans_le (min_le_right _ _)⟩) (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩))
  · intro u w hw
    exact ⟨hδAZb u trivial w (hw.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      hδBZb u trivial w (hw.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩

/-- **Generalized Both-Sides Reserved Donor Top Caps Clearing Arbitrary Stage-2 Bodies & Foreign
Donors (`swPosGenus_exists_reservedDonor_topCaps_clear_bodies_v3`)**. -/
theorem swPosGenus_exists_reservedDonor_topCaps_clear_bodies_v3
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
      ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
        (hα0 : 0 < α) (hα_lt : α < α_top l) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
        {hα16 : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32}
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32)
        {Z_obs : Set M} (hZobs_cl : IsClosed Z_obs)
        (hZobs_sub : Z_obs ⊆ Z_bodies ∪ sub24NarrowClosedShellUnionC Qv c)
        (hT_disj_Zobs : Disjoint (T.torusMap '' modelPuncturedTorus4D) Z_obs)
        {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1),
        let D_thin := (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D
        ∀ side : Bool,
          ∃ C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side),
            CdxUltra25TopCapGood (sep := sep) C_ext ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_obs ∧
            C_ext.disc.doublePoints.Finite := by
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
  refine ⟨α_top, hα_top_bounds, fun l sgn α ρ hα0 hα_lt hρ0 hρ8 hα16 hρ32 T Z_obs hZobs_cl hZobs_sub hT_disj_Zobs d hd0 hd1 side => ?_⟩
  have hα200 : α ≤ 1 / 200 := hα_lt.le.trans (hα_top_bounds l).2
  have hA8 : |8 * α| ≤ 1 / 2 := extra05E_abs_eight_le_half hα16
  have hB8 : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hα16
  have h8α_tr : |8 * α| < ε_tr l := by
    rw [abs_of_pos (by linarith)]
    have h1 : α_top l ≤ ε_tr l / 16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have h9α_M1 : 8 * α + ρ < δ_M1 l := by
    have h1 : α_top l ≤ δ_M1 l / 16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have h9α_injA : |8 * α| + ρ ≤ outCaps.toF3S2.deltaInjA l := by
    rw [abs_of_pos (by linarith)]
    have h1 : α_top l ≤ outCaps.toF3S2.deltaInjA l / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h8α_dpA : |8 * α| < ε_dpA l := by
    rw [abs_of_pos (by linarith)]
    have h1 : α_top l ≤ ε_dpA l / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have h8α_dpB : |-(8 * α)| < ε_dpB l := by
    rw [abs_neg, abs_of_pos (by linarith)]
    have h1 : α_top l ≤ ε_dpB l / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hT_sub_nar : T.torusMap '' modelPuncturedTorus4D ⊆ sub24NarrowClosedShellUnionC Qv c := by
    rintro _ ⟨z, hz, rfl⟩
    rw [T.torusMap_eq]
    exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α ρ z,
      sub24_parTorus_subset_narrowClosedShellC hc sgn hα0 hα200 hρ0 hρ8
        ⟨z, modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz, rfl⟩, rfl⟩
  have hCapA_outer_clear_nar :
      ∀ (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
        (outCaps.toF3S2.clean.capA l).disc.framing p ∉ sub24NarrowClosedShellUnionC Qv c := by
    intro p hp_ge hp_open hmem
    rcases Set.mem_iUnion.mp (sub24_narrowClosedShellUnionC_sub_shell Qv c hmem) with ⟨m, z, hz, hzEq⟩
    by_cases hlm : l = m
    · subst hlm
      rcases s24cParTorusShell_sub_carrier Qv hLift l ⟨z, hz, hzEq⟩ with hB | hP
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l) ⟨p, hp_open, rfl⟩ hB
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l) ⟨p, rfl⟩ hP
    · exact disjoint_left.mp (hCorner_pw hlm)
        (outCaps.toF3S2.capA_outer_mem_imgBall l p hp_ge)
        ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz)), hzEq⟩)
  have hCapB_outer_clear_nar :
      ∀ (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
        (outCaps.toF3S2.clean.capB l).disc.framing p ∉ sub24NarrowClosedShellUnionC Qv c := by
    intro p hp_ge hp_open hmem
    rcases Set.mem_iUnion.mp (sub24_narrowClosedShellUnionC_sub_shell Qv c hmem) with ⟨m, z, hz, hzEq⟩
    by_cases hlm : l = m
    · subst hlm
      rcases s24cParTorusShell_sub_carrier Qv hLift l ⟨z, hz, hzEq⟩ with hB | hP
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l) ⟨p, hp_open, rfl⟩ hB
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l l) ⟨p, rfl⟩ hP
    · have h1 : (outCaps.toF3S2.clean.capB l).disc.framing p ∈ (Qv.Q.cornerChart l).chart.imgBall := by
        rw [← outCaps.toF3S2.clean.capB_outer_eq l p hp_ge]
        exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩
      have h2 : (outCaps.toF3S2.clean.capB l).disc.framing p ∈ (Qv.Q.cornerChart m).chart.imgBall :=
        (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz)), hzEq⟩
      exact disjoint_left.mp (hCorner_pw hlm) h1 h2
  cases side
  · -- A-side (`side = false`):
    let CA := (sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32
    have hTrA (m : Qv.Q.S.κ) :=
      (hTransfer l m sgn hA8 hρ0 hρ32 (by rw [abs_of_pos (by linarith)]; linarith) h8α_tr).1
    have hCA_open_disj_nar : Disjoint
        (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (sub24NarrowClosedShellUnionC Qv c) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hnar
      obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32 p
      rw [hF] at hnar
      by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
      · exact (hδM1_half l u' (hn ▸ h1) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).2.2.1 hnar
      · push Not at h1
        rw [sep.hMA1_collar l (u', w') (hn ▸ h1.le)] at hnar
        exact hCapA_outer_clear_nar (u', w') (hn ▸ h1.le)
          (mem_ball_zero_iff.mpr (hn.symm ▸ mem_ball_zero_iff.mp hp_open)) hnar
    obtain ⟨C_ext, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      sub25BInj_donor_topCap_v3_transport_of_parSubCap (sep := sep) hα0 hα200 hρ0 hρ8 T hd0 hd1 false
        (fun p => by
          change ((preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).swarmParSubDisc
            sgn hA8 hρ0 hρ32).map p = T.torusMap (torusBasisAMap p)
          rw [T.basisA_eq p]
          exact (((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn hA8 hρ0 hρ32).disc.agrees_boundary p).symm)
        CA
        (swPosGenus_parSubCap_injOn_outer (sep.M_A1 l) (fun p₁ hp₁ p₂ hp₂ hEq => by
          rw [sep.hMA1_collar l p₁ hp₁.1, sep.hMA1_collar l p₂ hp₂.1] at hEq
          exact outCaps.toF3S2.capA_outer_injOn l hp₁ hp₂ hEq) sgn hA8 hρ0 hρ32 h9α_injA)
        (hCA_open_disj_nar.mono_right hT_sub_nar)
        (hdpA l sgn hA8 hρ0 hρ32 h8α_dpA).1 (hdpA l sgn hA8 hρ0 hρ32 h8α_dpA).2
        ((sep.hMA1_small l).mono ((sep.M_A1 l).swarmParSubCap_range_subset sgn hA8 hρ0 hρ32))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hbdy
          obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32
            (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          change ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.framing _ ∈ _ at hbdy
          rw [hF] at hbdy
          exact (hδM1_half l u' (hn ▸ hu.le) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).1
            (mem_iUnion.mpr ⟨m, hbdy⟩))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
          by_cases h1 : ‖(u : Euc2)‖ ≤ 1 / 2
          · obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32
              (u, ⟨0, mem_closedBall_self zero_le_one⟩)
            change ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.framing _ ∈ _ at hm
            rw [hF] at hm
            exact (hδM1_half l u' (hn ▸ h1) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).2.1
              (mem_iUnion.mpr ⟨m, hm⟩)
          · exact disjoint_left.mp (swPosGenus_MA_par_outer_clear_neckSlab (sep := sep)
              hCorner_pw l m sgn hα0 hα200 hρ0 hρ8 T) ⟨u, le_of_not_ge h1, rfl⟩ hm)
        (fun m => (hTrA m).1) (fun m => (hTrA m).2.1) (fun m => (hTrA m).2.2)
        hZobs_cl hT_disj_Zobs
        (Disjoint.mono_right hZobs_sub <| Disjoint.union_right
          (by
            rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ hZ
            obtain ⟨u', w', _, _, _, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32 p
            rw [hF] at hZ
            exact (hδM1_Zb l u' w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).1 hZ)
          hCA_open_disj_nar)
    exact ⟨C_ext, ⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9⟩
  · -- B-side (`side = true`):
    let CB := (sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32
    have hTrB (m : Qv.Q.S.κ) := (hTransfer l m sgn hB8 hρ0 hρ32
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) (by rw [abs_neg]; exact h8α_tr)).2
    have hCB_open_disj_nar : Disjoint
        (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (sub24NarrowClosedShellUnionC Qv c) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hnar
      obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_B1 l) sgn hB8 hρ0 hρ32 p
      rw [hF] at hnar
      by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
      · exact (hδM1_half l u' (hn ▸ h1) w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_M1))).2.2.2.2 hnar
      · push Not at h1
        rw [sep.validMB1.hCollar l (u', w') (hn ▸ h1.le),
          ← outCaps.toF3S2.clean.capB_outer_eq l (u', w') (hn ▸ h1.le)] at hnar
        exact hCapB_outer_clear_nar (u', w') (hn ▸ h1.le)
          (mem_ball_zero_iff.mpr (hn.symm ▸ mem_ball_zero_iff.mp hp_open)) hnar
    obtain ⟨C_ext, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      sub25BInj_donor_topCap_v3_transport_of_parSubCap (sep := sep) hα0 hα200 hρ0 hρ8 T hd0 hd1 true
        (fun p => by
          change ((preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).swarmParSubDisc
            sgn hB8 hρ0 hρ32).map p = T.torusMap (torusBasisBMap p)
          rw [T.basisB_eq p]
          exact (((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn hB8 hρ0 hρ32).disc.agrees_boundary p).symm)
        CB
        (swPosGenus_parSubCap_injOn_outer (sep.M_B1 l) (fun p₁ hp₁ p₂ hp₂ hEq => by
          rw [sep.validMB1.hCollar l p₁ hp₁.1, sep.validMB1.hCollar l p₂ hp₂.1] at hEq
          exact swarmMeridianB_handle_injective <|
            (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))) hEq) sgn hB8 hρ0 hρ32 (by linarith))
        (hCB_open_disj_nar.mono_right hT_sub_nar)
        (hdpB l sgn hB8 hρ0 hρ32 h8α_dpB).1 (hdpB l sgn hB8 hρ0 hρ32 h8α_dpB).2
        ((sep.validMB1.hSmall l).mono ((sep.M_B1 l).swarmParSubCap_range_subset sgn hB8 hρ0 hρ32))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hbdy
          obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_B1 l) sgn hB8 hρ0 hρ32
            (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          change ((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32).disc.framing _ ∈ _ at hbdy
          rw [hF] at hbdy
          exact (hδM1_half l u' (hn ▸ hu.le) w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_M1))).2.2.2.1
            (mem_iUnion.mpr ⟨m, hbdy⟩))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
          by_cases h1 : ‖(u : Euc2)‖ ≤ 1 / 2
          · have hCeq : ((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32).disc.core u =
                (sep.M_B1 l).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset (-(8 * α)))) :=
              (sep.M_B1 l).swarmParSubCap_core_central sgn hB8 hρ0 hρ32 h1
            rw [hCeq] at hm
            exact hδM1_Bns l (-(8 * α)) (by linarith) (by linarith) u h1 (mem_iUnion.mpr ⟨m, hm⟩)
          · exact disjoint_left.mp (swPosGenus_MB_par_outer_clear_neckSlab (sep := sep)
              hCorner_pw l m sgn hα0 hα200 hρ0 hρ8) ⟨u, le_of_not_ge h1, rfl⟩ hm)
        (fun m => (hTrB m).1) (fun m => (hTrB m).2.1) (fun m => (hTrB m).2.2)
        hZobs_cl hT_disj_Zobs
        (Disjoint.mono_right hZobs_sub <| Disjoint.union_right
          (by
            rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ hZ
            obtain ⟨u', w', _, _, _, hwn, hF⟩ := swPosGenus_parSubCap_framing_mem (sep.M_B1 l) sgn hB8 hρ0 hρ32 p
            rw [hF] at hZ
            exact (hδM1_Zb l u' w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_M1))).2 hZ)
          hCB_open_disj_nar)
    exact ⟨C_ext, ⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9⟩

/-- **1-Call Multi-Donor Family Top-Cap Builder (`swPosGenus_family_reservedDonor_topCaps_clear_all`)**:
Equips ANY pairwise-disjoint locally finite family of reserved donors `T i` (`i : ι_d`) below `α_top`
avoiding `Z_bodies` with BOTH top caps `(CA_ext i, CB_ext i)` simultaneously clearing `D_thin i`,
ALL of `Z_bodies` (Stage-1 + `.localFill` + outer collars + Stage-2 base & tubes), AND every other
donor full thick torus `(T j).torusMap '' swarmFullThickTorus4D` (`j ≠ i`)! -/
theorem swPosGenus_family_reservedDonor_topCaps_clear_all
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
        (hα0 : ∀ i, 0 < α i) (hα_lt : ∀ i, α i < α_top (l i))
        (hρ0 : ∀ i, 0 < ρ i) (hρ8 : ∀ i, ρ i ≤ α i / 8)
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
            C_ext.disc.doublePoints.Finite := by
  obtain ⟨α_top, hα_top, hBuild⟩ :=
    swPosGenus_exists_reservedDonor_topCaps_clear_bodies_v3 (sep := sep) hFull hc
      hM1_inner_clear_narrowC hMA1_dp_inner hMA1_self_transv hZb_cl hM1_clear_Zb
  refine ⟨α_top, hα_top, fun l sgn α ρ d hα0 hα_lt hρ0 hρ8 hα16 hρ32 hd0 hd1 T hPW hLF hT_Zb i side => ?_⟩
  let Z_other : Set M := ⋃ j : {j : _ // j ≠ i}, (T j.1).torusMap '' swarmFullThickTorus4D
  have hZother_cl : IsClosed Z_other := by
    refine (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun j => ?_
    have hα200 : α j.1 ≤ 1 / 200 := (hα_lt j.1).le.trans (hα_top (l j.1)).2
    have hEq : (T j.1).torusMap '' swarmFullThickTorus4D =
        (Qv.Q.cornerChart (l j.1)).chart.scaledEmbed ''
          (swarmParTorusMap (sgn j.1) (α j.1) (ρ j.1) '' swarmFullThickTorus4D) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; rw [(T j.1).torusMap_eq]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, ((T j.1).torusMap_eq z).symm⟩
    rw [hEq]
    have hCpt_par : IsCompact (swarmParTorusMap (sgn j.1) (α j.1) (ρ j.1) '' swarmFullThickTorus4D) :=
      SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image
        (contDiff_swarmParTorusMap (sgn j.1) (α j.1) (ρ j.1)).continuous
    refine (hCpt_par.image_of_continuousOn
      (((Qv.Q.cornerChart (l j.1)).chart.scaledEmbed_continuousOn
        (Qv.Q.cornerChart (l j.1)).scale_four.le).mono fun _ hz => ?_)).isClosed
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2
        (s24c_parTorus_subset_modelParTorusShell (sgn j.1) (hα0 j.1) hα200 (hρ0 j.1) (hρ8 j.1) hz)))
  have hZother_sub : Z_other ⊆ sub24NarrowClosedShellUnionC Qv c := by
    rintro _ hy
    rcases Set.mem_iUnion.mp hy with ⟨j, z, hz, rfl⟩
    have hα200 : α j.1 ≤ 1 / 200 := (hα_lt j.1).le.trans (hα_top (l j.1)).2
    rw [(T j.1).torusMap_eq]
    exact Set.mem_iUnion.mpr ⟨l j.1, swarmParTorusMap (sgn j.1) (α j.1) (ρ j.1) z,
      sub24_parTorus_subset_narrowClosedShellC hc (sgn j.1) (hα0 j.1) hα200 (hρ0 j.1) (hρ8 j.1)
        ⟨z, hz, rfl⟩, rfl⟩
  have hT_disj_other : Disjoint ((T i).torusMap '' modelPuncturedTorus4D) Z_other :=
    disjoint_iUnion_right.mpr fun j =>
      (hPW j.2.symm).mono_left (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)
  obtain ⟨C_ext, hGood, hDthin, hObs, hFin⟩ :=
    hBuild (l i) (sgn i) (hα0 i) (hα_lt i) (hρ0 i) (hρ8 i) (T i)
      (hZb_cl.union hZother_cl) (union_subset_union_right Z_bodies hZother_sub)
      ((hT_Zb i).union_right hT_disj_other) (hd0 i) (hd1 i) side
  exact ⟨C_ext, hGood, hDthin, hObs.mono_right subset_union_left,
    fun j hji => (hObs.mono_right subset_union_right).mono_right
      (Set.subset_iUnion (fun q : {q : _ // q ≠ i} => (T q.1).torusMap '' swarmFullThickTorus4D) ⟨j, hji⟩),
    hFin⟩

end GeneralizedDonorTopCaps

/-! ## Section 2: `V3B`-Compatible Carrier-Only `V0Round1WitnessV2` Assembler -/

section CarrierOnlyV2Assembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

set_option maxHeartbeats 2500000 in
/-- **`V3B`-Compatible Carrier-Only Round-1 V2 Assembler (`swPosGenus_round1V2_of_carrier_resolution`)**. -/
theorem swPosGenus_round1V2_of_carrier_resolution
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hZcore_sub : outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (R : CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hBody_diam : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv)
    (hExact : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hCresc : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))
    (hParTop : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1),
      Extra05EBranchChildrenMatch (cdxUltra25_carrierPush (sep := sep) R x) G_br →
      G_br.openCapsCarrier ⊆ (cdxUltra25_carrierPush (sep := sep) R x).openCapsEnv →
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i))) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      (∀ l j, (S2_r1.GA l j).bodyCarrier ⊆ R.totalBodyEnv l (.inl j)) ∧
      (∀ l j, (S2_r1.GB l j).bodyCarrier ⊆ R.totalBodyEnv l (.inr j)) ∧
      (∀ l j, (S2_r1.GA l j).openCapsCarrier ⊆ R.totalOpenCapsEnv l (.inl j)) ∧
      (∀ l j, (S2_r1.GB l j).openCapsCarrier ⊆ R.totalOpenCapsEnv l (.inr j)) ∧
      Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) := by
  classical
  have hClear_core : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 :=
    extra05E_stage1Clear_mono_Z hZcore_sub hClear
  let B_push := cdxUltra25_carrierPush (sep := sep) R
  have hLoopLe : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      SwarmV5.swarmGuidePieceRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <|
      (show extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]).trans <|
      (extra05E_r1Cap_le_topCapRadius η_fill t).trans <|
      (extra05_topCap_le_branchSub η_fill t).trans
        (SwarmV5.swarmTwoRoundBranchSubRadius_le (SwarmV5.swarmGuidePieceRadius η_fill) t)
  obtain ⟨S2_r1, hGA_body, hGB_body, hGA_open, hGB_open, hChildren⟩ :=
    cdxUltra25_stage2_of_carrier_branches_with_children S1 hLoopLe R
  have hLocBall_diam (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2})) := by
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill _ _ _ _ _ _ _ hsm => exact hsm
  have hLoop_le_body : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05E_r1BodyRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t).trans <|
      (show (1 / 1000 : ℝ) * chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t ≤
        chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t by
        linarith [(chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos t]).trans
        (chainControlRadius_le_self _ (by omega) t)
  have hLoop_le_r1Cap : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05_r1CapRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <| by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]
  have hLocBall_clear_Zextra (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) := by
    have hkj := hClear_core.2.2.2.1 l (j.cast (sep.hG_eq l))
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      rw [hk] at hkj
      exact hkj.1.mono (Set.image_mono (Set.image_mono fun p hp => hp.1.le))
        (subset_union_left.trans subset_union_left)
  have hLocBall_clear_exact (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) (m : Qv.Q.S.κ) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    (sep.hM1_clear_localFill_closed m l (j.cast (sep.hG_eq l)) hnp).mono
      (Set.image_mono (Set.image_mono fun p hp => hp.1.le)) subset_union_right
  have hCapBdy_sub_outCaps (m : Qv.Q.S.κ) :
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        outCaps.toF3S2.clean.carrierUnion := by
    have hA : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capA m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capA m).disc.agrees_boundary p⟩
    have hB : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capB m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capB m).disc.agrees_boundary p⟩
    exact (union_subset_union hA hB).trans
      (Set.subset_iUnion (fun k =>
        Set.range (outCaps.toF3S2.clean.capA k).disc.framing ∪
        Set.range (outCaps.toF3S2.clean.capB k).disc.framing) m)
  have hTop_all (t : Extra05TopCapIdx S2_r1) :
      CdxUltra25TopCapGood (sep := sep) (extra05_topCap S2_r1 t) := by
    have hDisj_trivial {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
        (C' : SmoothCap4D b') (m : Qv.Q.S.κ)
        (hD : Disjoint (Set.range C'.disc.core) (Set.range (sep.M_B1 m).disc.core)) :
        (∀ u v : ClosedD2, C'.disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, C'.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C'.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C'.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C'.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)) := by
      have hNe : ∀ u v : ClosedD2, C'.disc.core u ≠ (sep.M_B1 m).disc.core v := fun u v hEq =>
        Set.disjoint_left.mp hD ⟨u, rfl⟩ ⟨v, hEq.symm⟩
      exact ⟨fun u v h => (hNe u v h).elim, fun u v h => (hNe u v h).elim,
        ⟨(extra05E_capPairInZ_of_disjoint P.orient (extra05_r1CapRadius η_fill)
          (v0Stage4Obs Qv) ∅ C' (sep.M_B1 m) hD).choose⟩⟩
    have hExact_sub_MB (m : Qv.Q.S.κ) :
        Set.range (sep.M_B1 m).disc.core ⊆ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
      subset_union_right
    have hExact_sub_NS (m : Qv.Q.S.κ) :
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆
          SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
      exact subset_union_left
    rcases t with ⟨l, j, branchIsB, capIsB, i⟩
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · cases branchIsB
      · have hOpen_br : (S2_r1.GA l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inl j, hpar⟩⟩).openCapsEnv := by
          have h := hGA_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hParTop ⟨l, ⟨.inl j, hpar⟩⟩ (S2_r1.GA l j) (hChildren l j hpar).1 hOpen_br
        cases capIsB
        · exact hRes.1 i
        · exact hRes.2 i
      · have hOpen_br : (S2_r1.GB l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inr j, hpar⟩⟩).openCapsEnv := by
          have h := hGB_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hParTop ⟨l, ⟨.inr j, hpar⟩⟩ (S2_r1.GB l j) (hChildren l j hpar).2 hOpen_br
        cases capIsB
        · exact hRes.1 i
        · exact hRes.2 i
    · let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hFram_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.framing ⊆ LB := by
        have hBA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
          have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
          simpa [hpar, LB] using h
        have hBB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
          have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
          simpa [hpar, LB] using h
        have hOA : (S2_r1.GA l j).openCapsCarrier ⊆ LB := by
          have h := hGA_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          simpa [hpar, LB] using h
        have hOB : (S2_r1.GB l j).openCapsCarrier ⊆ LB := by
          have h := hGB_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          simpa [hpar, LB] using h
        cases branchIsB <;> cases capIsB
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i).trans (union_subset hBA hOA)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i).trans (union_subset hBA hOA)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i).trans (union_subset hBB hOB)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i).trans (union_subset hBB hOB)
      have hCore_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.core ⊆ LB :=
        ((extra05_topCap S2_r1 _).disc.range_core_subset).trans hFram_sub
      refine ⟨(hasControlDiameter_mono_radius hLoop_le_r1Cap (hLocBall_diam l j hpar)).mono hFram_sub,
        fun m => (hLocBall_clear_Zextra l j hpar).mono
          ((Set.image_subset_range _ _).trans hCore_sub)
          ((hCapBdy_sub_outCaps m).trans (subset_union_left.trans subset_union_left)),
        fun m => (hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_NS m),
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).1,
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).2.1,
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).2.2⟩
  have hTop_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 =>
      Set.range (extra05_topCap S2_r1 t).disc.core := by
    let a₀ : attachingRegion := extra05E_baseAttPt
    let brCar (t : Extra05TopCapIdx S2_r1) : Set M :=
      match t with
      | ⟨l, j, false, _, _⟩ => (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier
      | ⟨l, j, true, _, _⟩ => (S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier
    have hBr_lf : LocallyFinite brCar := by
      refine extra05E_lf_of_finite_fiber_and_control (η := SwarmV5.swarmGuidePieceRadius η_fill)
        P.continuous_r P.proper_r (fun t : Extra05TopCapIdx S2_r1 => t.1) (fun l => ?_)
        (extra05E_stage1_thickening_lf S1) (fun t => ?_) (fun t => ?_)
      · let Fib := Σ (j : Fin (S1.T l).stage.toThickened.genus) (branchIsB : Bool) (_capIsB : Bool),
          Fin (if branchIsB then (S2_r1.GB l j).stage.toThickened.genus
               else (S2_r1.GA l j).stage.toThickened.genus)
        let f : Fib → Extra05TopCapIdx S2_r1 := fun q => ⟨l, q⟩
        have : Finite Fib := inferInstance
        refine (Set.finite_range f).subset ?_
        rintro ⟨l', q⟩ hl'
        change l' = l at hl'; subst hl'; exact ⟨q, rfl⟩
      · rcases t with ⟨l, j, false | true, capIsB, i⟩
        · exact ⟨((S1.T l).stage.toThickened.basisA j).map a₀,
            Or.inl (((S2_r1.GA l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
        · exact ⟨((S1.T l).stage.toThickened.basisB j).map a₀,
            Or.inl (((S2_r1.GB l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
      · rcases t with ⟨l, j, false | true, capIsB, i⟩
        · exact S2_r1.branchSmall l (.inl j)
        · exact S2_r1.branchSmall l (.inr j)
    refine hBr_lf.subset fun t => ?_
    rcases t with ⟨l, j, false | true, false | true, i⟩
    · exact ((S2_r1.GA l j).childA i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i)
    · exact ((S2_r1.GA l j).childB i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i)
    · exact ((S2_r1.GB l j).childA i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i)
    · exact ((S2_r1.GB l j).childB i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i)
  have hMB_core_lf : LocallyFinite fun m : Qv.Q.S.κ => Set.range (sep.M_B1 m).disc.core :=
    (extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset
  obtain ⟨Z_fill_r2, hZfill_cl, hZfill_disj, hTop_pair⟩ :=
    extra05E_closed_Zfill_of_pairings (extra05_topCap S2_r1) sep.M_B1 P.orient
      P.continuous_r P.proper_r (extra05_r1CapRadius η_fill)
      hTop_lf hMB_core_lf (fun t m => (hTop_all t).2.2.2.2.2 m)
  have hWhit_le_r1Cap : ∀ t, extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t := fun t => by
    rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
    linarith [(extra05_r1CapRadius η_fill).pos t]
  have hRetBase_outCaps : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) outCaps.toF3S2.clean.carrierUnion :=
    fun l => (hClear_core.2.2.2.2.1 l).mono_right (subset_union_left.trans subset_union_left)
  have hRetBase_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear_core.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)
  have hBody_props (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
      (∀ k, Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) ∧
            Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      (∀ m, Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      (HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GA l j).bodyCarrier ∧
       HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GB l j).bodyCarrier) := by
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · let xA : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨l, ⟨.inl j, hpar⟩⟩
      let xB : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨l, ⟨.inr j, hpar⟩⟩
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ (B_push xA).bodyEnv := by
        have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ (B_push xB).bodyEnv := by
        have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
      refine ⟨fun k => ⟨(hExact xA k).mono_left hSubA, (hExact xB k).mono_left hSubB⟩,
        fun m => Disjoint.union_left ((hCresc xA m).mono_left hSubA) ((hCresc xB m).mono_left hSubB),
        ⟨(hBody_diam xA).mono hSubA, (hBody_diam xB).mono hSubB⟩⟩
    · let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
        have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        simpa [hpar, LB] using h
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
        have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        simpa [hpar, LB] using h
      have hLB_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) LB :=
        hasControlDiameter_mono_radius hLoop_le_body (hLocBall_diam l j hpar)
      refine ⟨fun k => ⟨(hLocBall_clear_exact l j hpar k).mono_left hSubA,
          (hLocBall_clear_exact l j hpar k).mono_left hSubB⟩,
        fun m => (hLocBall_clear_Zextra l j hpar).mono (union_subset hSubA hSubB)
          ((Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent) m).trans
            subset_union_right),
        ⟨hLB_diam.mono hSubA, hLB_diam.mono hSubB⟩⟩
  exact ⟨S2_r1, hGA_body, hGB_body, hGA_open, hGB_open, ⟨{
    M_B := sep.M_B1
    validMB := extra05E_validCapBV2_mono hWhit_le_r1Cap sep.validMB1
    hTor_clear_exact := fun k l j => (sep.hM1_clear_stage1Tor k l j).mono_right subset_union_right
    hRetBase_clear_MB := fun k l => (sep.hM1_clear_retBase k l).mono_right subset_union_right
    hRetBase_clear_foreignNeckSlab := fun m l hml =>
      extra05E_retBase_clear_foreignNeckSlab_of_probe probe hRetBase_probe m l hml
    hRetBase_clear_capBdy := fun m l =>
      extra05E_retBase_clear_capBdy_of_outCaps outCaps.toF3S2 hRetBase_outCaps m l
    hS2Body_clear_exact := fun k l j => (hBody_props l j).1 k
    hS2Body_clear_crescent := fun m l j => (hBody_props l j).2.1 m
    hMB_inner_clear_crescent := sep.hMB1_inner_clear_crescent
    hMB_inner_clear_capBdy := sep.hMB1_inner_clear_capBdy
    hTop_inner_clear_capBdy := fun t m => (hTop_all t).2.1 m
    hMB_finDP := sep.hMB1_finDP
    hMB_dp_inner := sep.hMB1_dp_inner
    hMB_finCross := sep.hMB1_finCross
    hMB_cross_inner := sep.hMB1_cross_inner
    hBody_small := fun l j => (hBody_props l j).2.2
    hTop_small := fun t => (hTop_all t).1
    hTop_clear_neckSlab := fun k t => (hTop_all t).2.2.1 k
    hTop_hit_inner := fun k t => (hTop_all t).2.2.2.1 k
    hTop_hit_transv := fun k t => (hTop_all t).2.2.2.2.1 k
    Z_fill_r2 := Z_fill_r2
    hZfill_closed := hZfill_cl
    hZfill_disj := hZfill_disj
    hTop_pair := fun k t => hTop_pair t k }⟩⟩

end CarrierOnlyV2Assembly

#print axioms swPosGenus_M1_half_offset_thresholds_clear_bodies
#print axioms swPosGenus_exists_reservedDonor_topCaps_clear_bodies_v3
#print axioms swPosGenus_family_reservedDonor_topCaps_clear_all
#print axioms swPosGenus_round1V2_of_carrier_resolution

end Poincare4DModern.Core
