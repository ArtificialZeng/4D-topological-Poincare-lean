/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `SwM1Donor_01A`: Enriched `M_A1` / Narrow-`1/512` Supply from `Sub24Prot_03A/03B`
(`BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01A_EnrichedSepSupply4D`)

Extracts unconditionally (`k = 0`) from `Sub24Prot_03A` + `Sub24_05D1A` + `Cdx24_36`:
- `SwM1DonorSepExtra sep`:
  1. `hM1_inner_clear_narrow512_global` (and per-label `hM1_inner_clear_narrow512`): inner `{‖u‖ < 1/2}`
     of both `M_A1` and `M_B1` disjoint from `sub24NarrowClosedShellUnionC Qv (1 / 512)` (containing
     every permitted adaptive donor `α ≤ 1 / 200, ρ ≤ α / 8` since `1 / 5120 ≤ 1 / 512`!),
  2. `hMA1_clear_parTorus`: full core of `M_A1 k` disjoint from every permitted `swarmLiftParTorus`
     (`#218` item 3 free bonus, matching `sep.validMB1.hCoreDisjPar`),
  3. `hMA1_dp_inner` & `hMA1_self_transv`: inner `{‖u‖ < 1/2}` self-double-point isolation and
     manifold transversality for `M_A1` (directly from `E2.hM1_hit_inner/transv (l, false) (l, false)`!).
- `swM1Donor_exists_monotone_S1_sep_and_extra_avoiding` (arbitrary admissible `Z_user`) and
  `swM1Donor_monotoneAngularSupply_with_extra_uncond` (at `Z_user = cdxUltra25B_angularReserveUnion Qv`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private sub24_p_capA0_core_disj_parTorus sub24_p_capBdy_subset_bodyPunc
  sub24_p_capBdy_subset_v0Stage4Obs sub24_p_crescent_subset_stage1Obs
  sub24_p_exactNeckAndSlab_subset_v0Stage4Obs sub24_p_v0Stage4Obs_subset_stage1Obs
  sub24_stepF_move_one_parCap_param
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D

section EnrichedSepSupply

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Exact `M_A1` & Narrow-`1/512` Extra Invariants on `Extra05Round1SeparatedCapsV2`**:
Closes all 3 missing `Sub25BInj_08D` hypotheses (matched to `Sub24Prot_03A`'s `1 / 512` shell
containing all adaptive donors `α ≤ 1 / 200, ρ ≤ α / 8` since `1 / 5120 ≤ 1 / 512`) PLUS
full-core `M_A1` parallel-torus clearance (`#218` item 3). -/
structure SwM1DonorSepExtra
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop where
  /-- Inner `{‖u‖ < 1/2}` of both `M_A1 k` and `M_B1 k` avoids the global `1 / 512` narrow shell. -/
  hM1_inner_clear_narrow512_global : ∀ k : Qv.Q.S.κ,
    Disjoint ((sep.M_A1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
      (sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
    Disjoint ((sep.M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
      (sub24NarrowClosedShellUnionC Qv (1 / 512))
  /-- Full core of `M_A1 k` avoids every permitted `swarmLiftParTorus` (matching `sep.validMB1.hCoreDisjPar`). -/
  hMA1_clear_parTorus : ∀ (k l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    Disjoint (Set.range (sep.M_A1 k).disc.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
        swarmFullThickTorus4D)
  /-- All self-double points of `M_A1 l` lie strictly in `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`. -/
  hMA1_dp_inner : ∀ (l : Qv.Q.S.κ) (u v : ClosedD2), u ≠ v →
    (sep.M_A1 l).disc.core u = (sep.M_A1 l).disc.core v →
      ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2
  /-- All self-double points of `M_A1 l` are manifold-transverse (`IsManifoldTransverseAt 4`). -/
  hMA1_self_transv : ∀ (l : Qv.Q.S.κ) (u v : ClosedD2), u ≠ v →
    (sep.M_A1 l).disc.core u = (sep.M_A1 l).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (sep.M_A1 l).disc)
        (discCoreMap4D (sep.M_A1 l).disc) u.1 v.1

lemma SwM1DonorSepExtra.hM1_inner_clear_narrow512
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (hExtra : SwM1DonorSepExtra sep) (l : Qv.Q.S.κ) :
    Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 512)) ∧
    Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 512)) :=
  ⟨(hExtra.hM1_inner_clear_narrow512_global l).1.mono_right
      (Set.subset_iUnion (fun m : Qv.Q.S.κ =>
        (Qv.Q.cornerChart m).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 512)) l),
   (hExtra.hM1_inner_clear_narrow512_global l).2.mono_right
      (Set.subset_iUnion (fun m : Qv.Q.S.κ =>
        (Qv.Q.cornerChart m).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 512)) l)⟩

/-- **Enriched Parametric Step F (`K_par = sub24NarrowClosedShellUnionC Qv (1 / 512)`)**:
Constructs `sep : Extra05Round1SeparatedCapsV2` together with `SwM1DonorSepExtra sep` directly from
`Sub24StepE2Param`, preserving `E2`'s `(A, A)` self-transversality / inner double points and
`sub24NarrowClosedShellUnionC Qv (1 / 512)` clearance. -/
theorem swM1Donor_stepF_exact_with_extra
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B
      (sub24NarrowClosedShellUnionC Qv (1 / 512)))
    (E2 : Sub24StepE2Param η_fill Qv hLift outCaps S1 Z_slab C0 B D) :
    ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      SwM1DonorSepExtra sep := by
  classical
  let K_par : Set M := sub24NarrowClosedShellUnionC Qv (1 / 512)
  have hKpar_cl : IsClosed K_par :=
    sub24_narrowClosedShellUnionC_isClosed Qv (1 / 512) hFull.cornerChart_lf
  have hCover : Cdx24FullTorProtected S1 K_par :=
    sub24_fullTorProtected_narrowClosedShellC Qv hLift S1 (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 512)
  have hPar_ex := fun c : Sub24ParCapIdx S1 =>
    sub24_stepF_move_one_parCap_param Qv hLift hFull outCaps S1 hClear_car C0 B hKpar_cl D E2 c
  choose C_new hCnew_col hCnew_sm hCnew_M1 hCnew_s1 hCnew_ext hCnew_v0 hCnew_cr hCnew_dp using hPar_ex
  let M_A1 (k : Qv.Q.S.κ) :
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)) :=
    E2.M_1 (k, false)
  let M_B1 (k : Qv.Q.S.κ) :
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)) :=
    E2.M_1 (k, true)
  have hMB1_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (M_B1 k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    fun k p hp => (E2.hM1_collar (k, true) p hp).trans (outCaps.toF3S2.validB.hCollar k p hp)
  have hM1_avoid_stage1 : ∀ (α : Sub24BaseCapIdx Qv) (Z : Set M),
      Z ⊆ s24cStage1Obs Qv hLift S1 K_par → ∀ (u : ClosedD2),
      (sub24_baseCap0 outCaps α).disc.core u ∉ Z → (E2.M_1 α).disc.core u ∉ Z := by
    intro α Z hZ u h0 huZ
    rcases E2.hM1_mov α u with hUnch | ⟨hNoS1, -, -, -⟩
    · exact h0 (hUnch ▸ huZ)
    · exact hNoS1 (hZ huZ)
  have hValidMB1 : V0ValidCapBV2 Qv hLift (extra05_r1WhitRadius η_fill) M_B1 := {
    hCollar := hMB1_collar
    hSmall := fun k => E2.hM1_small (k, true)
    hOuterCollarCore := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩
      exact hM1_avoid_stage1 (k, true) _ (s24c_outerCollar_subset_stage1Obs Qv hLift S1 _ l) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.validB.hOuterCollarCore k l) ⟨u, rfl⟩ h)
    hWhitneyCore := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huW
      rcases E2.hM1_mov (k, true) u with hUnch | ⟨-, hNoW, -, -⟩
      · exact Set.disjoint_left.mp (outCaps.toF3S2.validB.hWhitneyCore k l)
          ⟨u, rfl⟩ (hUnch ▸ huW)
      · exact hNoW (Set.mem_iUnion.mpr ⟨l, huW⟩)
    hInner_clear_neckSlab := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, true) _
        ((sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.validB.hInner_clear_neckSlab k m) ⟨u, hu, rfl⟩ h)
    hCoreDisjPar := fun k l sgn α ρ hα0 hα hρ0 hρ => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huT
      exact hM1_avoid_stage1 (k, true) _ (hCover l sgn hα0 hα hρ0 hρ) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.validB.hCoreDisjPar k l sgn hα0 hα hρ0 hρ) ⟨u, rfl⟩ h) huT
  }
  have hM0_clear_stage1Tor : ∀ (α : Sub24BaseCapIdx Qv) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g),
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (sub24_baseCap0 outCaps α).disc.core) := by
    intro α l j
    have hCoreSub : Set.range (sub24_baseCap0 outCaps α).disc.core ⊆ outCaps.toF3S2.clean.carrierUnion :=
      (sub24_baseCap0 outCaps α).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps α)
    have hEx := hClear_car.2.2.2.1 l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hEx
      exact hEx.2.mono_right (hCoreSub.trans (Set.subset_union_left.trans Set.subset_union_left))
    | parallelTorus m sgn α' ρ' hα' hρ0' hρ' _ _ =>
      rw [hk] at hEx
      rcases hEx with ⟨K_n, -, hsub, hKn_disj⟩
      have hpar : S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hpb := hClear_car.1 ⟨l, j, hpar⟩
      obtain ⟨-, -, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind l j hk hpar
      have hα0 : 0 < α' := by rw [← hα_eq]; exact hpb.1
      have hα200 : α' ≤ 1 / 200 := by rw [← hα_eq]; exact hpb.2.1
      have hρ8 : ρ' ≤ α' / 8 := by rw [← hρ_eq, ← hα_eq]; exact hpb.2.2.1
      refine Disjoint.mono_left hsub (Disjoint.union_left
        (hKn_disj.mono_right (hCoreSub.trans (Set.subset_union_left.trans Set.subset_union_left))) ?_)
      rcases α with ⟨k, b⟩
      cases b
      · exact (sub24_p_capA0_core_disj_parTorus outCaps k m sgn hα0 hα200 hρ0' hρ8).symm
      · exact (outCaps.toF3S2.validB.hCoreDisjPar k m sgn hα0 hα200 hρ0' hρ8).symm
  let C_parA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (C0.hG_eq k))) :
      SmoothCap4D ((S1.T k).stage.toThickened.basisA j) :=
    C_new (⟨k, j.cast (C0.hG_eq k), h⟩, false)
  let C_parB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (C0.hG_eq k))) :
      SmoothCap4D ((S1.T k).stage.toThickened.basisB j) :=
    C_new (⟨k, j.cast (C0.hG_eq k), h⟩, true)
  let sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 := {
    hG_eq := C0.hG_eq
    M_A1 := M_A1
    M_B1 := M_B1
    validMB1 := hValidMB1
    hMA1_collar := fun k p hp => E2.hM1_collar (k, false) p hp
    hMA1_small := fun k => E2.hM1_small (k, false)
    hMA1_outerCollar := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩
      exact hM1_avoid_stage1 (k, false) _ (s24c_outerCollar_subset_stage1Obs Qv hLift S1 _ l) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_collar k l)
          ((outCaps.toF3S2.clean.capA k).disc.range_core_subset ⟨u, rfl⟩) h)
    hMA1_whitney := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huW
      rcases E2.hM1_mov (k, false) u with hUnch | ⟨-, hNoW, -, -⟩
      · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_whitney k l)
          ((outCaps.toF3S2.clean.capA k).disc.range_core_subset ⟨u, rfl⟩) (hUnch ▸ huW)
      · exact hNoW (Set.mem_iUnion.mpr ⟨l, huW⟩)
    hMA1_inner_clear_neckSlab := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, -, rfl⟩
      exact hM1_avoid_stage1 (k, false) _
        ((sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (outCaps.capA_core_disj_exactNeckAndSlab k m) ⟨u, rfl⟩ h)
    hMA1_inner_clear_capBdy := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, false) _
        ((sub24_p_capBdy_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, false) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
          (sub24_p_capBdy_subset_bodyPunc Qv m h))
    hMA1_finDP := fun k => by
      obtain ⟨pair, -⟩ := E2.hM1_pair (k, false) (k, false)
      exact pair.finite.subset fun ⟨u, v⟩ ⟨hne, hEq⟩ =>
        ⟨fun h => hne (congrArg Prod.snd h), hEq⟩
    hMB1_inner_clear_crescent := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, true) _ (sub24_p_crescent_subset_stage1Obs Qv hLift S1 _ m) u
        (fun h => Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, true) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
          (extra05E_crescent_sub_body_union_punc Qv hLift m h))
    hMB1_inner_clear_capBdy := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, true) _
        ((sub24_p_capBdy_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, true) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
          (sub24_p_capBdy_subset_bodyPunc Qv m h))
    hM1_clear_stage1Tor := fun k l j => by
      have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
          s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by
          rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)⟩))
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (hMB1_collar k)]
      refine Disjoint.union_right ?_ (Disjoint.union_right (hClear_car.2.1 k l j) ?_)
      · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
        exact hM1_avoid_stage1 (k, false) _ hTor_sub u
          (fun h => Set.disjoint_left.mp (hM0_clear_stage1Tor (k, false) l j) h ⟨u, rfl⟩)
      · rw [Set.disjoint_right]; rintro _ ⟨u, -, rfl⟩
        exact hM1_avoid_stage1 (k, true) _ hTor_sub u
          (fun h => Set.disjoint_left.mp (hM0_clear_stage1Tor (k, true) l j) h ⟨u, rfl⟩)
    hM1_clear_retBase := fun k l => by
      have hRet_sub : S1.B.swarmRetainedBase S1.ρ l ⊆
          s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by rw [S1.stage1_thickening_eq l]; exact Or.inl hx⟩))
      refine Disjoint.union_right ?_ ?_
      · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
        exact hM1_avoid_stage1 (k, false) _ hRet_sub u (fun h =>
          Set.disjoint_left.mp (hClear_car.2.2.2.2.1 l) h
            (s24c_baseCap0_sub_carrier outCaps (k, false)
              ((sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩)))
      · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
        exact hM1_avoid_stage1 (k, true) _ hRet_sub u (fun h =>
          Set.disjoint_left.mp (hClear_car.2.2.2.2.1 l) h
            (s24c_baseCap0_sub_carrier outCaps (k, true)
              ((sub24_baseCap0 outCaps (k, true)).disc.range_core_subset ⟨u, rfl⟩)))
    hM1_clear_localFill_closed := fun k l j hnot => by
      have hEx := hClear_car.2.2.2.1 l j
      cases hk : S1.kind l j with
      | parallelTorus =>
        exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill =>
        rw [hk] at hEx
        have hLoc_sub : s24cPunctureClosedBall S1 l j ⊆
            s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
          Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, by simp only [hk]; exact hx⟩⟩)
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (hMB1_collar k)]
        refine Disjoint.union_right ?_ (Disjoint.union_right ?_ ?_)
        · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
          exact hM1_avoid_stage1 (k, false) _ hLoc_sub u (fun h =>
            Set.disjoint_left.mp hEx.1 h (Or.inl (Or.inl
              (s24c_baseCap0_sub_carrier outCaps (k, false)
                ((sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩)))))
        · exact hEx.1.mono_right ((Set.subset_iUnion (fun m =>
            SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
            (Set.subset_union_right.trans Set.subset_union_left))
        · rw [Set.disjoint_right]; rintro _ ⟨u, -, rfl⟩
          exact hM1_avoid_stage1 (k, true) _ hLoc_sub u (fun h =>
            Set.disjoint_left.mp hEx.1 h (Or.inl (Or.inl
              (s24c_baseCap0_sub_carrier outCaps (k, true)
                ((sub24_baseCap0 outCaps (k, true)).disc.range_core_subset ⟨u, rfl⟩)))))
    hM1_hit_inner := fun k m isB u v hne hEq => by
      cases isB
      · exact E2.hM1_hit_inner (k, false) (m, true) u v hne hEq
      · exact E2.hM1_hit_inner (k, true) (m, true) u v hne hEq
    hM1_hit_transv := fun k m isB u v hne hEq => by
      cases isB
      · exact E2.hM1_hit_transv (k, false) (m, true) u v hne hEq
      · exact E2.hM1_hit_transv (k, true) (m, true) u v hne hEq
    C_parA := C_parA
    C_parB := C_parB
    hCpar_collar := fun k j h p hp => by
      constructor
      · refine (hCnew_col (⟨k, j.cast (C0.hG_eq k), h⟩, false) p hp).trans ?_
        refine (C0.hCpar_collar (⟨k, j.cast (C0.hG_eq k), h⟩, false) p hp).trans ?_
        exact congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 C0.hG_eq C0.hB_A C0.hB_B
          (⟨k, j.cast (C0.hG_eq k), h⟩, false))
      · refine (hCnew_col (⟨k, j.cast (C0.hG_eq k), h⟩, true) p hp).trans ?_
        refine (C0.hCpar_collar (⟨k, j.cast (C0.hG_eq k), h⟩, true) p hp).trans ?_
        exact congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 C0.hG_eq C0.hB_A C0.hB_B
          (⟨k, j.cast (C0.hG_eq k), h⟩, true))
    hCpar_small := fun k j h =>
      ⟨hCnew_sm (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_sm (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_disj_M1 := fun m k j h =>
      ⟨hCnew_M1 (⟨k, j.cast (C0.hG_eq k), h⟩, false) m,
       hCnew_M1 (⟨k, j.cast (C0.hG_eq k), h⟩, true) m⟩
    hCpar_open_disj_ownStage1 := fun k j h =>
      ⟨hCnew_s1 (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_s1 (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_clear_ext := fun k j h =>
      ⟨hCnew_ext (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_ext (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_clear_v0Stage4Obs := fun k j h =>
      ⟨hCnew_v0 (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_v0 (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_clear_crescent := fun m k j h =>
      ⟨hCnew_cr (⟨k, j.cast (C0.hG_eq k), h⟩, false) m,
       hCnew_cr (⟨k, j.cast (C0.hG_eq k), h⟩, true) m⟩
    Z_fill_sep := E2.Z_fill_sep
    hZfill_closed := E2.hZfill_closed
    hZfill_disj := E2.hZfill_disj
    hM1_pair := fun k m isB => by
      cases isB
      · exact E2.hM1_pair (k, false) (m, true)
      · exact E2.hM1_pair (k, true) (m, true)
  }
  have hKpar_sub_obs : K_par ⊆ s24cStage1Obs Qv hLift S1 K_par :=
    fun _ hx => Or.inl (Or.inl (Or.inr hx))
  have hInner_clear (α : Sub24BaseCapIdx Qv) :
      Disjoint ((E2.M_1 α).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2}) K_par := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
    refine hM1_avoid_stage1 α K_par hKpar_sub_obs u fun h0 => ?_
    rcases Set.mem_iUnion.mp h0 with ⟨m, z, hz, hzEq⟩
    exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps α m)
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
      (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hzEq⟩)
  refine ⟨sep, {
    hM1_inner_clear_narrow512_global := fun k => ⟨hInner_clear (k, false), hInner_clear (k, true)⟩
    hMA1_clear_parTorus := fun k l sgn α ρ hα0 hα hρ0 hρ => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huT
      exact hM1_avoid_stage1 (k, false) _ (hCover l sgn hα0 hα hρ0 hρ) u
        (fun h => Set.disjoint_left.mp
          (sub24_p_capA0_core_disj_parTorus outCaps k l sgn hα0 hα hρ0 hρ) ⟨u, rfl⟩ h) huT
    hMA1_dp_inner := fun l u v hne hEq =>
      E2.hM1_hit_inner (l, false) (l, false) u v (fun h => hne (congrArg Prod.snd h)) hEq
    hMA1_self_transv := fun l u v hne hEq =>
      E2.hM1_hit_transv (l, false) (l, false) u v (fun h => hne (congrArg Prod.snd h)) hEq
  }⟩

/-- **Enriched `Sub24Prot_03A` Pass-2B Driver**:
Directly upgrades `sub24Prot_pass2B_stepC_of_pass2A` (`K_par = sub24NarrowClosedShellUnionC Qv (1 / 512)`)
to `∃ sep, SwM1DonorSepExtra sep`. -/
theorem swM1Donor_exact_sep_with_extra_of_pass2A
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (G_all : ∀ l : Qv.Q.S.κ, Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l (sph l).x_hit.1 (Set.range (sph l).sphere.core))
    (hPar_disj_Dnar : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint (G_all k).D_nar.disc (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)))
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (f₂ : B.Idx → Euc 2 → M)
    (hf₂_cont : ∀ i, ContinuousOn (f₂ i) parabLens2D)
    (hf₂_bdry : ∀ i p, p ∈ parabLensBdry2D →
      f₂ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₂_disj : ∀ i, Disjoint (f₂ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪
        s24cLocalFillUnion S1 ∪
        ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l))
    (hf₂_shell : ∀ i p, p ∈ parabLens2D →
      dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₂ i p)) <
        (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) :
    ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      SwM1DonorSepExtra sep := by
  obtain ⟨SC⟩ := sub24Prot_pass2B_stepC_of_pass2A Qv hLift hFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClear hSplit hCL hHalfway sph G_all hPar_disj_Dnar
    C0 B f₂ hf₂_cont hf₂_bdry hf₂_disj hf₂_shell
  have hKcl : IsClosed (sub24NarrowClosedShellUnionC Qv (1 / 512)) :=
    sub24_narrowClosedShellUnionC_isClosed Qv (1 / 512) hFull.cornerChart_lf
  have hKsub : sub24NarrowClosedShellUnionC Qv (1 / 512) ⊆ s24cParTorusShellUnion Qv :=
    sub24_narrowClosedShellUnionC_sub_shell Qv (1 / 512)
  have hClear_car : P1AStage4Stage1Clear ε_s1 outCaps.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClear
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull outCaps S1 C0 B hKcl SC
  obtain ⟨D_sub⟩ := sub24_pullIn_outerAnnulus_hits Qv hLift hFull outCaps S1 hClear_car C0 B hKcl hKsub SD
  let D := sub24_innerHits_to_s24c D_sub
  obtain ⟨E2⟩ := sub24_stepE2_paired_pushOff_baseCaps_param Qv hLift hFull outCaps S1 Z_slab
    hZsl_cl hZsl_disj C0 B hKcl D
  exact swM1Donor_stepF_exact_with_extra Qv hLift hFull outCaps S1 hClear_car C0 B D E2

/-- **Unconditional Monotone-Entry Stage-1 + `Extra05Round1SeparatedCapsV2` + `SwM1DonorSepExtra`
Avoiding Arbitrary Admissible `Z_user`**:
Exact enriched twin of `Sub24Prot_03B.sub24Prot_exists_monotone_S1_and_sep_avoiding` (`k = 0`). -/
theorem swM1Donor_exists_monotone_S1_sep_and_extra_avoiding
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (Z_user : Set M) (hZuser_cl : IsClosed Z_user)
    (hZuser_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_user)
    (hZuser_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_user) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_user) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      SwM1DonorSepExtra sep := by
  classical
  have hFull := hEx.toFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    min_le_right _ _
  let Z_core : Set M :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_user
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZuser_cl
  have hZcar_whit : ∀ k : Qv.Q.S.κ,
      Disjoint (Set.range (Qv.Q.S.whitney k).core) oc.toF3S2.clean.carrierUnion := fun k =>
    disjoint_iUnion_right.mpr fun m =>
      Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
        (oc.toF3S2.clean.capB_disj_whitney m k).symm
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((hZcar_whit k).union_right (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right (hZuser_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    ((((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right (hZuser_col k))
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
  have hSphUnion_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core) :=
    sub24Prot_preSphereCoreUnion_isClosed Qv hLift hFull oc sph₀
  obtain ⟨bundle⟩ := sub24_exists_preS1_narrowBundle Qv hLift hEx
    oc.toF3S2.carrierUnion_closed (fun k => (hZcar_whit k).symm) sph₀ hSphUnion_cl
  obtain ⟨S1, hClearV3_CL, hHalfway, hSphTor, hSphForRet, hSphLoc, hρ_le, hδ_le, hZfor_disj⟩ :=
    sub24Prot_exists_monotone_stage1_handoff_V3 η_fill Qv hLift hEx oc sph₀
      ε (fun i => (hε_bounds i).1)
      Z_extra hZextra_cl hZextra_whit hZextra_col
      bundle.Z_for bundle.hZfor_cl bundle.hZfor_whit bundle.hZfor_col
      bundle.ρ_cap bundle.hρ_cap bundle.δ_cap bundle.hδ_cap
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearV3_CL.1.1.1 x).2.2.2.1, (hClearV3_CL.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z_extra :=
    (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left
  have hProbe_sub : probe.Z_probe ⊆ Z_extra :=
    (Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left
  have hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra :=
    Set.subset_union_right.trans Set.subset_union_left
  have hClear_car : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClearV3_CL.1.1
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε_bounds hε_capA
    S1 hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClear_car C0
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
    sub24_pass012A_rawFamily_narrowShell_256 Qv hLift hEx oc probe sph₀ bundle
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.2
      hSphTor hSphForRet hSphLoc hρ_le hδ_le hZfor_disj C0 B
  let sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅ := fun m =>
    (sph₀ m).toRound1SphereOne S1 (hSphTor m) (hSphForRet m) (hSphLoc m)
  let G_all : ∀ l : Qv.Q.S.κ,
      Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l
        (sph l).x_hit.1 (Set.range (sph l).sphere.core) := fun l =>
    sub24_mk_pass2A_narrowGuardData hEx bundle S1 hρ_le hδ_le hZfor_disj l
  have hPar_disj_Dnar : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint (G_all k).D_nar.disc (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)) :=
    fun k j hpar => sub24_guardData_nar_disj_notCar hEx bundle S1 hρ_le hδ_le hZfor_disj k j
      (hHalfway.parTorus_not_mem_carrier k j hpar)
  obtain ⟨sep, hExtra⟩ :=
    swM1Donor_exact_sep_with_extra_of_pass2A Qv hLift hFull oc probe
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.1.2.2.1 hClearV3_CL.2
      hHalfway sph G_all hPar_disj_Dnar hZsl_cl hZsl_disj C0 B f₂ hf₂_c hf₂_b hf₂_d hf₂_s
  exact ⟨oc, probe, ε, hε_bounds, hε_capA, S1, sep, hClearV3_CL, hHalfway, hExtra⟩

/-- **UNCONDITIONAL Enriched Monotone-Entry Angular-Reserve Supply (`k = 0`)**:
Exact drop-in upgrade of `SwRootWire_02.swRootWire_sub24MonotoneAngularSupply_uncond` carrying
`SwM1DonorSepExtra sep` alongside `V0Stage1ClearV3_ClosedLoc` and `Sub24ProtStage1HalfwayNeck`. -/
theorem swM1Donor_monotoneAngularSupply_with_extra_uncond
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
          cdxUltra25B_angularReserveUnion Qv) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      SwM1DonorSepExtra sep := by
  obtain ⟨hAng_cl, hAng_whit, hAng_col⟩ :=
    cdxUltra25B_angularReserveUnion_admissible Qv hLift hEx.toFull
  exact swM1Donor_exists_monotone_S1_sep_and_extra_avoiding η_fill Qv hLift hEx
    (cdxUltra25B_angularReserveUnion Qv) hAng_cl hAng_whit hAng_col

end EnrichedSepSupply

#print axioms swM1Donor_stepF_exact_with_extra
#print axioms swM1Donor_exact_sep_with_extra_of_pass2A
#print axioms swM1Donor_exists_monotone_S1_sep_and_extra_avoiding
#print axioms swM1Donor_monotoneAngularSupply_with_extra_uncond

end Poincare4DModern.Core
