/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03A_Pass2BParTorusClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06D3_GuardFactoryAndPass012A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_03B2_Round1StepBFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Protective Route — Module 03B: Complete `Sub2.4` Closure to Untouched Frozen `hP1A_v3`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D`)

Completes the monotone-entry narrow-shell `Sub2.4` pipeline and wires it directly into
untouched frozen `Poincare4DModern.Core.hP1A_v3` with ZERO edits to frozen `Inv2 = V0CanonicalInv2V3`,
`V0Sub2_5_Stage2GropeResolution_V3`, `Sub3`, `Sub4..6`, Pillar B, `GPTLead*`, or `hP1A_v3`:

1. `sub24Prot_exists_monotone_S1_and_sep_avoiding`:
   Given ANY additional admissible closed Whitney-clear, collar-clear obstacle `Z_user : Set M`
   (e.g., `∅`, or `cdxUltra25B_angularReserveUnion Qv` for Prop. 16.2 B–B transfers!),
   unconditionally constructs `(outCaps, probe, ε, hε, hεA, S1, hClearV3_CL, hHalfway, sep)`
   with `V0Stage1ClearV3_ClosedLoc ε (Z_core ∪ Z_user) S1` AND literal
   `Extra05Round1SeparatedCapsV2` directly from `Sub24ProtStage3Extra` (`Sub24Prot_01A`,
   unconditionally discharged from closed Frontier #2!).
2. `sub24Prot_exists_monotone_S1_and_sep`:
   Specialization at `Z_user = ∅` giving `V0Stage1ClearV3_ClosedLoc ε Z_core S1` +
   `Sub24ProtStage1HalfwayNeck` + `Nonempty (Extra05Round1SeparatedCapsV2 ...)`.
3. `sub24Prot_hP1A_v3_of_sub25V3`:
   Proves untouched frozen `Poincare4DModern.Core.hP1A_v3` assuming ONLY frozen
   `V0Sub2_5_Stage2GropeResolution_V3`!
4. `sub24Prot_hP1A_v3_of_v15_caseA_and_joint` & `sub24Prot_hP1A_v3_of_v15_caseA_bodyR2BV3_childB`:
   Eliminates Slot 1 (`Sub2.4`) completely from the `Frontier_Swarm_V15` witness chain,
   proving untouched frozen `Poincare4DModern.Core.hP1A_v3` from ONLY the `Sub2.5` V15 slots!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Sub24ProtClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Unconditional Monotone-Entry Stage-1 Handoff + Exact Round-1 Cap Separation Avoiding
Arbitrary Admissible `Z_user` (`sub24Prot_exists_monotone_S1_and_sep_avoiding`)**:
Constructs `(outCaps, probe, ε, hε, hεA, S1, hClearV3_CL, hHalfway, sep)` clearing `Z_core ∪ Z_user`
with literal `Extra05Round1SeparatedCapsV2` directly from `Sub24ProtStage3Extra`. -/
theorem sub24Prot_exists_monotone_S1_and_sep_avoiding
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
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_user) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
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
  have hSep : Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) :=
    sub24Prot_exact_sep_of_pass2A Qv hLift hFull oc probe
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.1.2.2.1 hClearV3_CL.2
      hHalfway sph G_all hPar_disj_Dnar hZsl_cl hZsl_disj C0 B f₂ hf₂_c hf₂_b hf₂_d hf₂_s
  exact ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, hHalfway, hSep⟩

/-- **Unconditional Monotone-Entry Stage-1 Handoff + Exact Round-1 Cap Separation
(`sub24Prot_exists_monotone_S1_and_sep`)**:
Specialization of `sub24Prot_exists_monotone_S1_and_sep_avoiding` at `Z_user = ∅`. -/
theorem sub24Prot_exists_monotone_S1_and_sep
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
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, hHalfway, hSep⟩ :=
    sub24Prot_exists_monotone_S1_and_sep_avoiding η_fill Qv hLift hEx ∅ isClosed_empty
      (fun _ => disjoint_empty _) (fun _ => disjoint_empty _)
  exact ⟨oc, probe, ε, hε_bounds, hε_capA, S1,
    v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClearV3_CL, hHalfway, hSep⟩

end Sub24ProtClosure

/-- **1-Leaf Pillar 1A Closure (`sub24Prot_hP1A_v3_of_sub25V3`)**:
Unconditionally closes `Sub2.4` and proves untouched frozen `Poincare4DModern.Core.hP1A_v3`
assuming ONLY frozen `V0Sub2_5_Stage2GropeResolution_V3`! -/
theorem sub24Prot_hP1A_v3_of_sub25V3
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, _, ⟨sep⟩⟩ :=
    sub24Prot_exists_monotone_S1_and_sep η_fill Qv hLift hEx
  obtain ⟨S2_r1, hInv2⟩ :=
    h25 η_fill Qv hLift hEx.toFull oc probe hε_bounds hε_capA S1 hClearV3_CL.1 sep
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3_CL.1.2.2.2
  obtain ⟨U⟩ :=
    v0_f3_sub3_v3_uncond η_fill Qv hLift hEx.toFull ownProbe S1 hS1_own
      hClearV3_CL.1.1.2.1 hClearV3_CL.1.1.2.2.1 hClearV3_CL.1.2.1 S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- **2-Slot `Frontier_Swarm_V15` Closure (`sub24Prot_hP1A_v3_of_v15_caseA_and_joint`)**:
Eliminates Slot 1 (`Sub2.4`) completely from the V15 3-slot chain, proving untouched frozen
`Poincare4DModern.Core.hP1A_v3` assuming ONLY `(V0D03StageAwareCaseAChoice_ClosedLoc,
V0D04JointCaseAR2BV3AndChildB)`! -/
theorem sub24Prot_hP1A_v3_of_v15_caseA_and_joint
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, _, hSep⟩ :=
    sub24Prot_exists_monotone_S1_and_sep η_fill Qv hLift hEx
  obtain ⟨sep', hSelA⟩ :=
    hCaseA η_fill Qv hLift hEx.toFull oc probe hε_bounds hε_capA S1 hClearV3_CL hSep
  obtain ⟨S2_r1, hInv2⟩ :=
    v0d04_sub25ClosedLoc_of_jointCaseAR2BV3AndChildB hJoint η_fill Qv hLift hEx.toFull oc probe
      hε_bounds hε_capA S1 hClearV3_CL sep' hSelA
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3_CL.1.2.2.2
  obtain ⟨U⟩ :=
    v0_f3_sub3_v3_uncond η_fill Qv hLift hEx.toFull ownProbe S1 hS1_own
      hClearV3_CL.1.1.2.1 hClearV3_CL.1.1.2.2.1 hClearV3_CL.1.2.1 S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- **3-Slot `Frontier_Swarm_V15` Closure (`sub24Prot_hP1A_v3_of_v15_caseA_bodyR2BV3_childB`)**:
Eliminates Slot 1 (`Sub2.4`) completely from the V15 4-slot chain, proving untouched frozen
`Poincare4DModern.Core.hP1A_v3` from ONLY `(V0D03StageAwareCaseAChoice_ClosedLoc,
V0D04CaseABodyWithR2BChildASpecV3, V0D04SelectedCaseAChildBOnWideBodyV3)`! -/
theorem sub24Prot_hP1A_v3_of_v15_caseA_bodyR2BV3_childB
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hBodyR2BV3 : V0D04CaseABodyWithR2BChildASpecV3)
    (hChildB : V0D04SelectedCaseAChildBOnWideBodyV3) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Prot_hP1A_v3_of_v15_caseA_and_joint hCaseA
    (v0d04_jointCaseAR2BV3AndChildB_of_bodyR2BV3_and_childB hBodyR2BV3 hChildB)

#print axioms sub24Prot_exists_monotone_S1_and_sep_avoiding
#print axioms sub24Prot_exists_monotone_S1_and_sep
#print axioms sub24Prot_hP1A_v3_of_sub25V3
#print axioms sub24Prot_hP1A_v3_of_v15_caseA_and_joint
#print axioms sub24Prot_hP1A_v3_of_v15_caseA_bodyR2BV3_childB

end Poincare4DModern.Core
