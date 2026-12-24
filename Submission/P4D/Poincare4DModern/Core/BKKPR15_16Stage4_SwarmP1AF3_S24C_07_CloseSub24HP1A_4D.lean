import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7B_MonotoneCompactGuardSep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_03B2_Round1StepBFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_F3Sub3V3Close4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 07: Unconditional `Sub2.4` Closure (`k = 1 → 0`) into Frozen `hP1A_v3`
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_07_CloseSub24HP1A_4D`)

Closes Frontier #3 `Sub2.4` completely (`k = 0`) strictly over the `S24C_06C*` / `S24C_07*` chain
with ZERO frozen-file edits (`Inv2 = V0CanonicalInv2V3` and `V0Sub2_5_Stage2GropeResolution_V3`
strictly untouched):

1. **`s24c_07_exists_sub24_stage1_and_sep`**: given `(Qv, hLift, hEx : Sub24ProtStage3Extra)`,
   unconditionally constructs `(oc, probe, ε, S1)` satisfying `V0Stage1ClearV3_ClosedLoc` AND
   literal `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)` via:
   - `Sub24Prot_01B.sub24Prot_exists_preSpheres_all`,
   - `S24C_06C7B.s24c_06c7b_exists_monotone_S1_and_exact_sep` (monotone Stage-1 handoff +
     Pass 0 + Pass 1 + Pass 2A + `1/512`-guarded Pass 2B),
   - `Sub24_03A2.sub24_stage0_clean_family_exists` + `S24C_03B2.s24c_stageB_collar_and_raw_fill`.
2. **`s24c_07_hP1A_v3_of_sub25V3`**:
   `V0Sub2_5_Stage2GropeResolution_V3 → Poincare4DModern.Core.hP1A_v3`!
   Reduces untouched frozen `Poincare4DModern.Core.hP1A_v3` to the SINGLE remaining Frontier #3
   sub-cell `V0Sub2_5_Stage2GropeResolution_V3` (`Sub2.4` closed at `k = 0`, `F3-Sub3` closed at
   `k = 0`, `Sub4..6` closed at `k = 0`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section CloseSub24HP1A

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Unconditional `Sub2.4` Stage-1 + Round-1 Separated Caps Package (`s24c_07_exists_sub24_stage1_and_sep`)**:
Given `(Qv, hLift, hEx : Sub24ProtStage3Extra)`, unconditionally produces `(oc, probe, ε, S1)` with
`V0Stage1ClearV3_ClosedLoc` and literal `Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1`! -/
theorem s24c_07_exists_sub24_stage1_and_sep
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  classical
  have hFull := hEx.toFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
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
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZcore_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_core := fun k =>
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)
  have hZcore_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_core := fun k =>
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)
  obtain ⟨S1, hClearV3_CL, hBuildSep⟩ :=
    s24c_06c7b_exists_monotone_S1_and_exact_sep η_fill Qv hLift hEx oc probe sph₀
      ε (fun i => (hε_bounds i).1) Z_core hZcore_cl hZcore_whit hZcore_col
      (Set.subset_union_left.trans Set.subset_union_left)
      (Set.subset_union_right.trans Set.subset_union_left)
      Set.subset_union_right
  have hClearCar : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1 :=
    (v0Stage1ClearV3_mono_Z (Set.subset_union_left.trans Set.subset_union_left) hClearV3_CL.1).1
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearCar.1 x).2.2.2.1, (hClearCar.1 x).2.2.2.2⟩)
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
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε_bounds hε_capA S1
    hClearCar pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClearCar C0
  obtain ⟨sep⟩ := hBuildSep hZsl_cl hZsl_disj C0 B
  exact ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, ⟨sep⟩⟩

/-- **1-Leaf Pillar 1A Reduction (`s24c_07_hP1A_v3_of_sub25V3`)**:
Closes Frontier #3 `Sub2.4` unconditionally (`k = 0`) into untouched frozen
`Poincare4DModern.Core.hP1A_v3`, leaving ONLY frozen `V0Sub2_5_Stage2GropeResolution_V3`! -/
theorem s24c_07_hP1A_v3_of_sub25V3
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, ⟨sep⟩⟩ :=
    s24c_07_exists_sub24_stage1_and_sep η_fill Qv hLift hEx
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
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight
      D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

end CloseSub24HP1A

#print axioms s24c_07_exists_sub24_stage1_and_sep
#print axioms s24c_07_hP1A_v3_of_sub25V3

end Poincare4DModern.Core
