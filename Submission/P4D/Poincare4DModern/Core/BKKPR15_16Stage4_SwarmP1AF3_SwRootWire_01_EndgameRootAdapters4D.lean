import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02C2_MonotoneStage1Handoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_03_CloseV15Slot3_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_91_RegularExitCoreEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_95_AProtectedBudgetedEndpoints4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Root Integration Adapters (`SwRootWire_01_EndgameRootAdapters4D`)

Zero-assumption, strictly `[propext, Classical.choice, Quot.sound]` signature adapters eliminating
impedance mismatches between all three active endgame proof lanes and the frozen root target
`Poincare4DModern.Core.hP1A_v3` → `Poincare4DModern.Final.poincare_4d_topological`:

1. **Slot 1 ↔ Slot 2 Pre-Stage-1 Angular-Reserve & Generalized Mixed-Partner Bridges**:
   - `SwRootWireSub25ClosedLoc` & `SwRootWireSub25ClosedLocAngularReserve`: generalized Stage-2
     resolution interfaces requiring NO all-Case-A restriction (`V0D03StageAwareCaseAChoice_ClosedLoc`)
     and directly exposing `V0Stage1ClearV3_ClosedLoc ε (Z_core ∪ cdxUltra25B_angularReserveUnion Qv) S1`
     required by BKKPR Prop. 16.2 adaptive donor transfers (`CdxUltra25B_85..90`, `Sub25BInj_07A/07B`,
     `CaseASep_08C`, `SwBBPush_*`, `SwCaseAAlt_*`).
   - `swRootWire_hP1A_v3_of_sub24ClosedLoc_and_sub25AngularReserve` &
     `swRootWire_hP1A_v3_of_sub24Narrow_and_sub25AngularReserve` &
     `swRootWire_hP1A_v3_of_monotoneAngularSupply_and_sub25`: wire Slot 1 (`Sub2.4` narrow-shell /
     closedLoc / monotone-entry `Sub24Prot`) directly with Slot 2 (`SwRootWireSub25ClosedLocAngularReserve`)
     into untouched frozen `Poincare4DModern.Core.hP1A_v3` with ZERO `S1` quantifier deadlock!
2. **`CdxUltra25B_39` Joint-Restore ↔ V15 `SpecV3` Bridge**:
   - `swRootWire_hP1A_v3_of_closedLocRestoreChoice_caseA_and_v15Joint`: directly bridges
     `CdxUltra25BClosedLocRestoreChoice CdxUltra25BSelectedCaseAPred` + `V0D04JointCaseAR2BV3AndChildB`
     into untouched frozen `Poincare4DModern.Core.hP1A_v3`.
3. **Slot 3 Exact Multi-Segment Middle-Connector Adapters (`A + J + E` & `A + J₁ + J₂ + E` → `V0D04JointCaseAR2BV3AndChildB`)**:
   - Resolves the `1/16 + 1/12000 > 1/16` radius wall when splicing `A` (`cdx25B_directIncomingRadius = 1/16 * r1Cap`)
     with one or two middle connectors (`J` up to `1/64 * r1Cap`, or `J₁, J₂` at `stage4TwoRoundEta_v4`)
     and `E` (`stage4TwoRoundEta_v4`) inside ONE open room of radius `cdx25B_directMerRadius = 1/8 * r1Cap`!
   - `swRootWire_wide_coreEntry_of_three_annuli` (`A + J + E`) and
     `swRootWire_wide_coreEntry_of_four_annuli` (`A + J₁ + J₂ + E`, matching `CdxAstra25_PositiveProtectedSeam4D`).
   - `swRootWire_all_wideCoreEntry_of_selectedBodyPuncIdx` (exact `D.f x : Fin genus ≃ Fin g` transport).
   - `swRootWire_v15_slot3_joint_of_middle_connector_on_childALead03`: fixes `(D, SpecV3, CA)` via
     `ChildALead_03` and `(Sph, A, d, E)` for all `i` via `Cdx25B_95` OUTSIDE `∀ x j`, reducing exact
     root Slot 3 `V0D04JointCaseAR2BV3AndChildB` to constructing a single middle connector `J` from
     `A(3/2)` to `E(1)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Generalized Mixed-Partner & Pre-Stage-1 Angular-Reserve `Sub2.5` Root Bridges -/

/-- **Generalized `ClosedLoc` Stage-2 Grope Resolution (NO all-Case-A restriction)**:
Takes `V0Stage1ClearV3_ClosedLoc` and `Nonempty (Extra05Round1SeparatedCapsV2 ...)` (allowing a
fresh `sep'` or direct mixed A/B Prop. 16.2 transfer) and returns `V0Round1WitnessV3`. -/
def SwRootWireSub25ClosedLoc : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)

/-- **Pre-Stage-1 Angular-Reserve `ClosedLoc` Stage-2 Grope Resolution (NO all-Case-A restriction)**:
Directly provides `V0Stage1ClearV3_ClosedLoc ε (Z_core ∪ cdxUltra25B_angularReserveUnion Qv) S1`
as consumed by `CdxUltra25B_85.cdxUltra25B_adaptive_actual_selected_hit_transfers`, `CaseASep_08C`,
and `Sub25BInj_07A/07B` Prop. 16.2 B–B donor transfers! -/
def SwRootWireSub25ClosedLocAngularReserve : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)

/-- **Reserve-Aware Halfway-Neck `ClosedLoc` Stage-2 Grope Resolution (NO all-Case-A restriction)**:
Provides BOTH `V0Stage1ClearV3_ClosedLoc ε (Z_core ∪ cdxUltra25B_angularReserveUnion Qv) S1` AND
`Sub24ProtStage1HalfwayNeck Qv hLift S1` (`outer_collar_eq` on `‖v‖ < 9/8`!) alongside
`Nonempty (Extra05Round1SeparatedCapsV2 ...)` — exact target for BKKPR Fig. 15.6/16.12
exterior Stage-1 shell tubing (`SwBBPush_*` / `SwCaseAAlt_*`)! -/
def SwRootWireSub25ClosedLocHalfwayAngularReserve : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)

/-- **Reserve-Aware Monotone-Entry Stage-1 + `Sub2.4` Supply Interface**:
Exact output shape of `Sub24Prot_03B.sub24Prot_exists_monotone_S1_and_sep_avoiding` instantiated
at `Z_user = cdxUltra25B_angularReserveUnion Qv` (including `Sub24ProtStage1HalfwayNeck`)! -/
def SwRootWireSub24MonotoneAngularSupply : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
          cdxUltra25B_angularReserveUnion Qv) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)

theorem swRootWire_sub25ClosedLoc_of_v3
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) : SwRootWireSub25ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear ⟨sep⟩
  exact h25 η_fill Qv hLift hFull oc probe hε hεA S1 hClear.1 sep

theorem swRootWire_sub25ClosedLoc_of_v15_slots23
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) : SwRootWireSub25ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hSep
  obtain ⟨sep', hSelA⟩ := hCaseA η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep
  exact v0d04_sub25ClosedLoc_of_jointCaseAR2BV3AndChildB hJoint η_fill Qv hLift hFull
    oc probe hε hεA S1 hClear sep' hSelA

theorem swRootWire_sub25ClosedLocAngularReserve_of_closedLoc
    (h25 : SwRootWireSub25ClosedLoc) : SwRootWireSub25ClosedLocAngularReserve := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hSep
  exact h25 η_fill Qv hLift hFull oc probe hε hεA S1
    (v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClear) hSep

/-- **Unified `Sub2.4 (ClosedLoc)` + Pre-Stage-1 Angular-Reserve `Sub2.5` → Frozen `hP1A_v3`**:
Unions `cdxUltra25B_angularReserveUnion Qv` into Stage-1 pre-reservation (`Z_extra`) BEFORE building
`S1`, eliminating ANY `S1` quantifier mismatch between Slot 1 (`Sub2.4`) and Slot 2 (BKKPR Prop. 16.2
adaptive donor transfers in `CdxUltra25B_85..90` / `Sub25BInj_07A/07B` / `CaseASep_08C`)! -/
theorem swRootWire_hP1A_v3_of_sub24ClosedLoc_and_sub25AngularReserve
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (h25 : SwRootWireSub25ClosedLocAngularReserve) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine cdxUltra25B_hP1A_v3_of_sub2ClosedLoc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨Z_sub24, hZ24_cl, hZ24_whit, hZ24_col, h24_build⟩ :=
    h24 η_fill Qv hLift hFull oc probe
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
  obtain ⟨hAng_cl, hAng_whit, hAng_col⟩ := cdxUltra25B_angularReserveUnion_admissible Qv hLift hFull
  let Z_extra : Set M := (Z_core ∪ Z_sub24) ∪ cdxUltra25B_angularReserveUnion Qv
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
  refine ⟨ε, Z_extra, fun i => (hε_bounds i).1,
    (hZcore_cl.union hZ24_cl).union hAng_cl,
    fun k => ((hZcore_whit k).union_right (hZ24_whit k)).union_right (hAng_whit k),
    fun k => ((hZcore_col k).union_right (hZ24_col k)).union_right (hAng_col k), ?_⟩
  intro S1 hClearAll
  have hClear24 : V0Stage1ClearV3_ClosedLoc ε (Z_core ∪ Z_sub24) S1 :=
    v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClearAll
  have hClear25 : V0Stage1ClearV3_ClosedLoc ε (Z_core ∪ cdxUltra25B_angularReserveUnion Qv) S1 :=
    v0Stage1ClearV3_closedLoc_mono_Z
      (union_subset (subset_union_left.trans subset_union_left) subset_union_right) hClearAll
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClear24.1.1.1 x).2.2.2.1, (hClear24.1.1.1 x).2.2.2.2⟩)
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
  have hSep : Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) :=
    h24_build hε_bounds hε_capA S1 hClear24 pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨S2_r1, hInv2⟩ := h25 η_fill Qv hLift hFull oc probe hε_bounds hε_capA S1 hClear25 hSep
  exact ⟨S2_r1, hInv2⟩

/-- Narrow-shell Slot 1 + Pre-Stage-1 Angular-Reserve `Sub2.5` → Untouched Frozen `hP1A_v3`. -/
theorem swRootWire_hP1A_v3_of_sub24Narrow_and_sub25AngularReserve
    (hSub24_narrow : Sub24NarrowShellStepC_ClosedLoc)
    (h25 : SwRootWireSub25ClosedLocAngularReserve) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_sub24ClosedLoc_and_sub25AngularReserve
    (sub24_v3_closedLoc_of_narrowShellStepC hSub24_narrow) h25

/-- Monotone-entry Slot 1 (`Sub24Prot_03B` with `cdxUltra25B_angularReserveUnion` + `hHalfway`) +
Halfway-Neck Angular-Reserve `Sub2.5` (`SwBBPush_*` / `SwCaseAAlt_*`) → Untouched Frozen `hP1A_v3`! -/
theorem swRootWire_hP1A_v3_of_monotoneAngularSupply_and_halfwaySub25
    (h24 : SwRootWireSub24MonotoneAngularSupply)
    (h25 : SwRootWireSub25ClosedLocHalfwayAngularReserve) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, hHalfway, hSep⟩ :=
    h24 η_fill Qv hLift hEx
  obtain ⟨S2_r1, hInv2⟩ :=
    h25 η_fill Qv hLift hEx.toFull oc probe hε_bounds hε_capA S1 hClearV3_CL hHalfway hSep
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

/-- Monotone-entry Slot 1 (`Sub24Prot` with `cdxUltra25B_angularReserveUnion`) +
Pre-Stage-1 Angular-Reserve `Sub2.5` → Untouched Frozen `hP1A_v3`! -/
theorem swRootWire_hP1A_v3_of_monotoneAngularSupply_and_sub25
    (h24 : SwRootWireSub24MonotoneAngularSupply)
    (h25 : SwRootWireSub25ClosedLocAngularReserve) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_monotoneAngularSupply_and_halfwaySub25 h24
    (fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull oc probe _ hε hεA S1 hClear _ hSep =>
      h25 η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep)

/-- Monotone-entry Slot 1 + V15 Slots 2 & 3 → Untouched Frozen `hP1A_v3`. -/
theorem swRootWire_hP1A_v3_of_monotoneAngularSupply_and_v15_slots23
    (h24 : SwRootWireSub24MonotoneAngularSupply)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_monotoneAngularSupply_and_sub25 h24
    (swRootWire_sub25ClosedLocAngularReserve_of_closedLoc
      (swRootWire_sub25ClosedLoc_of_v15_slots23 hCaseA hJoint))

/-! ## Section 2: `CdxUltra25B_39` Joint-Restore ↔ V15 `SpecV3` Bridge -/

/-- Bridges `CdxUltra25B_39`'s NoPar joint-restoration interface directly into V15 Slot 3
`V0D04JointCaseAR2BV3AndChildB` (eliminating separate `CdxUltra25BCaseACoreEntryLeaf` requirements!). -/
theorem swRootWire_hP1A_v3_of_closedLocRestoreChoice_caseA_and_v15Joint
    (hRestoreCaseA : CdxUltra25BClosedLocRestoreChoice CdxUltra25BSelectedCaseAPred)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_sub2ClosedLoc
    (cdxUltra25B_sub2ClosedLoc_of_chosen_sep
      (cdxUltra25B_sub24ClosedLoc_choice_of_joint_restore hRestoreCaseA)
      (v0d04_sub25ClosedLoc_of_jointCaseAR2BV3AndChildB hJoint))

/-! ## Section 3: Slot 3 Exact Multi-Segment Middle-Connector Adapters (`A + J + E` & `A + J₁ + J₂ + E` → `V0D04JointCaseAR2BV3AndChildB`) -/

section MultiSegmentMeridianBudget

abbrev swRootWire_merRadius32 (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r1CapRadius η_fill) 8 (by omega)

abbrev swRootWire_merRadius64 (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r1CapRadius η_fill) 16 (by omega)

lemma swRootWire_merRadius32_eq (η_fill : ControlRadius) (t : HalfLine) :
    swRootWire_merRadius32 η_fill t = (1 / 32 : ℝ) * extra05_r1CapRadius η_fill t := by
  unfold swRootWire_merRadius32
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r1CapRadius_one_lipschitz η_fill)]
  norm_num; ring

lemma swRootWire_merRadius64_eq (η_fill : ControlRadius) (t : HalfLine) :
    swRootWire_merRadius64 η_fill t = (1 / 64 : ℝ) * extra05_r1CapRadius η_fill t := by
  unfold swRootWire_merRadius64
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r1CapRadius_one_lipschitz η_fill)]
  norm_num; ring

lemma swRootWire_native_le_merRadius64 (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ swRootWire_merRadius64 η_fill t := by
  rw [swRootWire_merRadius64_eq]
  linarith [cdx25B_native_cap_weight η_fill t, (extra05_r1CapRadius η_fill).pos t]

lemma swRootWire_two_native_le_merRadius64 {M : Type} {r : M → HalfLine}
    (η_fill : ControlRadius) {J₁ J₂ : Set M}
    (h1 : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) J₁)
    (h2 : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) J₂)
    (hMeet : (J₁ ∩ J₂).Nonempty) :
    HasControlDiameter r (swRootWire_merRadius64 η_fill) (J₁ ∪ J₂) :=
  extra05E_hasControlDiameter_union_weighted
    (chainControlRadius_one_lipschitz _ (by omega))
    (c₁ := 1 / 4) (c₂ := 1 / 4) (by norm_num) (by norm_num)
    (fun t => by rw [swRootWire_merRadius64_eq]; linarith [cdx25B_native_cap_weight η_fill t, (extra05_r1CapRadius η_fill).pos t])
    (fun t => by rw [swRootWire_merRadius64_eq]; linarith [cdx25B_native_cap_weight η_fill t, (extra05_r1CapRadius η_fill).pos t])
    (by norm_num) h1 h2 hMeet

lemma swRootWire_mid64_and_exit_le_merRadius32 {M : Type} {r : M → HalfLine}
    (η_fill : ControlRadius) {J E : Set M}
    (hJ : HasControlDiameter r (swRootWire_merRadius64 η_fill) J)
    (hE : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) E)
    (hMeet : (J ∩ E).Nonempty) :
    HasControlDiameter r (swRootWire_merRadius32 η_fill) (J ∪ E) :=
  extra05E_hasControlDiameter_union_weighted
    (chainControlRadius_one_lipschitz _ (by omega))
    (c₁ := 1 / 2) (c₂ := 1 / 4) (by norm_num) (by norm_num)
    (fun t => by rw [swRootWire_merRadius64_eq, swRootWire_merRadius32_eq]; ring_nf; rfl)
    (fun t => by rw [swRootWire_merRadius32_eq]; linarith [cdx25B_native_cap_weight η_fill t, (extra05_r1CapRadius η_fill).pos t])
    (by norm_num) hJ hE hMeet

lemma swRootWire_incoming_and_midExit32_small {M : Type} {r : M → HalfLine}
    (η_fill : ControlRadius) {A JE : Set M}
    (hA : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) A)
    (hJE : HasControlDiameter r (swRootWire_merRadius32 η_fill) JE)
    (hMeet : (A ∩ JE).Nonempty) :
    HasControlDiameter r (cdx25B_directMerRadius η_fill) (A ∪ JE) :=
  extra05E_hasControlDiameter_union_weighted
    (chainControlRadius_one_lipschitz _ (by omega))
    (c₁ := 1 / 2) (c₂ := 1 / 4) (by norm_num) (by norm_num)
    (fun t => by rw [cdx25B_directIncomingRadius_eq, cdx25B_directMerRadius_eq]; ring_nf; rfl)
    (fun t => by rw [swRootWire_merRadius32_eq, cdx25B_directMerRadius_eq]; ring_nf; rfl)
    (by norm_num) hA hJE hMeet

private lemma swRootWire_annulus_meet {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] (A B : Cdx25B2RegularAnnulus M)
    (hMatch : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = B.F (handleToEuc4 q.1)) :
    (A.F '' cdx25B_annulus ∩ B.F '' cdx25B_annulus).Nonempty := by
  let q : attachingRegion := extra05E_baseAttPt
  refine ⟨B.F (handleToEuc4 q.1), ⟨_, cdx25B2_param_mem (by norm_num) le_rfl q, hMatch q⟩,
    ⟨_, ?_, rfl⟩⟩
  simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q

/-- Open control room at `cdx25B_directMerRadius η_fill` (`1/8 * r1Cap`) containing `A ∪ J ∪ E`
where `A` has full `cdx25B_directIncomingRadius` (`1/16 * r1Cap`), `J` has `swRootWire_merRadius64`
(`1/64 * r1Cap`, over 180× `stage4TwoRoundEta_v4`!), and `E` has `stage4TwoRoundEta_v4`. -/
theorem swRootWire_joined_three_meridian_room {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} (η_fill : ControlRadius) (hr : Continuous r)
    (A J E : Cdx25B2RegularAnnulus M)
    (hA : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus))
    (hJ : HasControlDiameter r (swRootWire_merRadius64 η_fill) (J.F '' cdx25B_annulus))
    (hE : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus))
    (hAJ : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = J.F (handleToEuc4 q.1))
    (hJE : ∀ q : attachingRegion,
      J.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E.F (handleToEuc4 q.1)) :
    ∃ W : Set M, IsOpen W ∧
      (A.F '' cdx25B_annulus ∪ (J.F '' cdx25B_annulus ∪ E.F '' cdx25B_annulus)) ⊆ W ∧
      HasControlDiameter r (cdx25B_directMerRadius η_fill) W := by
  have hJE_sm := swRootWire_mid64_and_exit_le_merRadius32 η_fill hJ hE (swRootWire_annulus_meet J E hJE)
  have hA_JE_meet : (A.F '' cdx25B_annulus ∩ (J.F '' cdx25B_annulus ∪ E.F '' cdx25B_annulus)).Nonempty := by
    obtain ⟨w, hwA, hwJ⟩ := swRootWire_annulus_meet A J hAJ
    exact ⟨w, hwA, Or.inl hwJ⟩
  exact s2b_exists_open_nhd_controlDiam hr
    ((cdx25B_regular_annulus_compact A).union
      ((cdx25B_regular_annulus_compact J).union (cdx25B_regular_annulus_compact E)))
    (swRootWire_incoming_and_midExit32_small η_fill hA hJE_sm hA_JE_meet)

/-- Open control room at `cdx25B_directMerRadius η_fill` containing 4 annuli `A ∪ J₁ ∪ J₂ ∪ E`
(e.g. `CdxAstra25_PositiveProtectedSeam4D`'s `A, J` + torus connector `K` + `E`). -/
theorem swRootWire_joined_four_meridian_room {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} (η_fill : ControlRadius) (hr : Continuous r)
    (A J₁ J₂ E : Cdx25B2RegularAnnulus M)
    (hA : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus))
    (hJ₁ : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (J₁.F '' cdx25B_annulus))
    (hJ₂ : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (J₂.F '' cdx25B_annulus))
    (hE : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus))
    (hAJ₁ : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = J₁.F (handleToEuc4 q.1))
    (hJ₁J₂ : ∀ q : attachingRegion,
      J₁.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = J₂.F (handleToEuc4 q.1))
    (hJ₂E : ∀ q : attachingRegion,
      J₂.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E.F (handleToEuc4 q.1)) :
    ∃ W : Set M, IsOpen W ∧
      (A.F '' cdx25B_annulus ∪ ((J₁.F '' cdx25B_annulus ∪ J₂.F '' cdx25B_annulus) ∪ E.F '' cdx25B_annulus)) ⊆ W ∧
      HasControlDiameter r (cdx25B_directMerRadius η_fill) W := by
  have h12 := swRootWire_two_native_le_merRadius64 η_fill hJ₁ hJ₂ (swRootWire_annulus_meet J₁ J₂ hJ₁J₂)
  have h12E_meet : ((J₁.F '' cdx25B_annulus ∪ J₂.F '' cdx25B_annulus) ∩ E.F '' cdx25B_annulus).Nonempty := by
    obtain ⟨w, hw2, hwE⟩ := swRootWire_annulus_meet J₂ E hJ₂E
    exact ⟨w, Or.inr hw2, hwE⟩
  have h12E := swRootWire_mid64_and_exit_le_merRadius32 η_fill h12 hE h12E_meet
  have hA_12E_meet :
      (A.F '' cdx25B_annulus ∩ ((J₁.F '' cdx25B_annulus ∪ J₂.F '' cdx25B_annulus) ∪ E.F '' cdx25B_annulus)).Nonempty := by
    obtain ⟨w, hwA, hw1⟩ := swRootWire_annulus_meet A J₁ hAJ₁
    exact ⟨w, hwA, Or.inl (Or.inl hw1)⟩
  exact s2b_exists_open_nhd_controlDiam hr
    ((cdx25B_regular_annulus_compact A).union
      (((cdx25B_regular_annulus_compact J₁).union (cdx25B_regular_annulus_compact J₂)).union
        (cdx25B_regular_annulus_compact E)))
    (swRootWire_incoming_and_midExit32_small η_fill hA h12E hA_12E_meet)

end MultiSegmentMeridianBudget

section Slot3CoreEntryAdapters

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

private lemma swRootWire_exactDualCore_isClosed :
    IsClosed (⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
  rw [Set.iUnion_union_distrib]
  exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
    (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)

private lemma swRootWire_att_mem_annulus (q : attachingRegion) :
    handleToEuc4 q.1 ∈ cdx25B_annulus := by
  simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q

private lemma swRootWire_att_mem_openAnnulus (q : attachingRegion) :
    handleToEuc4 q.1 ∈ cdx25B_openAnnulus := by
  refine ⟨(swRootWire_att_mem_annulus q).1, ?_, (swRootWire_att_mem_annulus q).2.2⟩
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1‖ < 3 / 2
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]
  norm_num

private lemma swRootWire_att32_mem_annulus (q : attachingRegion) :
    euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
  cdx25B2_param_mem (by norm_num) le_rfl q

/-- **3-Annulus (`A + J + E`) Core-Entry Assembler (`swRootWire_wide_coreEntry_of_three_annuli`)**:
Splices a sphere-side annulus `A` (`cdx25B_directIncomingRadius`), ONE middle connector `J`
(`swRootWire_merRadius64`, including any `stage4TwoRoundEta_v4`), and a native shell exit `E`
(`stage4TwoRoundEta_v4`) directly into literal `CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j)`!
Respects `gpt34_separated_ends_ne` (`Disjoint (A.F '' cdx25B_annulus) (E.F '' cdx25B_annulus)`)
and resolves the `1/16 + 1/12000 > 1/16` radius wall automatically! -/
theorem swRootWire_wide_coreEntry_of_three_annuli
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (flipW : Bool) (A J E : Cdx25B2RegularAnnulus M)
    (hAIn : ∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
      (s31cFramedDiskBoundaryFlip Sph.b_punc flipW).map q)
    (hAJ : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = J.F (handleToEuc4 q.1))
    (hJE : ∀ q : attachingRegion,
      J.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E.F (handleToEuc4 q.1))
    (hOut : ∀ q : attachingRegion,
      E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((B.branch x).bB j).map q)
    (hSepAJ : Disjoint (A.F '' cdx25B_openAnnulus) (J.F '' cdx25B_annulus))
    (hSepAE : Disjoint (A.F '' cdx25B_annulus) (E.F '' cdx25B_annulus))
    (hSepJE : Disjoint (J.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus))
    (hACar : Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x))
    (hJCar : Disjoint (J.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x))
    (hEOpen : Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x))
    (hAExact : Disjoint (A.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hJExact : Disjoint (J.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hEExact : Disjoint (E.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hASphere : Disjoint (A.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
    (hJSphere : Disjoint (J.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hESphere : Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hASmall : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus))
    (hJSmall : HasControlDiameter r (swRootWire_merRadius64 η_fill) (J.F '' cdx25B_annulus))
    (hESmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus)) :
    CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j) := by
  obtain ⟨Room, hRoom, hRoomSub, hRoomSmall⟩ :=
    swRootWire_joined_three_meridian_room η_fill P.continuous_r A J E hASmall hJSmall hESmall hAJ hJE
  let Zcar := cdxUltra25_directChildCarrierObs B x
  let Zexact := ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Kobs := stage3WhitneyObstacle P Qv.Q.S.F'
  let Srange := Set.range Sph.D_sph.disc.framing
  let Eimg := E.F '' cdx25B_annulus
  let Z := Zcar ∪ (Kobs ∪ Zexact)
  have hZ : IsClosed Z :=
    (cdxUltra25_directChildCarrierObs_isClosed B x).union
      (Qv.Q.S.isClosed_obstacleW.union (swRootWire_exactDualCore_isClosed (sep := sep)))
  have hSrange : IsClosed Srange := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  have hEcl : IsClosed Eimg := (cdx25B_regular_annulus_compact E).isClosed
  -- Step 1: Join `A` and `J` in `V_AJ := Room \ (Z ∪ Srange ∪ Eimg)`.
  let V_AJ := Room ∩ ((Z ∪ Srange) ∪ Eimg)ᶜ
  have hVAJ_open : IsOpen V_AJ := hRoom.inter ((hZ.union hSrange).union hEcl).isOpen_compl
  have hVAJ_clear : Disjoint V_AJ ((Z ∪ Srange) ∪ Eimg) := Set.disjoint_left.mpr fun _ hv => hv.2
  have hVAJ_seam : ∀ q : attachingRegion, J.F (handleToEuc4 q.1) ∈ V_AJ := fun q => by
    have hJq : J.F (handleToEuc4 q.1) ∈ J.F '' cdx25B_annulus := ⟨_, swRootWire_att_mem_annulus q, rfl⟩
    have hAq : J.F (handleToEuc4 q.1) ∈ A.F '' cdx25B_annulus := by
      rw [← hAJ q]; exact ⟨_, swRootWire_att32_mem_annulus q, rfl⟩
    refine ⟨hRoomSub (Or.inl hAq), ?_⟩
    rintro (((hc | he') | hs) | hE)
    · exact Set.disjoint_left.mp hJCar hJq hc
    · exact Set.disjoint_left.mp hJExact hJq he'
    · exact Set.disjoint_left.mp hJSphere hJq hs
    · exact Set.disjoint_left.mp hSepAE hAq hE
  obtain ⟨AJ, hAJ_in, hAJ_out, hAJ_sub, hAJ_open⟩ :=
    cdx25B2_join_annuli A J hVAJ_open hAJ hSepAJ hVAJ_seam
  have hAJ_room : AJ.F '' cdx25B_annulus ⊆ Room := hAJ_sub.trans
    (union_subset (union_subset (subset_union_left.trans hRoomSub) inter_subset_left)
      ((subset_union_left.trans subset_union_right).trans hRoomSub))
  have hAJ_sepE : Disjoint (AJ.F '' cdx25B_openAnnulus) Eimg :=
    (Disjoint.union_left (Disjoint.union_left hSepAE
      (hVAJ_clear.mono_right subset_union_right)) hSepJE).mono_left hAJ_open
  have hAJ_car : Disjoint (AJ.F '' cdx25B_annulus) Zcar :=
    (Disjoint.union_left (Disjoint.union_left hACar
      (hVAJ_clear.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))) hJCar).mono_left hAJ_sub
  have hAJ_exact : Disjoint (AJ.F '' cdx25B_annulus) (Kobs ∪ Zexact) :=
    (Disjoint.union_left (Disjoint.union_left hAExact
      (hVAJ_clear.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)))) hJExact).mono_left hAJ_sub
  have hAJ_sphere : Disjoint (AJ.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
    (Disjoint.union_left (Disjoint.union_left hASphere
      (hVAJ_clear.mono_right ((Set.image_subset_range _ _).trans (subset_union_right.trans subset_union_left))))
      (hJSphere.mono_right (Set.image_subset_range _ _))).mono_left hAJ_sub
  -- Step 2: Join `AJ` and `E` in `V_JE := Room \ (Z ∪ Srange)`.
  let V_JE := Room ∩ (Z ∪ Srange)ᶜ
  have hVJE_open : IsOpen V_JE := hRoom.inter (hZ.union hSrange).isOpen_compl
  have hVJE_clear : Disjoint V_JE (Z ∪ Srange) := Set.disjoint_left.mpr fun _ hv => hv.2
  have hVJE_seam : ∀ q : attachingRegion, E.F (handleToEuc4 q.1) ∈ V_JE := fun q => by
    have hEq : E.F (handleToEuc4 q.1) ∈ Eimg := ⟨_, swRootWire_att_mem_annulus q, rfl⟩
    refine ⟨hRoomSub (Or.inr (Or.inr hEq)), ?_⟩
    rintro ((hc | he') | hs)
    · exact Set.disjoint_left.mp hEOpen ⟨_, swRootWire_att_mem_openAnnulus q, rfl⟩ hc
    · exact Set.disjoint_left.mp hEExact hEq he'
    · exact Set.disjoint_left.mp hESphere hEq hs
  obtain ⟨C, hCin, hCout, hCSub, hCOpen⟩ :=
    cdx25B2_join_annuli AJ E hVJE_open (fun q => (hAJ_out q).trans (hJE q)) hAJ_sepE hVJE_seam
  have hCW : C.F '' cdx25B_annulus ⊆ Room := hCSub.trans
    (union_subset (union_subset hAJ_room inter_subset_left)
      ((subset_union_right.trans subset_union_right).trans hRoomSub))
  have hCCar : Disjoint (C.F '' cdx25B_openAnnulus) Zcar :=
    (Disjoint.union_left (Disjoint.union_left hAJ_car
      (hVJE_clear.mono_right (subset_union_left.trans subset_union_left))) hEOpen).mono_left hCOpen
  have hCExact : Disjoint (C.F '' cdx25B_annulus) (Kobs ∪ Zexact) :=
    (Disjoint.union_left (Disjoint.union_left hAJ_exact
      (hVJE_clear.mono_right (subset_union_right.trans subset_union_left))) hEExact).mono_left hCSub
  have hCSphere : Disjoint (C.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
    (Disjoint.union_left (Disjoint.union_left hAJ_sphere
      (hVJE_clear.mono_right ((Set.image_subset_range _ _).trans subset_union_right)))
      (hESphere.mono_right (Set.image_subset_range _ _))).mono_left hCSub
  let V_cap := Room ∩ Zᶜ
  have hVcap : IsOpen V_cap := hRoom.inter hZ.isOpen_compl
  have hVcapClear : Disjoint V_cap Z := Set.disjoint_left.mpr fun _ hv => hv.2
  have hCapSeam : Set.range (s31cFramedDiskBoundaryFlip Sph.b_punc flipW).map ⊆ V_cap := by
    rintro _ ⟨q, rfl⟩
    rw [← hAIn q]
    have hAq : A.F (handleToEuc4 q.1) ∈ A.F '' cdx25B_annulus := ⟨_, swRootWire_att_mem_annulus q, rfl⟩
    exact ⟨hRoomSub (Or.inl hAq), fun h => h.elim
      (Set.disjoint_left.mp hACar hAq) (Set.disjoint_left.mp hAExact hAq)⟩
  let A' : Cdx25BWideAnnulusData B x j (s31c_smoothCap_flipNormal Sph.D_sph flipW) := {
    U := C.U
    F := C.F
    hU_open := C.hU
    hAnn_sub := C.hSub
    hF_cd := C.hcd
    hF_bij := C.hbij
    hF_inj := C.hinj
    hIn := fun q => (hCin q).trans ((hAJ_in q).trans (hAIn q))
    hOut := fun q => (hCout q).trans (hOut q)
    hDisj_sphere := by rw [s31c_smoothCap_flipNormal_open_eq]; exact hCSphere.symm
    V := V_cap
    hV_open := hVcap
    hV_seam := hCapSeam
    hAnn_K := (hCExact.mono_right subset_union_left).union_left
      (hVcapClear.mono_right (subset_union_left.trans subset_union_right))
    hOpen_clear := hCCar.union_left (hVcapClear.mono_right subset_union_left)
    hAnn_exact := (hCExact.mono_right subset_union_right).union_left
      (hVcapClear.mono_right (subset_union_right.trans subset_union_right))
    merTube := Room
    hAnn_mer := union_subset hCW inter_subset_left
    hMer_small := hRoomSmall
  }
  exact cdx25B2_wide_coreEntry_of_flipped_annulus B x j Sph flipW A'

/-- **4-Annulus (`A + J₁ + J₂ + E`) Core-Entry Assembler (`swRootWire_wide_coreEntry_of_four_annuli`)**:
Matches `CdxAstra25_PositiveProtectedSeam4D` (`A, J₁ = J_seam`) + torus connector `J₂` + `E`,
all at `stage4TwoRoundEta_v4` (`A` at `cdx25B_directIncomingRadius`), directly outputting literal
`CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j)`! -/
theorem swRootWire_wide_coreEntry_of_four_annuli
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (flipW : Bool) (A J₁ J₂ E : Cdx25B2RegularAnnulus M)
    (hAIn : ∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
      (s31cFramedDiskBoundaryFlip Sph.b_punc flipW).map q)
    (hAJ₁ : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = J₁.F (handleToEuc4 q.1))
    (hJ₁J₂ : ∀ q : attachingRegion,
      J₁.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = J₂.F (handleToEuc4 q.1))
    (hJ₂E : ∀ q : attachingRegion,
      J₂.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E.F (handleToEuc4 q.1))
    (hOut : ∀ q : attachingRegion,
      E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((B.branch x).bB j).map q)
    (hSepAJ₁ : Disjoint (A.F '' cdx25B_openAnnulus) (J₁.F '' cdx25B_annulus))
    (hSepAJ₂ : Disjoint (A.F '' cdx25B_annulus) (J₂.F '' cdx25B_annulus))
    (hSepAE : Disjoint (A.F '' cdx25B_annulus) (E.F '' cdx25B_annulus))
    (hSepJ₁J₂ : Disjoint (J₁.F '' cdx25B_openAnnulus) (J₂.F '' cdx25B_annulus))
    (hSepJ₁E : Disjoint (J₁.F '' cdx25B_annulus) (E.F '' cdx25B_annulus))
    (hSepJ₂E : Disjoint (J₂.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus))
    (hACar : Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x))
    (hJ₁Car : Disjoint (J₁.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x))
    (hJ₂Car : Disjoint (J₂.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x))
    (hEOpen : Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x))
    (hAExact : Disjoint (A.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hJ₁Exact : Disjoint (J₁.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hJ₂Exact : Disjoint (J₂.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hEExact : Disjoint (E.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hASphere : Disjoint (A.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
    (hJ₁Sphere : Disjoint (J₁.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hJ₂Sphere : Disjoint (J₂.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hESphere : Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hASmall : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus))
    (hJ₁Small : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (J₁.F '' cdx25B_annulus))
    (hJ₂Small : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (J₂.F '' cdx25B_annulus))
    (hESmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus)) :
    CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j) := by
  have hJ12_sm : HasControlDiameter r (swRootWire_merRadius64 η_fill)
      (J₁.F '' cdx25B_annulus ∪ J₂.F '' cdx25B_annulus) :=
    swRootWire_two_native_le_merRadius64 η_fill hJ₁Small hJ₂Small (swRootWire_annulus_meet J₁ J₂ hJ₁J₂)
  obtain ⟨RoomJ, hRoomJ_open, hRoomJ_sub, hRoomJ_sm⟩ :=
    s2b_exists_open_nhd_controlDiam P.continuous_r
      ((cdx25B_regular_annulus_compact J₁).union (cdx25B_regular_annulus_compact J₂)) hJ12_sm
  let Zcar := cdxUltra25_directChildCarrierObs B x
  let Zexact := ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Kobs := stage3WhitneyObstacle P Qv.Q.S.F'
  let Srange := Set.range Sph.D_sph.disc.framing
  let Z := Zcar ∪ (Kobs ∪ Zexact)
  have hZ : IsClosed Z :=
    (cdxUltra25_directChildCarrierObs_isClosed B x).union
      (Qv.Q.S.isClosed_obstacleW.union (swRootWire_exactDualCore_isClosed (sep := sep)))
  have hSrange : IsClosed Srange := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  have hAcl : IsClosed (A.F '' cdx25B_annulus) := (cdx25B_regular_annulus_compact A).isClosed
  have hEcl : IsClosed (E.F '' cdx25B_annulus) := (cdx25B_regular_annulus_compact E).isClosed
  let V_mid := RoomJ ∩ (((Z ∪ Srange) ∪ A.F '' cdx25B_annulus) ∪ E.F '' cdx25B_annulus)ᶜ
  have hVmid_open : IsOpen V_mid :=
    hRoomJ_open.inter (((hZ.union hSrange).union hAcl).union hEcl).isOpen_compl
  have hVmid_clear : Disjoint V_mid (((Z ∪ Srange) ∪ A.F '' cdx25B_annulus) ∪ E.F '' cdx25B_annulus) :=
    Set.disjoint_left.mpr fun _ hv => hv.2
  have hVmid_seam : ∀ q : attachingRegion, J₂.F (handleToEuc4 q.1) ∈ V_mid := fun q => by
    have h2q : J₂.F (handleToEuc4 q.1) ∈ J₂.F '' cdx25B_annulus := ⟨_, swRootWire_att_mem_annulus q, rfl⟩
    have h1q : J₂.F (handleToEuc4 q.1) ∈ J₁.F '' cdx25B_annulus := by
      rw [← hJ₁J₂ q]; exact ⟨_, swRootWire_att32_mem_annulus q, rfl⟩
    refine ⟨hRoomJ_sub (Or.inr h2q), ?_⟩
    rintro ((((hc | he') | hs) | hA) | hE)
    · exact Set.disjoint_left.mp hJ₂Car h2q hc
    · exact Set.disjoint_left.mp hJ₂Exact h2q he'
    · exact Set.disjoint_left.mp hJ₂Sphere h2q hs
    · exact Set.disjoint_left.mp hSepAJ₂ hA h2q
    · exact Set.disjoint_left.mp hSepJ₁E h1q hE
  obtain ⟨J, hJin, hJout, hJsub, hJopen⟩ :=
    cdx25B2_join_annuli J₁ J₂ hVmid_open hJ₁J₂ hSepJ₁J₂ hVmid_seam
  have hJ_room : J.F '' cdx25B_annulus ⊆ RoomJ := hJsub.trans
    (union_subset (union_subset (subset_union_left.trans hRoomJ_sub) inter_subset_left)
      (subset_union_right.trans hRoomJ_sub))
  have hOpenSub : cdx25B_openAnnulus ⊆ cdx25B_annulus := fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩
  exact swRootWire_wide_coreEntry_of_three_annuli B x j Sph flipW A J E
    hAIn
    (fun q => (hAJ₁ q).trans (hJin q).symm)
    (fun q => (hJout q).trans (hJ₂E q))
    hOut
    ((Disjoint.union_right (Disjoint.union_right hSepAJ₁
      ((hVmid_clear.mono_right (subset_union_right.trans subset_union_left)).symm.mono_left
        (Set.image_mono hOpenSub)))
      (hSepAJ₂.mono_left (Set.image_mono hOpenSub))).mono_right hJsub)
    hSepAE
    ((Disjoint.union_left (Disjoint.union_left hSepJ₁E
      (hVmid_clear.mono_right subset_union_right)) hSepJ₂E).mono_left hJopen)
    hACar
    ((Disjoint.union_left (Disjoint.union_left hJ₁Car
      (hVmid_clear.mono_right (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left))))) hJ₂Car).mono_left hJsub)
    hEOpen
    hAExact
    ((Disjoint.union_left (Disjoint.union_left hJ₁Exact
      (hVmid_clear.mono_right (subset_union_right.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left))))) hJ₂Exact).mono_left hJsub)
    hEExact
    hASphere
    ((Disjoint.union_left (Disjoint.union_left hJ₁Sphere
      (hVmid_clear.mono_right (subset_union_right.trans
        (subset_union_left.trans subset_union_left)))) hJ₂Sphere).mono_left hJsub)
    hESphere
    hASmall
    (hRoomJ_sm.mono hJ_room)
    hESmall

end Slot3CoreEntryAdapters

section Slot3Transport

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
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Exact index transport across `D.f x : Fin (D.Body.branch x).genus ≃ Fin (D.B.branch x).g`:
converts a `Cdx25p1SelectedBodyPuncIdx D`-indexed `ChildB` family (as used by `Cdx25P1_51` / `Cdx25B_95`)
directly into the `∀ x (j : Fin (D.B.branch x).g)` quantifier of root Slot 3 `V0D04JointCaseAR2BV3AndChildB`! -/
theorem swRootWire_all_wideCoreEntry_of_selectedBodyPuncIdx
    (D : CdxUltra25SelectedWideBodyData Sel)
    (hAll : ∀ i : Cdx25p1SelectedBodyPuncIdx D,
      CdxUltra25WideCoreEntryCap D.B i.1 ((D.B.branch i.1).bB (D.f i.1 i.2))) :
    ∀ x (j : Fin (D.B.branch x).g),
      CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j) := by
  intro x j
  have h := hAll ⟨x, (D.f x).symm j⟩
  simpa only [Equiv.apply_symm_apply] using h

private lemma swRootWire_s31cFlipAtt_true (q : attachingRegion) :
    s31cFlipAtt true q = q := by
  ext
  · rfl
  · rename_i i
    fin_cases i <;> simp [s31cFlipAtt, s31cFlipHandle, tgReflY2D]

/-- **One-Stop Slot 3 (`V0D04JointCaseAR2BV3AndChildB`) Middle-Connector Reduction on `ChildALead_03`**:
Fixes ONE `(D, SpecV3, CA)` via unconditionally compiled `ChildALead_03` and ONE `(Sph, A, d, E)`
per puncture via `Cdx25B_95` OUTSIDE `∀ x j`, reducing exact root Slot 3
`V0D04JointCaseAR2BV3AndChildB` to supplying ONE middle connector `J : Cdx25B2RegularAnnulus M`
bridging `A(3/2)` to `E(1)`! -/
theorem swRootWire_v15_slot3_joint_of_middle_connector_on_childALead03
    (hMid : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (_hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
      (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Cdx25p1CorridorGenericFamily sep)
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∀ (D : CdxUltra25SelectedWideBodyData Sel)
            (CA : Extra05ESub25ChildAData D.Body)
            (i : Cdx25p1SelectedBodyPuncIdx D)
            (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
              (⋃ y, (D.B.branch y).bodyEnv) (cdx25p1_selectedPartnerTorus D i).1)
            (A : Cdx25B2RegularAnnulus M) (d : ℝ) (E : Cdx25B2RegularAnnulus M),
            Cdx25BActualBudgetedSeamReady D.B i.1 (D.f i.1 i.2) 1 Sph A →
            Cdx25BWideExitReady D.B i.1 (D.f i.1 i.2) Sph d →
            E.F = cdx25p1_nativeExit D i d →
            Disjoint (E.F '' cdx25B_annulus) (cdx25p1_actualChildAFullUnion D CA) →
            Disjoint (E.F '' cdx25B_annulus) (A.F '' cdx25B_annulus) →
            ∃ J : Cdx25B2RegularAnnulus M,
              (∀ q : attachingRegion,
                A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = J.F (handleToEuc4 q.1)) ∧
              (∀ q : attachingRegion,
                J.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E.F (handleToEuc4 q.1)) ∧
              Disjoint (A.F '' cdx25B_openAnnulus) (J.F '' cdx25B_annulus) ∧
              Disjoint (J.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) ∧
              Disjoint (J.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B i.1) ∧
              Disjoint (J.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
                ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
              Disjoint (J.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
              HasControlDiameter r (swRootWire_merRadius64 η_fill) (J.F '' cdx25B_annulus)) :
    V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel hCaseA
  obtain ⟨D, ⟨Spec⟩, ⟨CA⟩⟩ := childALead_03_exists_selectedWide_caseA_body_and_childA
    Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA
  refine ⟨G, Sel, D, ⟨Spec⟩, swRootWire_all_wideCoreEntry_of_selectedBodyPuncIdx D fun i => ?_⟩
  obtain ⟨Sph, A, d, E, hReadyA, hReadyE, hEeq, _hEIn, hEOut, hEChildA, hEA⟩ :=
    cdx25B_Aprotected_budgeted_endpoints_at D CA hFull probe hClear.1 i one_pos
  obtain ⟨J, hAJ, hJE, hSepAJ, hSepJE, hJCar, hJExact, hJSphere, hJSmall⟩ :=
    hMid η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA
      D CA i Sph A d E hReadyA hReadyE hEeq hEChildA hEA
  rcases hReadyA with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hAIn, _, _, _, _, hACar, hAExact, hASphere, hASmall⟩
  rcases hReadyE with ⟨_, _, hEOpen, hEExact, hESphere, hESmall⟩
  have hEeq' : E.F =
      cdxUltra25_widePlanTEnd D.W.old ⟨i.1, (D.B.branch i.1).puncEquiv (D.f i.1 i.2)⟩
        (D.GN.glued ⟨i.1, (D.B.branch i.1).puncEquiv (D.f i.1 i.2)⟩).sgnV1 ∘
        cdxUltra25_meridianExitAnnulusModel d := hEeq
  rw [← hEeq'] at hEOpen hEExact hESphere hESmall
  exact swRootWire_wide_coreEntry_of_three_annuli D.B i.1 (D.f i.1 i.2) Sph true A J E
    (fun q => by simpa only [s31cFramedDiskBoundaryFlip, swRootWire_s31cFlipAtt_true] using hAIn q)
    hAJ hJE
    (fun q => (hEOut q).trans (congrArg (fun b => b.map q) (D.hSelected i.1 i.2).2.1))
    hSepAJ hEA.symm hSepJE hACar hJCar hEOpen hAExact hJExact hEExact hASphere hJSphere hESphere
    hASmall hJSmall hESmall

end Slot3Transport

#print axioms SwRootWireSub25ClosedLoc
#print axioms SwRootWireSub25ClosedLocAngularReserve
#print axioms SwRootWireSub25ClosedLocHalfwayAngularReserve
#print axioms SwRootWireSub24MonotoneAngularSupply
#print axioms swRootWire_sub25ClosedLoc_of_v3
#print axioms swRootWire_sub25ClosedLoc_of_v15_slots23
#print axioms swRootWire_sub25ClosedLocAngularReserve_of_closedLoc
#print axioms swRootWire_hP1A_v3_of_sub24ClosedLoc_and_sub25AngularReserve
#print axioms swRootWire_hP1A_v3_of_sub24Narrow_and_sub25AngularReserve
#print axioms swRootWire_hP1A_v3_of_monotoneAngularSupply_and_halfwaySub25
#print axioms swRootWire_hP1A_v3_of_monotoneAngularSupply_and_sub25
#print axioms swRootWire_hP1A_v3_of_monotoneAngularSupply_and_v15_slots23
#print axioms swRootWire_hP1A_v3_of_closedLocRestoreChoice_caseA_and_v15Joint
#print axioms swRootWire_joined_three_meridian_room
#print axioms swRootWire_joined_four_meridian_room
#print axioms swRootWire_wide_coreEntry_of_three_annuli
#print axioms swRootWire_wide_coreEntry_of_four_annuli
#print axioms swRootWire_all_wideCoreEntry_of_selectedBodyPuncIdx
#print axioms swRootWire_v15_slot3_joint_of_middle_connector_on_childALead03

end Poincare4DModern.Core
