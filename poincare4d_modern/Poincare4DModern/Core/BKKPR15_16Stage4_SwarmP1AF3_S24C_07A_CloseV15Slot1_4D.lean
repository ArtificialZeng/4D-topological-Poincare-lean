import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7B_MonotoneCompactGuardSep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_01A_Slot1Audit4D

/-!
# Frontier #3 `Sub2.4` — Module 07A: Unconditional `Frontier_Swarm_V15` Slot-1 Closure (`k = 1 → 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_07A_CloseV15Slot1_4D`)

Discharges the exact `Frontier_Swarm_V15` / `GPT35` Slot-1 existential closure predicate
**`Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred`** unconditionally from the
compiled `S24C_06C7A` + `S24C_06C7B` monotone compact-guard Pass 0+1+2A+2B engine, with
ZERO frozen-file edits:

1. **`s24c_07a_slot1_existential_closure`**:
   `Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred` (unconditional `k = 0`,
   producing `(S1, V0Stage1ClearV3_ClosedLoc ε Z_core S1, Nonempty Extra05Round1SeparatedCapsV2)`
   for ANY prescribed `(oc, probe, ε)`!).
2. **`s24c_07a_hP1A_v3_of_v15_slots23`**:
   `V0D03StageAwareCaseAChoice_ClosedLoc → V0D04JointCaseAR2BV3AndChildB → Poincare4DModern.Core.hP1A_v3`!
   Closes Slot 1 directly into untouched frozen `Poincare4DModern.Core.hP1A_v3`, leaving ONLY
   V15's two `Sub2.5` slots (`V0D03StageAwareCaseAChoice_ClosedLoc` + `V0D04JointCaseAR2BV3AndChildB`).
3. **`s24c_07a_hP1A_v3_of_sub25V3`**:
   `V0Sub2_5_Stage2GropeResolution_V3 → Poincare4DModern.Core.hP1A_v3`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section CloseV15Slot1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma s24c_07a_stage1ClearV3_closedLoc_mono_eps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε' ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hle : ∀ i, ε' i ≤ ε i)
    (h : V0Stage1ClearV3_ClosedLoc ε' Z_extra S1) :
    V0Stage1ClearV3_ClosedLoc ε Z_extra S1 :=
  ⟨⟨⟨fun x =>
      let hx := h.1.1.1 x
      ⟨hx.1, hx.2.1, hx.2.2.1,
        lt_of_lt_of_le hx.2.2.2.1 (hle _),
        lt_of_lt_of_le hx.2.2.2.2 (hle _)⟩,
      h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- **Unconditional V15 Slot-1 Closure (`s24c_07a_slot1_existential_closure`)**:
Discharges `Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred` with ZERO remaining
hypotheses (`k = 0`)! -/
theorem s24c_07a_slot1_existential_closure :
    Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx oc probe ε hε hεA
  classical
  have hFull := hEx.toFull
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε_eff : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i => min (ε i) (ε₀ i)
  have hε_eff_pos : ∀ i, 0 < ε_eff i := fun i => lt_min (hε i).1 (hε₀ i).1
  have hε_eff_le : ∀ i, ε_eff i ≤ ε i := fun i => min_le_left _ _
  have hε_eff_le0 : ∀ i, ε_eff i ≤ ε₀ i := fun i => min_le_right _ _
  have hε_eff : ∀ i, 0 < ε_eff i ∧ ε_eff i ≤ 1 / 4 := fun i =>
    ⟨hε_eff_pos i, (hε_eff_le i).trans (hε i).2⟩
  have hε_eff_A : ∀ l, ε_eff ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    (hε_eff_le _).trans (hεA l)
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
  obtain ⟨S1, hClearCL', hBuildSep⟩ :=
    s24c_06c7b_exists_monotone_S1_and_exact_sep η_fill Qv hLift hEx oc probe sph₀
      ε_eff hε_eff_pos Z_core hZcore_cl hZcore_whit hZcore_col
      (Set.subset_union_left.trans Set.subset_union_left)
      (Set.subset_union_right.trans Set.subset_union_left)
      Set.subset_union_right
  have hClearCar : P1AStage4Stage1Clear ε_eff oc.toF3S2.clean.carrierUnion S1 :=
    (v0Stage1ClearV3_mono_Z (Set.subset_union_left.trans Set.subset_union_left) hClearCL'.1).1
  let F := extra05E_combinedCapFamily hε_eff S1
    (fun x => ⟨(hClearCar.1 x).2.2.2.1, (hClearCar.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx, label := F.label, sgn := F.sgn, offset := F.offset, width := F.width
    offset_le := F.offset_le, width_pos := F.width_pos, width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_eff_le0 (F.label a))
    finite_fiber := F.finite_fiber }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε_eff hε_eff_A S1
    hClearCar pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClearCar C0
  exact ⟨S1, s24c_07a_stage1ClearV3_closedLoc_mono_eps hε_eff_le hClearCL',
    hBuildSep hZsl_cl hZsl_disj C0 B⟩

/-- **2-Slot `Frontier_Swarm_V15` Closure into Untouched Frozen `hP1A_v3`**
(`Sub2.4` Slot 1 unconditionally closed at `k = 0`, leaving ONLY V15 Slots 2 & 3)! -/
theorem s24c_07a_hP1A_v3_of_v15_slots23
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_existential_sub24_and_v15_sub25
    sub24Prot_exists_v5_and_extraBodyDisc
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hEx => hEx.toFull)
    s24c_07a_slot1_existential_closure hCaseA hJoint

/-- **1-Leaf `Sub2.5` Closure into Untouched Frozen `hP1A_v3`** via `s24c_07a_slot1_existential_closure`! -/
theorem s24c_07a_hP1A_v3_of_sub25V3
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_existential_sub24_and_sub25
    sub24Prot_exists_v5_and_extraBodyDisc
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hEx => hEx.toFull)
    s24c_07a_slot1_existential_closure h25

end CloseV15Slot1

#print axioms s24c_07a_slot1_existential_closure
#print axioms s24c_07a_hP1A_v3_of_v15_slots23
#print axioms s24c_07a_hP1A_v3_of_sub25V3

end Poincare4DModern.Core
