import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05B2_StepFAndMove4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_05B1C_Round1PairedPushOffStab4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 05B3: Unconditional Closure of `Sub24Piece2_PushOffAndMove` (`k = 2 → k = 1`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_05B3_ClosePiece2_4D`)

Eliminates `Sub24Piece2_PushOffAndMove` **100% unconditionally** by wiring the three compiled
Step-E/F engines end-to-end:
1. **Step E.1** (`Sub24_05A.sub24_pullIn_outerAnnulus_hits` + `Sub24_05B2.sub24_innerHits_to_s24c`):
   simultaneous global outer-annulus pull-in `SD → D : S24CInnerHitsFinWhitneyFamily`,
2. **Step E.2** (`S24C_05B1C.s24c_stepE2_paired_pushOff_baseCaps`):
   countable `Nat.rec` paired filled Fig. 15.9 push-off `D → E2 : S24CStepE2PushedBaseCaps`,
3. **Step F** (`Sub24_05B2.sub24_stepF_move_and_package`):
   sequential `03C3B` parallel-subcap Whitney moves `E2 → Extra05Round1SeparatedCapsV2`,

exporting:
- **`sub24_piece2_pushOffAndMove_uncond : Sub24Piece2_PushOffAndMove`**, and
- **`sub24_of_stepCOracle : Sub24Piece1_StepCOracle → P1AExtraSub2_4_Round1CapSeparation_V2`**
  (reducing Frontier #3 `Sub2.4` from **`k = 2` to `k = 1`**!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical

section ClosePiece2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact field-for-field coercer from `S24C_05B1B.S24CStepE2PushedBaseCapsGen` into
`Sub24_05B2.Sub24StepE2PushedBaseCapsGen`. -/
def sub24_s24cStepE2_to_sub24
    {η η_cap η_pre2 η_slab η_r1W η_r1Whit : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab}
    {B : S24CStepBRawCollarsGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0}
    {D : S24CInnerHitsFinWhitneyFamilyGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0 B (s24cParTorusShellUnion Qv)}
    (E2 : S24CStepE2PushedBaseCapsGen η_cap η_pre2 η_slab η_r1W η_r1Whit Qv hLift outCaps S1 Z_slab C0 B D) :
    Sub24StepE2PushedBaseCapsGen η_cap η_pre2 η_slab η_r1W η_r1Whit Qv hLift outCaps S1 Z_slab C0 B D where
  δ_s := E2.δ_s
  hδs_pos := E2.hδs_pos
  hδs_str := E2.hδs_str
  hδs_rtop := E2.hδs_rtop
  hδs_rho := E2.hδs_rho
  hF_clr := E2.hF_clr
  hG_clr_ne := E2.hG_clr_ne
  hG_clr_self := E2.hG_clr_self
  M_1 := E2.M_1
  hM1_collar := E2.hM1_collar
  hM1_small := E2.hM1_small
  hM1_lf := E2.hM1_lf
  hM1_keep := E2.hM1_keep
  hM1_mov := E2.hM1_mov
  hM1_clr := E2.hM1_clr
  hM1_hit_inner := E2.hM1_hit_inner
  hM1_hit_transv := E2.hM1_hit_transv
  Z_fill_sep := E2.Z_fill_sep
  hZfill_closed := E2.hZfill_closed
  hZfill_disj := E2.hZfill_disj
  hM1_pair := E2.hM1_pair

private lemma sub24_05b3_stage1Clear_mono
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {A B : Set M} (hAB : A ⊆ B)
    (hB : P1AStage4Stage1Clear ε B S1) :
    P1AStage4Stage1Clear ε A S1 := by
  refine ⟨hB.1, hB.2.1, hB.2.2.1, fun l j => ?_, fun k => (hB.2.2.2.2.1 k).mono_right hAB, hB.2.2.2.2.2⟩
  have h := hB.2.2.2.1 l j
  revert h
  generalize S1.kind l j = kd
  intro h
  cases kd with
  | localFill =>
    exact ⟨h.1.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hAB)),
           h.2.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hAB))⟩
  | parallelTorus =>
    rcases h with ⟨K_n, hKc, hsub, hdisj⟩
    exact ⟨K_n, hKc, hsub,
      hdisj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hAB))⟩

/-- **UNCONDITIONAL CLOSURE OF `Sub24Piece2_PushOffAndMove`**:
Wires Step E.1 (`Sub24_05A`), Step E.2 (`S24C_05B1C`), and Step F (`Sub24_05B2`) unconditionally! -/
theorem sub24_piece2_pushOffAndMove_uncond : Sub24Piece2_PushOffAndMove := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε _hε _hεA S1 hClear
    Z_slab hZsl_cl hZsl_disj C0 B SD
  have hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1 :=
    sub24_05b3_stage1Clear_mono hCar_sub hClear
  -- Step E.1 (`Sub24_05A`): simultaneous global outer-annulus pull-in `SD → D_sub24 → D`:
  obtain ⟨D_sub24⟩ := sub24_pullIn_outerAnnulus_hits Qv hLift hFull outCaps S1 hClear_car C0 B
    (s24cParTorusShellUnion_isClosed Qv hFull.cornerChart_lf) Set.Subset.rfl SD
  let D := sub24_innerHits_to_s24c D_sub24
  -- Step E.2 (`S24C_05B1C`): paired filled Fig. 15.9 push-off `M_0 → M_1`:
  obtain ⟨E2_s24c⟩ := s24c_stepE2_paired_pushOff_baseCaps Qv hLift hFull outCaps S1 Z_slab
    hZsl_cl hZsl_disj C0 B D
  -- Step F (`Sub24_05B2`): sequential `03C3B` parallel-subcap Whitney moves & V2 packaging:
  exact sub24_stepF_move_and_package Qv hLift hFull outCaps S1 hClear_car C0 B D
    (sub24_s24cStepE2_to_sub24 E2_s24c)

/-- **Frontier #3 `Sub2.4` Reduced to `k = 1` (`sub24_of_stepCOracle`)**:
Eliminates `Sub24Piece2_PushOffAndMove` unconditionally, leaving ONLY `Sub24Piece1_StepCOracle`! -/
theorem sub24_of_stepCOracle (hP1 : Sub24Piece1_StepCOracle) :
    P1AExtraSub2_4_Round1CapSeparation_V2 :=
  sub24_of_pieces hP1 sub24_piece2_pushOffAndMove_uncond

end ClosePiece2

#print axioms sub24_piece2_pushOffAndMove_uncond
#print axioms sub24_of_stepCOracle

end Poincare4DModern.Core
