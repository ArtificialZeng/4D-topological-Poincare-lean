import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_InitialNoHitClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_01_SwarmToAstraV3BBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The actual empty-puncture case of the controlled V3B supply. This
does not assume a replacement Stage-2 handoff. The already constructed
V3 witness in the empty case carries the four V3B fields on the same
handoff, so only inputs on which the selected puncture index is inhabited
require a new geometric construction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section FixedInput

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

/-- Reuse the exact V3 handoff as a V3B handoff, without altering its
body maps, child maps, or round-one witness. -/
theorem cdxSolUltra_controlledInvariant_of_actualV3
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV3 η_fill Qv hLift S1 S2) :
    CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2 := by
  refine ⟨⟨W.toV2⟩, ?_⟩
  rintro ⟨l, j | j⟩
  · apply swV3BGlue_stagePaths_of_v3 (S2.GA l j).stage
    rw [← SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    exact (W.openBody_clear_v6KbB l j).1
  · apply swV3BGlue_stagePaths_of_v3 (S2.GB l j).stage
    rw [← SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    exact (W.openBody_clear_v6KbB l j).2

/-- At a fixed original G and Sel with no selected punctures, produce
an actual controlled handoff, including the local-fill branches. -/
theorem cdxSolUltra_controlledInvariant_of_emptySelection
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) (hEmpty : IsEmpty (S2BPuncIdx Sel)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2 := by
  have he : ∀ x, Sel.P x = ∅ := by
    intro x
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact hEmpty.false ⟨x, ⟨u, hu⟩⟩
  have hClr := (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1
  obtain ⟨S2, ⟨W⟩⟩ := cdxUltra25_round1_of_no_punctures hFull probe hClr.1 Sel he hClr.2.1
  exact ⟨S2, cdxSolUltra_controlledInvariant_of_actualV3 W⟩

/-- The initial joint-core-injective regime needs no further generic
or puncture hypothesis. -/
theorem cdxSolUltra_controlledInvariant_of_initial_joint_inj
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (hInj : Function.Injective (fun p :
      SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
      (extra05E_sub25_initCap sep p.1).disc.core p.2)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2 := by
  have hClr := (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1
  obtain ⟨S2, ⟨W⟩⟩ := cdxUltra25_round1_of_initial_joint_inj hFull probe hClr hInj
  exact ⟨S2, cdxSolUltra_controlledInvariant_of_actualV3 W⟩

/-- In particular there is no Stage-2 controlled-supply obligation at
any legal input lacking parallel branches, regardless of its local-fill
genus. -/
theorem cdxSolUltra_controlledInvariant_of_noParallel
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (hNoPar : IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2 :=
  cdxSolUltra_controlledInvariant_of_initial_joint_inj (sep := sep) hFull probe hClear
    (fun a _ _ => (hNoPar.false a.1).elim)

end FixedInput

/-- Restriction to actually inhabited selected crossing families, with
all fixed original input data retained. This is an exact remaining
proposition, not a proof of its inhabitance. -/
def CdxSolUltraNonemptySelectionSupply : Prop :=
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
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        SwM1DonorSepExtra sep →
        ∀ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          Nonempty (S2BPuncIdx Sel) →
          ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
            CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2

/-- Exact case split: the compiled generic-family selection theorem
and the actual empty-selection constructor dispose of every remaining
input other than the inhabited-selection producer. -/
theorem cdxSolUltra_enriched_supply_iff_nonemptySelection :
    SwRootWireEnrichedV3BControlledSupply ↔ CdxSolUltraNonemptySelectionSupply := by
  constructor
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra G Sel hNE
    exact h η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra
    obtain ⟨G, ⟨Sel⟩⟩ := s2b_step1_generic_and_selection Qv hLift hFull oc S1 sep
    by_cases hNE : Nonempty (S2BPuncIdx Sel)
    · exact h η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra G Sel hNE
    · exact cdxSolUltra_controlledInvariant_of_emptySelection hFull probe hClear Sel
        ⟨fun p => hNE ⟨p⟩⟩

theorem cdxSolUltra_hP1A_v3_of_nonemptySelectionSupply (h : CdxSolUltraNonemptySelectionSupply) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_enriched_v3b_supply (cdxSolUltra_enriched_supply_iff_nonemptySelection.mpr h)

#print axioms cdxSolUltra_controlledInvariant_of_actualV3
#print axioms cdxSolUltra_controlledInvariant_of_emptySelection
#print axioms cdxSolUltra_controlledInvariant_of_initial_joint_inj
#print axioms cdxSolUltra_controlledInvariant_of_noParallel
#print axioms cdxSolUltra_enriched_supply_iff_nonemptySelection
#print axioms cdxSolUltra_hP1A_v3_of_nonemptySelectionSupply

end Poincare4DModern.Core
