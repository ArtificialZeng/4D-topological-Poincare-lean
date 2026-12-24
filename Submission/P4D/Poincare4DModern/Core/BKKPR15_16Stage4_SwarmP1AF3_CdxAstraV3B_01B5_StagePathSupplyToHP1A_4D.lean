import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G5_StagePathsToPass2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The round-one supply consists of the ordinary V2 witness and four
chart-level clearance conditions on every Stage-2 branch. The mixed
Stage-2 pushout produces the required Whitney family on these data. -/

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The same Stage-2 branches carry both the frozen round-one witness and
the local clearance used by the mixed pushout. -/
def CdxAstraV3BControlledInvariant : P1AStage4Round1InvPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2 =>
    Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2) ∧
      ∀ x : CdxAstraV3B.Label S1,
        CdxAstraV3BStagePaths (CdxAstraV3B.grope S2 x).stage (v6StepDKbB Qv)

/-- Obligation on the monotone Stage-1 handoff and separated caps. -/
def CdxAstraV3BControlledSupply : Prop :=
  CdxAstraV3BSupplyFor CdxAstraV3BControlledInvariant

theorem cdxAstraV3B_hP1A_v3_of_controlled_supply
    (supply : CdxAstraV3BControlledSupply) : Poincare4DModern.Core.hP1A_v3 := by
  apply cdxAstraV3B_hP1A_v3_of_pass2_supply
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalfway hSep
  obtain ⟨S2, ⟨W⟩, F⟩ :=
    supply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalfway hSep
  obtain ⟨ownProbe, hS1_own⟩ := hClear.1.2.2.2
  obtain ⟨S', hSph_capBdy⟩ :=
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
      η_fill Qv hLift hFull S1 hClear.1.1.2.1 S2 W
  exact ⟨S2, W, CdxAstraV3B.pass2_of_stagePaths Qv hLift
    hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint ownProbe S1 hS1_own
    hClear.1.1.2.1 hClear.1.1.2.2.1 hClear.1.2.1 S2 W S' hSph_capBdy F⟩

/-- A single geometric supply suffices at the frozen root. -/
theorem cdxAstraV3B_hP1A_v3_of_v3b_supply
    (supply : CdxAstraV3BControlledSupply) : Poincare4DModern.Core.hP1A_v3 :=
  cdxAstraV3B_hP1A_v3_of_controlled_supply supply

#print axioms cdxAstraV3B_hP1A_v3_of_controlled_supply
#print axioms cdxAstraV3B_hP1A_v3_of_v3b_supply

end Poincare4DModern.Core
