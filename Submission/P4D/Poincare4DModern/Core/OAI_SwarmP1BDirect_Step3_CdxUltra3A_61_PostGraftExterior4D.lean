import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_60_PostGraftLifts4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_45_GuardedDirectEndgame4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Independent exterior-only endgame over the actual new towers

The sole P1 geometric callback in this route builds the local exterior
duals on an already grafted and lifted tower family. No additional
surgery or exterior chart transport is assumed.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Local exterior-dual resolver over the actual post-graft packet. The
argument contains the chosen room family and actual Stage-2 lifts. -/
def CdxUltra3APostGraftExteriorReady : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (R : CdxUltra3APostGraftReady C1 S0)
    (h : P181S3PlusHdl (fun k => (R.base k).T6) (fun k => (R.base k).dec)),
    Nonempty (P1BStep3UniDualRoomTMinusPkg
      (R.base h.1).T6 (R.base h.1).dec h.2.1 h.2.2.1
      (R.HR.U_room h) (R.HR.K_avoid_tor h ∪ R.HR.Z_Sraw) ∅)

set_option maxHeartbeats 1800000 in
theorem cdxUltra3A_step1_of_postGraftExterior_and_piece2
    (hExt : CdxUltra3APostGraftExteriorReady)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 _P0
  obtain ⟨R⟩ := cdxUltra3A_postGraftReady hCol S0
  let H := P181S3PlusHdl (fun k => (R.base k).T6) (fun k => (R.base k).dec)
  let TM (h : H) := Classical.choice (hExt ε P OG D H5 C1 hCol S0 R h)
  obtain ⟨P1⟩ := p1bStep3_p181s3_r1_piece1Rich_of_graftedBase_and_TM
    hCol R.P0 R.base R.HR (fun _ => ∅) TM
  exact cdxUltra3A_step1_of_local_rich hCol P1 cdxUltra3A_clearSrawRich_uncond hP2

theorem cdxUltra3A_hP1B_3A_of_postGraftExterior_and_piece2
    (hExt : CdxUltra3APostGraftExteriorReady)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_p181s3_hP1B_3A_of_step1_only
    (cdxUltra3A_step1_of_postGraftExterior_and_piece2 hExt hP2)

theorem cdxUltra3A_hP1B_v3_of_postGraftExterior_and_piece2
    (hExt : CdxUltra3APostGraftExteriorReady)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only
    (cdxUltra3A_step1_of_postGraftExterior_and_piece2 hExt hP2)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_step1_of_postGraftExterior_and_piece2
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_3A_of_postGraftExterior_and_piece2
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_v3_of_postGraftExterior_and_piece2
