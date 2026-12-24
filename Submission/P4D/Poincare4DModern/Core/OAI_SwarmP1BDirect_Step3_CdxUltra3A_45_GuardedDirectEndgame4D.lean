import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_30_GuardedPrecontractData4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_38_GraftReadyLifts4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_39_LocalDirectAssembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_03_SrawThinRoomsAndSlotSplit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The exact Step-1 conclusion does not depend on the supplied Step-0 witness.
Build a fresh guarded witness, then the guard-protected lift packets.
This removes the arbitrary raw-sphere/parent-disk collision from the
remaining genuine graft and exterior-environment construction.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Remaining geometry, only on the already constructed guarded lift
packets, rather than arbitrary unguarded Step-0 inputs. -/
def CdxUltra3AGraftEnvOfReady : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (L : CdxUltra3AGraftReadyLifts P0),
    ∃ (base : ∀ k, CdxS1GraftedBase L.Q.P0_thin k),
      Nonempty (∀ h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec),
        P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1
          (L.Q.R.U_room (p181s3_s1_03_toOrigHdl base h) \ cdxUltra3A_Zraw L.Q.P0_thin))

theorem cdxUltra3A_step1_of_ready_graft_env_and_piece2
    (hEnv : CdxUltra3AGraftEnvOfReady)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 _P0
  obtain ⟨P0,hParent⟩ := cdxUltra3A_fresh_guarded_precontractData C1 hCol S0
  obtain ⟨L⟩ := cdxUltra3A_graftReadyLifts hCol P0 hParent
  obtain ⟨base,⟨env⟩⟩ := hEnv ε P OG D H5 C1 hCol S0 P0 L
  let eH := p181s3_s1_03_toOrigHdl base
  have heH_inj : Function.Injective eH := p181s3_s1_03_toOrigHdl_injective base
  let W (h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec)) : Set M :=
    L.Q.R.U_room (eH h) \ cdxUltra3A_Zraw L.Q.P0_thin
  obtain ⟨P1⟩ := p1bStep3_p181s3_s1_03_piece1Rich_of_graftedBase_and_envs hCol P0 L.Q.P0_thin
    L.Q.hC L.Q.hM L.Q.hU base W
    (fun h => (L.Q.R.hRoom_open (eH h)).sdiff L.Q.H.hZ_cl)
    (fun h => sdiff_subset.trans (subset_closure.trans (L.Q.R.hRoom_sub (eH h))))
    (fun _ _ hne => (L.Q.R.hRoom_pw (heH_inj.ne hne)).mono
      (sdiff_subset.trans subset_closure) (sdiff_subset.trans subset_closure))
    (fun _ l j => disjoint_left.mpr fun _ hx hs => hx.2 (mem_iUnion.mpr ⟨⟨l,j⟩,hs⟩))
    (fun h l t => by
      have he : range ((base l).cap7_pos t).disc.disc.core =
          cdxUltra3A_capCore S0 ⟨l,(base l).ePlusTerm t⟩ := by
        ext y; simp [cdxUltra3A_capCore, (base l).hcap7_pos_core]
      rw [he]
      exact (L.Q.R.hRoom_cap (eH h) ⟨l,(base l).ePlusTerm t⟩).mono_left
        (sdiff_subset.trans subset_closure))
    (fun h j hn => by
      rw [(base j.1).hPlus_h2_img_eq j.2.1 j.2.2.1 j.2.2.2]
      exact (L.Q.R.hRoom_other (eH h) (eH j) (heH_inj.ne hn)).mono_left
        (sdiff_subset.trans subset_closure))
    env
  exact cdxUltra3A_step1_of_local_rich hCol P1 cdxUltra3A_clearSrawRich_uncond hP2

theorem cdxUltra3A_hP1B_3A_of_ready_graft_env_and_piece2
    (hEnv : CdxUltra3AGraftEnvOfReady) (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_p181s3_hP1B_3A_of_step1_only
    (cdxUltra3A_step1_of_ready_graft_env_and_piece2 hEnv hP2)

theorem cdxUltra3A_hP1B_v3_of_ready_graft_env_and_piece2
    (hEnv : CdxUltra3AGraftEnvOfReady) (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only
    (cdxUltra3A_step1_of_ready_graft_env_and_piece2 hEnv hP2)

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_step1_of_ready_graft_env_and_piece2
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_3A_of_ready_graft_env_and_piece2
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_v3_of_ready_graft_env_and_piece2
