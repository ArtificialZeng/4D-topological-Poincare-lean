import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_65_ForeignGraftRoom4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_66_P1GraftResolvedFamily4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_68_PerTowerEnvAssembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P1Graft_03_PostGraftEnvTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global actual ready-graft environments via the modular P1Graft API

Once the modular single-handle resolution is available, the already
compiled global graft and foreign-room clearances provide all the
inputs of the post-graft transport theorem. No separate pre-graft
dual-packet reindexing or fresh room choice is necessary.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 2400000 in
theorem cdxUltra3A_p1Graft_readyEnv_of_resolved
    (hCol : P1BStep3CollarAndLShrunk C1) (L : CdxUltra3AGraftReadyLifts P0)
    (res : ∀ h : CdxUltra3AHandleIdx S0, CdxUltra3AP1GraftResolved L h) :
    ∃ (base : ∀ k, CdxS1GraftedBase L.Q.P0_thin k),
      Nonempty (∀ h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec),
        P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1
          (L.Q.R.U_room (p181s3_s1_03_toOrigHdl base h) \ cdxUltra3A_Zraw L.Q.P0_thin)) := by
  classical
  have hTower : ∀ k : OG.κ,
      ∃ B : CdxS1GraftedBase L.Q.P0_thin k,
        Nonempty (∀ (i₁ : B.dec.r₁.Outlet) (i₂ : {o : (B.dec.r₂ i₁).Outlet // B.dec.isPlus2 o = true}),
          P1BStep3UniDualHandleEnv B.T6 B.dec i₁ i₂.1
            (L.Q.R.U_room ⟨k,cdxUltra3A_oldPosHdl B i₁ i₂⟩ \ cdxUltra3A_Zraw L.Q.P0_thin)) := by
    intro k
    let Rloc := fun a : CdxS1PosHandle (S0.dec k) => cdxUltra3A_p1Graft_local L k a (res ⟨k,a⟩)
    let G := cdxUltra3A_resolvedGraftInput L k Rloc
    obtain ⟨B,hTow,hDec,hA,hEq,_,hNew⟩ := cdxUltra3A_graft_of_resolvedLocal L k Rloc
    refine ⟨B, ⟨fun i₁ i₂ => ?_⟩⟩
    let a := cdxUltra3A_oldPosHdl B i₁ i₂
    let h : CdxUltra3AHandleIdx S0 := ⟨k,a⟩
    have hWopen : IsOpen (L.Q.R.U_room h \ cdxUltra3A_Zraw L.Q.P0_thin) :=
      (L.Q.R.hRoom_open h).sdiff L.Q.H.hZ_cl
    have hWobs : Disjoint (L.Q.R.U_room h \ cdxUltra3A_Zraw L.Q.P0_thin) OG.obstacleWExt :=
      disjoint_left.mpr fun _ hy hObs => H5.U_sub_ext k
        (L.Q.R.hRoom_sub h (subset_closure hy.1)) hObs
    exact p1Graft_transport_resolvedHandle_to_env hCol G B hTow hDec
      (hEq.mono subset_union_left) hNew i₁ i₂.1 i₂.2 hWopen hWobs
      (res h)
      (fun q => cdxUltra3A_resolvedGraftInput_stage_eq L k Rloc a q)
      (fun q => cdxUltra3A_resolvedGraftInput_Φ_eq L k Rloc a q)
      (hA a)
      (fun jm hne => cdxUltra3A_resolvedGraftInput_disj_foreignRoom L k Rloc a jm hne)
  exact cdxUltra3A_readyEnv_of_perTower L hTower

theorem cdxUltra3A_graftEnvOfReady_via_p1Graft : CdxUltra3AGraftEnvOfReady := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 L
  obtain ⟨res⟩ := cdxUltra3A_p1Graft_resolve_ready L
  exact cdxUltra3A_p1Graft_readyEnv_of_resolved hCol L res

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_p1Graft_readyEnv_of_resolved
#print axioms Poincare4DModern.Core.cdxUltra3A_graftEnvOfReady_via_p1Graft
