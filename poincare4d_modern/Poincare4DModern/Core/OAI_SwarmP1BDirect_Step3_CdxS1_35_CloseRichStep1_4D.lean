import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_34_RichP2ReadyEnvEndpoint4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_65_ForeignGraftRoom4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_66_P1GraftResolvedFamily4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_68_PerTowerEnvAssembly4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P1Graft_03_PostGraftEnvTransport4D

/-! Final literal rich Step-1 assembly. The per-tower adapter follows
the paired lane's CdxUltra3A_67 staging, using only compiled geometric
resolution and transport modules. No geometry is reselected. -/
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
theorem cdxS1_readyEnv_of_resolvedFamily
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

theorem cdxS1_graftEnvOfReady_uncond : CdxUltra3AGraftEnvOfReady := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 L
  obtain ⟨res⟩ := cdxUltra3A_p1Graft_resolve_ready L
  exact cdxS1_readyEnv_of_resolvedFamily hCol L res

theorem cdxS1_piece1Rich_uncond : P1BStep3P181S3_S1_Piece1Rich :=
  cdxS1_piece1Rich_of_readyEnv_only cdxS1_graftEnvOfReady_uncond

theorem cdxS1_step1_uncond : P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_rich_pieces cdxS1_piece1Rich_uncond
    cdxS1_clearSrawRich_uncond cdxS1_piece2Rich_uncond

theorem cdxS1_hP1B_v3_uncond : Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_rich_pieces cdxS1_piece1Rich_uncond
    cdxS1_clearSrawRich_uncond cdxS1_piece2Rich_uncond

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_piece1Rich_uncond
#print axioms Poincare4DModern.Core.cdxS1_step1_uncond
#print axioms Poincare4DModern.Core.cdxS1_hP1B_v3_uncond

#print axioms Poincare4DModern.Core.cdxS1_readyEnv_of_resolvedFamily
#print axioms Poincare4DModern.Core.cdxS1_graftEnvOfReady_uncond
