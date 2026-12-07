import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_45_GuardedDirectEndgame4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_46_ResolvedGraftInputs4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_47_ResolvedHandles4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_48_ReadyCleanRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_R3_02_GraftEnvAndSlotR3_4D

/-!
# Actual resolved handle to live post-graft environment

Use the already chosen guarded lift packet, the actual full single-handle
resolver, and the existing simultaneous R3 graft/transport theorem. The
local negative surgery charts and exterior duals are copied literally;
there is no re-selection of the clean input room or private source domain.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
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

set_option maxHeartbeats 1800000 in
/-- The resolved handle supplies precisely the pre-graft R3 packet (same
Stage-6 replacement maps, same meridian, same full exterior dual). -/
def cdxUltra3A_r3Resolution_of_readyHandle
    (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (a : CdxS1PosHandle (S0.dec k))
    (R : CdxUltra3AResolvedHandle L ⟨k,a.1,a.2⟩) :
    P181S3R3ResolvedHandlePkg (cdxUltra3A_cleanRooms_of_ready L) ⟨k,a.1,a.2⟩ := by
  let At (q : CdxUltra3AResolvedTail k a) :
      CdxS1GraftAt L.Q.P0_thin k (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨a,q⟩) := {
    U_priv := (L.G k).U (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨a,q⟩)
    hU_open := (L.G k).hU_open _
    hU_sub := (L.G k).hU_sub _
    hU_extra := L.hProtected k _
    V_priv := R.V_priv q
    hV_open := R.hVpriv_open q
    hV_sub := cdxUltra3A_resolvedV_clean L k a (R.hVpriv_sub_Uminus q)
    hV_keep := cdxUltra3A_resolvedV_keep L k a (R.hVpriv_sub_Uminus q)
      (R.hVpriv_disj_r2 q) (R.hVpriv_disj_r3 q) (R.hVpriv_disj_r345 q)
    stage_new := R.stage_new q
    W_new := R.W_new q
    Φ_new := R.Φ_new q
    D_st := R.D_st q
    hW_open := R.hWn_open q
    hStage_W := R.hSn_sub_W q
    hStage_U := R.hSn_int_U q
    hΦ_cd := R.hΦn_cd q
    hΦ_inj := R.hΦn_inj q
    hΦ_bij := R.hΦn_bij q
    hΦ_clean := cdxUltra3A_resolvedV_clean L k a (R.hΦn_Uminus q)
    hΦ_int := R.hΦn_int_V q
    hΦ_germ := R.hΦn_germ q
    hStage_germ := R.hSn_germ q
    hD_dif := R.hDst_dif q
    hD_germ := R.hDst_germ q
    hD_U := R.hDst_in_U q
    hD_avoid := R.hDst_avoid q
    hD_pw := R.hDst_pw q }
  refine {
    graftAt := At
    hU_sub_guarded := fun _ => Subset.rfl
    hV_sub_Uroom := fun q => (R.hVpriv_sub_Uminus q).trans (L.Q.H.hUminus_sub ⟨k,a.1,a.2⟩)
    hV_pw_local := R.hVpriv_pw
    dual := {
      b₂' := R.b₂', S₂' := R.S₂', j' := R.j', S_B := R.S_B
      Λ_c := R.Λ_c, ρ_tor := R.ρ_tor, lam_tor := R.lam_tor
      α_ext := R.α_ext, ρ_ext := R.ρ_ext, δ_B := R.δ_B, ε_ext := R.ε_ext, δ_B' := R.δ_B'
      b_ext := R.b_ext, T_ext := R.T_ext, D_ext := R.D_ext
      hΛc0 := R.hΛc0, hΛc2 := R.hΛc2, hρtor0 := R.hρtor0, hρtor4 := R.hρtor4
      hlam0 := R.hlam0, hlam1 := R.hlam1, hρext0 := R.hρext0, hρext32 := R.hρext32
      hδB0 := R.hδB0, hδB8 := R.hδB8, hε0 := R.hε0, hδB'0 := R.hδB'0
      hδB'4 := R.hδB'4, hεΛ := R.hεΛ
      hText_car_clean := ?_
      hText_inter_D := R.hText_inter_D
      hText_caps_disj_D := R.hText_caps_disj_D
      hDext_injOn := R.hDext_injOn
      hDext_clean := ?_
      hDext_r3_to_SB := R.hDext_r3_to_SB
      hDext_formula := R.hDext_formula
      hDext_hits := R.hDext_hits
      hSB_collar_r3 := R.hSB_collar_r3
      hSB_core_clean := ?_
      huInv_open := R.huInv_open
      hOff_core := R.hOff_core }
    hV_disj_Dext := fun q => (R.hVpriv_disj_TM q).mono_right subset_union_right
    hDext_disj_Kpriv := R.hDext_disj_Kpriv }
  · simpa only [cdxS1_routeBody5_eq] using R.hText_car_clean
  · simpa only [cdxS1_routeBody5_eq] using R.hDext_clean
  · simpa only [cdxS1_routeBody5_eq] using R.hSB_core_clean

/-- The resolved handle family, after the genuine common graft and
post-graft chart transport, produces the live environment on the exact
ready room (the old handle room minus the thinned raw-sphere family). -/
theorem cdxUltra3A_graftEnvOfReady_of_resolvedFamily
    (hCol : P1BStep3CollarAndLShrunk C1)
    (L : CdxUltra3AGraftReadyLifts P0)
    (res : ∀ h : CdxUltra3AHandleIdx S0, CdxUltra3AResolvedHandle L h) :
    ∃ (base : ∀ k, CdxS1GraftedBase L.Q.P0_thin k),
      Nonempty (∀ h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec),
        P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1
          (L.Q.R.U_room (p181s3_s1_03_toOrigHdl base h) \ cdxUltra3A_Zraw L.Q.P0_thin)) := by
  exact p181s3_r3_graft_and_build_preparedGraftEnvs hCol (cdxUltra3A_cleanRooms_of_ready L)
    (fun h => cdxUltra3A_r3Resolution_of_readyHandle L h.1 h.2 (res h))

/-- Every actually constructed guarded input admits the full live grafted
handle environments, with no further geometric premise. -/
theorem cdxUltra3A_graftEnvOfReady_uncond : CdxUltra3AGraftEnvOfReady := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 L
  obtain ⟨res⟩ := cdxUltra3A_resolve_guarded_handles L
  exact cdxUltra3A_graftEnvOfReady_of_resolvedFamily hCol L res

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_r3Resolution_of_readyHandle
#print axioms Poincare4DModern.Core.cdxUltra3A_graftEnvOfReady_of_resolvedFamily
#print axioms Poincare4DModern.Core.cdxUltra3A_graftEnvOfReady_uncond
