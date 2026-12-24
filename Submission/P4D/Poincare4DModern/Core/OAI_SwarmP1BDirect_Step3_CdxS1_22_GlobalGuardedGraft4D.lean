import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_21_ResolveGuardedOutlets4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_19_ParentCoreGuard4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_30_GuardedPrecontractData4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Actual simultaneous localized Stage-6 graft over guarded Step-0 data

This is the replacement construction (not just the identity base witness).
The fresh Step-0 constructor supplies the source guard for this application.
It does not imply the corresponding protection for an arbitrary old P0.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2400000
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
section GlobalGraft

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

private theorem cdxS1_cast_graftAt_room
    (Q : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    {j j' : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false}}
    (e : j = j') (A : CdxS1GraftAt Q k j) :
    (e ▸ A : CdxS1GraftAt Q k j').V_priv = A.V_priv := by
  subst j'; rfl

/-- The exact global Stage-6 input chart family obtained by choosing the
actual local resolved outlet packets for every handle. -/
def cdxS1_graftInput_from_outletPkgs (Q : CdxUltra3AGraftReadyLifts P0)
    (O : ∀ h : CdxUltra3AHandleIdx S0, RouteB07C1OutletsPkg (Q.B h) (cdxS1_outPriv Q h))
    (k : OG.κ) :
    CdxS1GraftInput Q.Q.P0_thin k := by
  let dec := S0.dec k
  let e := cdxS1_posHandleStage5Equiv dec
  let I := Σ h : CdxS1PosHandle dec, CdxS1Stage5Tail dec h.1 (p1bStep3_dualStage2Outlet dec h.2.1)
  let A₀ (a : I) : CdxS1GraftAt Q.Q.P0_thin k (e a) :=
    cdxS1_guarded_graftAt Q ⟨k,a.1⟩ (O ⟨k,a.1⟩) a.2
  let A (j : {j : dec.Stage5Idx // dec.isPlus5 j = false}) : CdxS1GraftAt Q.Q.P0_thin k j :=
    (e.apply_symm_apply j) ▸ A₀ (e.symm j)
  have hA (a : I) : (A (e a)).V_priv = (A₀ a).V_priv := by
    dsimp only [A]
    rw [cdxS1_cast_graftAt_room]
    exact congrArg (fun a : I => (A₀ a).V_priv) (e.symm_apply_apply a)
  refine cdxS1_graftInput_of_handlewise Q.Q.P0_thin k
    (fun h => Q.Q.R.U_room ⟨k,h⟩) A ?_ ?_ ?_
  · intro h h' hne
    exact (Q.Q.R.hRoom_pw (fun he => hne (eq_of_heq (Sigma.mk.inj he).2))).mono subset_closure subset_closure
  · intro h q
    rw [hA ⟨h,q⟩]
    exact cdxS1_guarded_graftAt_room Q ⟨k,h⟩ (O ⟨k,h⟩) q
  · intro h q q' hne
    rw [hA ⟨h,q⟩,hA ⟨h,q'⟩]
    exact (O ⟨k,h⟩).hVraw_pw hne

theorem cdxS1_actual_graft_of_guarded_lifts (Q : CdxUltra3AGraftReadyLifts P0) :
    Nonempty (∀ k, CdxS1GraftInput Q.Q.P0_thin k) := by
  exact ⟨cdxS1_graftInput_from_outletPkgs Q (fun h => Classical.choice (cdxS1_resolve_guarded_outlets Q h))⟩

/-- The protected Stage-6 replacements and their actual rebuilt tower
charts exist simultaneously over a fresh guarded Step-0 packet. -/
theorem cdxS1_fresh_guarded_stage6_graft
    (hCol : P1BStep3CollarAndLShrunk C1) (S0 : P1BStep3Stage0Data C1) :
    ∃ Q : P1BStep3Prop181Step0Data C1 S0,
      ∃ G : ∀ k, CdxS1GraftInput Q k,
      ∀ k, ∃ B : CdxS1GraftedBase Q k,
        ∃ hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 (G k).stage_new),
          B.dec = (hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 (G k).stage_new)) ∧
          ∀ j, EqOn B.T6.Φ ((G k).Φ_new j) ((G k).stage_new j).support := by
  obtain ⟨Q₀,hP⟩ := cdxUltra3A_fresh_guarded_precontractData C1 hCol S0
  obtain ⟨L⟩ := cdxUltra3A_graftReadyLifts hCol Q₀ hP
  obtain ⟨G⟩ := cdxS1_actual_graft_of_guarded_lifts L
  refine ⟨L.Q.P0_thin,G,fun k => ?_⟩
  obtain ⟨B,hTow,hDec,_,_,_,hNew⟩ := cdxS1_graft_base_with_extra L.Q.P0_thin k (G k)
    ∅ isCompact_empty (empty_subset _) (fun _ => disjoint_empty _) (fun _ => by simp)
  exact ⟨B,hTow,hDec,hNew⟩

end GlobalGraft
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_graftInput_from_outletPkgs
#print axioms Poincare4DModern.Core.cdxS1_actual_graft_of_guarded_lifts
#print axioms Poincare4DModern.Core.cdxS1_fresh_guarded_stage6_graft
