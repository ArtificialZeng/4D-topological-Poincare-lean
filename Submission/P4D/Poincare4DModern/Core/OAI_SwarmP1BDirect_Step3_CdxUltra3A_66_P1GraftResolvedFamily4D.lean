import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_43_ResolvedOutlets4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_46_ResolvedGraftInputs4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P1Graft_02_ResolveSingleHandle4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Guarded family and graft chart packet for the modular P1Graft resolver

This adapts the actual chosen guarded lifts directly to the new resolver
and packages each resolved output for the already compiled simultaneous
graft construction.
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

abbrev CdxUltra3AP1GraftResolved (R : CdxUltra3AGraftReadyLifts P0) (h : CdxUltra3AHandleIdx S0) :=
  P1GraftResolvedHandlePkg (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
    (R.Q.R.U_room h) (cdxUltra3A_minusRoom R.Q.R h) (cdxUltra3A_Krest h)
    (cdxUltra3A_Zraw R.Q.P0_thin) (cdxUltra3A_localUpriv R h) (R.G h.1).K_priv

set_option maxHeartbeats 1800000 in
theorem cdxUltra3A_p1Graft_resolve_ready (R : CdxUltra3AGraftReadyLifts P0) :
    Nonempty (∀ h : CdxUltra3AHandleIdx S0, CdxUltra3AP1GraftResolved R h) := by
  classical
  have hEach (h : CdxUltra3AHandleIdx S0) : Nonempty (CdxUltra3AP1GraftResolved R h) := by
    refine p1Graft_resolve_single_handle (R.B h) (R.Q.R.hRoom_open h)
      (disjoint_left.mpr fun _ hy hObs => H5.U_sub_ext h.1 (R.Q.R.hRoom_sub h (subset_closure hy)) hObs)
      (R.Q.H.hUminus_sub h) (R.Q.H.hUminus_h2d h) (R.Q.H.hKrest_cl h)
      (R.Q.H.hKtor_disj_Uminus h) R.Q.H.hZ_cl (R.Q.H.hZ_disj_Uminus h)
      (R.Q.H.hZ_disj_r3 h) (R.G h.1).hK_cpt (R.G h.1).hK_W
      (cdxUltra3A_localUpriv R h) (fun i₃ i₄ i₅ => (R.G h.1).hU_open _)
      (fun i₃ i₄ i₅ => cdxUltra3A_localUpriv_r45 R h ⟨i₃,i₄,i₅⟩) ?_
      (cdxUltra3A_localDparent h) (fun _ _ _ => S0.D_parent_dif h.1 _)
      (fun _ _ _ => S0.D_parent_germ h.1 _) (fun _ _ _ => (R.G h.1).hParent _)
    intro i₃ q q' hne
    exact cdxUltra3A_localUpriv_pw R h (fun he => hne (eq_of_heq (Sigma.mk.inj he).2))
  exact ⟨fun h => Classical.choice (hEach h)⟩

/-- Convert the exact resolved replacement charts to the compiled
global graft interface, retaining the actual exterior meridian. -/
def cdxUltra3A_p1Graft_local (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (a : CdxS1PosHandle (S0.dec k))
    (R : CdxUltra3AP1GraftResolved L ⟨k,a⟩) :
    CdxUltra3AResolvedGraftLocal L k a := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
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
  exact {
    atTail := At
    hUeq := fun _ => rfl
    hVroom := fun q => (R.hVpriv_sub_Uminus q).trans (L.Q.H.hUminus_sub ⟨k,a⟩)
    hVpw := R.hVpriv_pw
    A_ext := range R.D_ext.disc.framing
    hAcpt := isCompact_range R.D_ext.disc.framing.continuous
    hAroom := R.hDext_clean.trans (sdiff_subset.trans (inter_subset_right.trans subset_closure))
    hAguard := R.hDext_disj_Kpriv
    hV_A := fun q => (R.hVpriv_disj_TM q).mono_right subset_union_right }

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_p1Graft_resolve_ready
#print axioms Poincare4DModern.Core.cdxUltra3A_p1Graft_local
