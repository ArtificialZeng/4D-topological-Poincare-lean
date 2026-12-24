import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_20_KeptBodyClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_38_GraftReadyLifts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual compiled single-outlet resolution, with the guarded private
model rooms and global retained-body clearance, over every positive handle. -/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2400000
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
section GuardedOutlets

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

abbrev CdxS1OutIdx (h : CdxUltra3AHandleIdx S0) :=
  RouteB07C1MinusIdx (S0.dec h.1) h.2.1 h.2.2.1

def cdxS1_outToNeg (h : CdxUltra3AHandleIdx S0) (q : CdxS1OutIdx h) :
    {j : (S0.dec h.1).Stage5Idx // (S0.dec h.1).isPlus5 j = false} :=
  cdxS1_posHandleStage5Equiv (S0.dec h.1) ⟨h.2,q⟩

theorem cdxS1_outToNeg_inj (h : CdxUltra3AHandleIdx S0) :
    Injective (cdxS1_outToNeg h) := by
  intro a b he
  have hh := (cdxS1_posHandleStage5Equiv (S0.dec h.1)).injective he
  cases hh
  rfl

abbrev cdxS1_outPriv (Q : CdxUltra3AGraftReadyLifts P0) (h : CdxUltra3AHandleIdx S0)
    (a : ((S0.dec h.1).r₃ h.2.1 (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1)).Outlet)
    (b : ((S0.dec h.1).r₄ h.2.1 (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1) a).Outlet)
    (c : ((S0.dec h.1).r₅ h.2.1 (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1) a b).Outlet) :=
  (Q.G h.1).U (cdxS1_outToNeg h ⟨a,b,c⟩)

/-- No new geometric assumption: the actual outlet-resolution engine is
called with the guarded source rooms and the actual prepared lift. -/
theorem cdxS1_resolve_guarded_outlets (Q : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0) :
    Nonempty (RouteB07C1OutletsPkg (Q.B h) (cdxS1_outPriv Q h)) := by
  let dec := S0.dec h.1
  let G := Q.G h.1
  let d := p1bStep3_dualStage2Outlet dec h.2.2.1
  refine routeB07C1_resolve_outlets (Q.B h) (Q.Q.R.hRoom_obs h) (Q.Q.H.hUminus_sub h)
    (Q.Q.H.hUminus_h2d h) (Q.Q.H.hKrest_cl h) (Q.Q.H.hKtor_disj_Uminus h)
    Q.Q.H.hZ_cl (Q.Q.H.hZ_disj_Uminus h) (cdxS1_outPriv Q h)
    (fun a b c => G.hU_open (cdxS1_outToNeg h ⟨a,b,c⟩)) ?_ ?_
    (fun a b c => S0.D_parent h.1 (cdxS1_outToNeg h ⟨a,b,c⟩))
    (fun a b c => S0.D_parent_dif h.1 (cdxS1_outToNeg h ⟨a,b,c⟩))
    (fun a b c => S0.D_parent_germ h.1 (cdxS1_outToNeg h ⟨a,b,c⟩))
    (fun a b c => G.hParent (cdxS1_outToNeg h ⟨a,b,c⟩))
  · intro a b c
    refine ((S0.U_priv_disj_keep h.1 (cdxS1_outToNeg h ⟨a,b,c⟩)).mono_left (G.hU_sub _)).mono_right ?_
    apply Subset.trans _ (subset_union_left.trans subset_union_left)
    apply Subset.trans _ (cdxS1_h2Body5_sub_body5 dec h.2.1 d)
    rw [← cdxS1_routeBody5_eq]
    exact (subset_iUnion (fun a => (dec.r₄ h.2.1 d a).support ∪ ⋃ b, (dec.r₅ h.2.1 d a b).support) a).trans subset_union_right
  · intro a u v hne
    apply (S0.U_priv_pw h.1 (fun he => hne ?_)).mono (G.hU_sub _) (G.hU_sub _)
    have he' := cdxS1_outToNeg_inj h he
    exact eq_of_heq (Sigma.mk.inj he').2

/-- The compiled raw private replacement rooms avoid the entire old
negative 3--5 body, not just the current Stage-4 branch. -/
theorem cdxS1_resolved_outlet_body_clear (Q : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0) (O : RouteB07C1OutletsPkg (Q.B h) (cdxS1_outPriv Q h))
    (q : CdxS1OutIdx h) :
    Disjoint (O.V_priv_raw q) ((C1.T6 h.1).Φ '' routeB07C1_h2Body5 (S0.dec h.1) h.2.1
      (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1)) := by
  classical
  let B := Q.B h
  let T6 := C1.T6 h.1
  let dec := S0.dec h.1
  let i := h.2.1
  let d := p1bStep3_dualStage2Outlet dec h.2.2.1
  let x := B.e_out.symm q.1
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i) (dec.h₂ i)).Admissible := dec.eq₂ i ▸ ha₁.sub i
  have ha₃d : (Tower.attach (dec.r₃ i d) (dec.h₃ i d)).Admissible := dec.eq₃ i d ▸ ha₂.sub d
  rw [disjoint_left]
  rintro y hy ⟨z,hz,rfl⟩
  have hyR : T6.Φ z ∈ B.V_room x := ((O.hRaw_props q).2.1 hy).1
  have hAvoid3 : T6.Φ z ∉ T6.Φ '' (dec.r₃ i d).support :=
    fun hz3 => (B.hVroom_sub x hyR).2 (Or.inl (Or.inl (Or.inl (Or.inl hz3))))
  rcases hz with h3 | h45
  · exact hAvoid3 ⟨z,h3,rfl⟩
  · obtain ⟨a,ha⟩ := mem_iUnion.mp h45
    by_cases he : a = q.1
    · subst a
      exact ((O.hRaw_props q).2.1 hy).2 (Or.inr ⟨z,ha,rfl⟩)
    · have hz3 : z ∈ (dec.h₃ i d a).support := by
        rcases ha with h4 | h5
        · exact (dec.eq₄ i d a ▸ Tower.stage _) h4
        · obtain ⟨b,hb⟩ := mem_iUnion.mp h5
          exact (dec.eq₄ i d a ▸ Tower.child_subset _ b) ((dec.eq₅ i d a b ▸ Tower.stage _) hb)
      by_cases hb : z ∈ (dec.h₃ i d a).attachingBoundary.support
      · rw [(ha₃d.entry a).framedCircle_image_eq] at hb
        exact hAvoid3 ⟨z,(dec.r₃ i d).body ((dec.r₃ i d).surface.outgoingBoundary_subset_interior a.1 hb).1,rfl⟩
      · have hne : B.e_out.symm a ≠ x := fun hEq => he (B.e_out.symm.injective hEq)
        apply disjoint_left.mp (B.hVroom_pw hne) _ hyR
        apply B.hVroom_h3 (B.e_out.symm a)
        rw [B.e_out.apply_symm_apply]
        exact ⟨z,⟨hz3,hb⟩,rfl⟩

def cdxS1_guarded_graftAt (Q : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0) (O : RouteB07C1OutletsPkg (Q.B h) (cdxS1_outPriv Q h))
    (q : CdxS1OutIdx h) :
    CdxS1GraftAt Q.Q.P0_thin h.1 (cdxS1_outToNeg h q) := by
  let G := Q.G h.1
  let B := Q.B h
  let j := cdxS1_outToNeg h q
  have hVroom : O.V_priv_raw q ⊆ B.V_room (B.e_out.symm q.1) :=
    (O.hRaw_props q).2.1.trans sdiff_subset
  have hVminus : O.V_priv_raw q ⊆ cdxUltra3A_minusRoom Q.Q.R h :=
    hVroom.trans ((B.hVroom_sub _).trans sdiff_subset)
  have hClean : cdxUltra3A_minusRoom Q.Q.R h ⊆ Q.Q.P0_thin.U_clean h.1 h.2.1 :=
    inter_subset_left.trans (Q.Q.R.hMinus_clean h)
  have hV2 : Disjoint (O.V_priv_raw q) ((C1.T6 h.1).Φ '' ((S0.dec h.1).r₂ h.2.1).surface.image) :=
    disjoint_left.mpr fun _ hy hz => (B.hVroom_sub _ (hVroom hy)).2 (Or.inl (Or.inr hz))
  have hV3 : Disjoint (O.V_priv_raw q) ((C1.T6 h.1).Φ '' ((S0.dec h.1).r₃ h.2.1 h.2.2.1).surface.image) :=
    disjoint_left.mpr fun _ hy hz => (B.hVroom_sub _ (hVroom hy)).2 (Or.inr hz)
  exact {
    U_priv := G.U j
    hU_open := G.hU_open j
    hU_sub := G.hU_sub j
    hU_extra := Q.hProtected h.1 j
    V_priv := O.V_priv_raw q
    hV_open := (O.hRaw_props q).1
    hV_sub := hVminus.trans hClean
    hV_keep := cdxS1_ambient_keep_of_local Q.Q.P0_thin h.1 h.2.1 h.2.2.1
      (hVminus.trans hClean) ((Q.Q.H.hKtor_disj_Uminus h).symm.mono_left hVminus)
      hV2 hV3 (cdxS1_resolved_outlet_body_clear Q h O q)
    stage_new := O.stage_new q
    W_new := O.W_new q
    Φ_new := O.Φ_new q
    D_st := O.D_st q
    hW_open := (O.hRaw_props q).2.2.1
    hStage_W := (O.hRaw_props q).2.2.2.1
    hStage_U := (O.hRaw_props q).2.2.2.2.1
    hΦ_cd := (O.hRaw_props q).2.2.2.2.2.1
    hΦ_inj := (O.hRaw_props q).2.2.2.2.2.2.1
    hΦ_bij := (O.hRaw_props q).2.2.2.2.2.2.2.1
    hΦ_clean := (O.hRaw_props q).2.2.2.2.2.2.2.2.1.trans
      ((B.hVroom_sub _).trans (sdiff_subset.trans hClean))
    hΦ_int := (O.hRaw_props q).2.2.2.2.2.2.2.2.2.1
    hΦ_germ := (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.1
    hStage_germ := (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.1
    hD_dif := (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.1
    hD_germ := (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hD_U := (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hD_avoid := (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hD_pw := (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

theorem cdxS1_guarded_graftAt_room (Q : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0) (O : RouteB07C1OutletsPkg (Q.B h) (cdxS1_outPriv Q h))
    (q : CdxS1OutIdx h) :
    (cdxS1_guarded_graftAt Q h O q).V_priv ⊆ Q.Q.R.U_room h :=
  ((O.hRaw_props q).2.1.trans sdiff_subset).trans
    (((Q.B h).hVroom_sub _).trans (sdiff_subset.trans (Q.Q.H.hUminus_sub h)))

end GuardedOutlets
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_resolve_guarded_outlets
#print axioms Poincare4DModern.Core.cdxS1_resolved_outlet_body_clear
#print axioms Poincare4DModern.Core.cdxS1_guarded_graftAt
#print axioms Poincare4DModern.Core.cdxS1_guarded_graftAt_room
