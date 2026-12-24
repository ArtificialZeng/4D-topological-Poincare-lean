import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_38_GraftReadyLifts4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_07C1_ResolveOutletsAndCollar4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_15_GraftHandleIndex4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Simultaneous guarded resolution of the negative Stage-5 outlets

Use the canonical positive-handle/negative-Stage-5 index equivalence to
transport the original parent-disk germs and all guarded source rooms to
the local outlet resolver. All per-handle resolutions are actual witnesses.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section ResolvedOutlets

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

abbrev CdxUltra3ALocalMinusIdx (h : CdxUltra3AHandleIdx S0) :=
  RouteB07C1MinusIdx (S0.dec h.1) h.2.1 h.2.2.1

/-- The original global negative index corresponding to the local tail. -/
def cdxUltra3A_localStage5Idx (h : CdxUltra3AHandleIdx S0) (q : CdxUltra3ALocalMinusIdx h) :
    CdxUltra3ANegStage5 S0 h.1 :=
  cdxS1_posHandleStage5Equiv (S0.dec h.1) ⟨h.2,q⟩

theorem cdxUltra3A_localStage5Idx_inj (h : CdxUltra3AHandleIdx S0) :
    Function.Injective (cdxUltra3A_localStage5Idx h) := by
  intro q q' heq
  exact eq_of_heq (Sigma.mk.inj ((cdxS1_posHandleStage5Equiv (S0.dec h.1)).injective heq)).2

/-- The original guarded room indexed by a local negative outlet triple. -/
def cdxUltra3A_localUpriv (R : CdxUltra3AGraftReadyLifts P0) (h : CdxUltra3AHandleIdx S0)
    (i₃ : ((S0.dec h.1).r₃ h.2.1 (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1)).Outlet)
    (i₄ : ((S0.dec h.1).r₄ h.2.1 (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1) i₃).Outlet)
    (i₅ : ((S0.dec h.1).r₅ h.2.1 (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1) i₃ i₄).Outlet) :
    Set complexTwoSpace :=
  (R.G h.1).U (cdxUltra3A_localStage5Idx h ⟨i₃,i₄,i₅⟩)

/-- Exact old parent model disk, at the same dependent local outlet. -/
def cdxUltra3A_localDparent (h : CdxUltra3AHandleIdx S0)
    (i₃ : ((S0.dec h.1).r₃ h.2.1 (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1)).Outlet)
    (i₄ : ((S0.dec h.1).r₄ h.2.1 (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1) i₃).Outlet)
    (i₅ : ((S0.dec h.1).r₅ h.2.1 (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1) i₃ i₄).Outlet) :
    ambientSelfMap :=
  S0.D_parent h.1 (cdxUltra3A_localStage5Idx h ⟨i₃,i₄,i₅⟩)

/-- The local private rooms avoid all Stage-4/5 bodies and all protected
source coordinates; their pairwise separation follows from the global
negative index equivalence rather than from any choice of new disks. -/
theorem cdxUltra3A_localUpriv_r45 (R : CdxUltra3AGraftReadyLifts P0) (h : CdxUltra3AHandleIdx S0)
    (q : CdxUltra3ALocalMinusIdx h) :
    let dec := S0.dec h.1
    let i₂d := p1bStep3_dualStage2Outlet dec h.2.2.1
    Disjoint (cdxUltra3A_localUpriv R h q.1 q.2.1 q.2.2)
      ((dec.r₄ h.2.1 i₂d q.1).support ∪ ⋃ i₄', (dec.r₅ h.2.1 i₂d q.1 i₄').support) := by
  dsimp only
  let dec := S0.dec h.1
  let i₂d := p1bStep3_dualStage2Outlet dec h.2.2.1
  have hR45 : (dec.r₄ h.2.1 i₂d q.1).support ∪ ⋃ i₄', (dec.r₅ h.2.1 i₂d q.1 i₄').support ⊆
      cdxS1_h2Body5 dec h.2.1 i₂d := by
    rintro x (hx | hx)
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨q.1,hx⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨q.1,hx⟩)
  exact (S0.U_priv_disj_keep h.1 (cdxUltra3A_localStage5Idx h q)).mono
    ((R.G h.1).hU_sub _) (hR45.trans ((cdxS1_h2Body5_sub_body5 dec h.2.1 i₂d).trans
      (subset_union_left.trans subset_union_left)))

theorem cdxUltra3A_localUpriv_pw (R : CdxUltra3AGraftReadyLifts P0) (h : CdxUltra3AHandleIdx S0) :
    Pairwise fun q q' : CdxUltra3ALocalMinusIdx h =>
      Disjoint (cdxUltra3A_localUpriv R h q.1 q.2.1 q.2.2)
        (cdxUltra3A_localUpriv R h q'.1 q'.2.1 q'.2.2) := by
  intro q q' hne
  exact (S0.U_priv_pw h.1 (fun he => hne (cdxUltra3A_localStage5Idx_inj h he))).mono
    ((R.G h.1).hU_sub _) ((R.G h.1).hU_sub _)

set_option maxHeartbeats 1800000 in
/-- Concrete simultaneous guarded outlet resolution over the already
prepared family of Stage-2 lifts. -/
theorem cdxUltra3A_resolve_guarded_outlets (R : CdxUltra3AGraftReadyLifts P0) :
    Nonempty (∀ h : CdxUltra3AHandleIdx S0,
      RouteB07C1OutletsPkg (R.B h) (cdxUltra3A_localUpriv R h)) := by
  classical
  have hEach (h : CdxUltra3AHandleIdx S0) :
      Nonempty (RouteB07C1OutletsPkg (R.B h) (cdxUltra3A_localUpriv R h)) := by
    refine routeB07C1_resolve_outlets (R.B h)
      (disjoint_left.mpr fun _ hy hObs => H5.U_sub_ext h.1 (R.Q.R.hRoom_sub h (subset_closure hy)) hObs)
      (R.Q.H.hUminus_sub h) (R.Q.H.hUminus_h2d h) (R.Q.H.hKrest_cl h)
      (R.Q.H.hKtor_disj_Uminus h) R.Q.H.hZ_cl (R.Q.H.hZ_disj_Uminus h)
      (cdxUltra3A_localUpriv R h) (fun i₃ i₄ i₅ => (R.G h.1).hU_open _)
      (fun i₃ i₄ i₅ => cdxUltra3A_localUpriv_r45 R h ⟨i₃,i₄,i₅⟩) ?_
      (cdxUltra3A_localDparent h) (fun _ _ _ => S0.D_parent_dif h.1 _)
      (fun _ _ _ => S0.D_parent_germ h.1 _) (fun _ _ _ => (R.G h.1).hParent _)
    intro i₃ q q' hne
    exact cdxUltra3A_localUpriv_pw R h (fun he => hne (eq_of_heq (Sigma.mk.inj he).2))
  exact ⟨fun h => Classical.choice (hEach h)⟩

end ResolvedOutlets
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_localStage5Idx_inj
#print axioms Poincare4DModern.Core.cdxUltra3A_localUpriv_r45
#print axioms Poincare4DModern.Core.cdxUltra3A_localUpriv_pw
#print axioms Poincare4DModern.Core.cdxUltra3A_resolve_guarded_outlets
