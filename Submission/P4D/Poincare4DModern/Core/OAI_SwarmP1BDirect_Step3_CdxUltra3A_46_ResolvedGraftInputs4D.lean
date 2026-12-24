import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_44_ExtraCarrierGraft4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_20_KeptBodyClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global source-chart graft from resolved handle packets

The indexing equivalence assigns each negative Stage-5 outlet to exactly
one positive handle and one local tail. Ambient graft rooms of different
handles are separated by the actual precompact handle rooms. The same
separation guards every exterior meridian against every replacement.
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

abbrev CdxUltra3AResolvedTail (k : OG.κ) (a : CdxS1PosHandle (S0.dec k)) :=
  CdxS1Stage5Tail (S0.dec k) a.1 (p1bStep3_dualStage2Outlet (S0.dec k) a.2.1)

/-- A local negative replacement room lies inside its Step-0 clean room. -/
theorem cdxUltra3A_resolvedV_clean (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (a : CdxS1PosHandle (S0.dec k)) {V : Set M}
    (hV : V ⊆ cdxUltra3A_minusRoom L.Q.R ⟨k,a.1,a.2⟩) :
    V ⊆ L.Q.P0_thin.U_clean k a.1 :=
  hV.trans (inter_subset_left.trans (L.Q.R.hMinus_clean ⟨k,a.1,a.2⟩))

/-- The resolved local clearances, in the actual guarded minus room, imply
clearance of all global kept stages, collar and L. -/
theorem cdxUltra3A_resolvedV_keep (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (a : CdxS1PosHandle (S0.dec k)) {V : Set M}
    (hV : V ⊆ cdxUltra3A_minusRoom L.Q.R ⟨k,a.1,a.2⟩)
    (h2 : Disjoint V ((C1.T6 k).Φ '' ((S0.dec k).r₂ a.1).surface.image))
    (h3 : Disjoint V ((C1.T6 k).Φ '' ((S0.dec k).r₃ a.1 a.2.1).surface.image))
    (h345 : Disjoint V ((C1.T6 k).Φ '' routeB07C1_h2Body5 (S0.dec k) a.1
      (p1bStep3_dualStage2Outlet (S0.dec k) a.2.1))) :
    Disjoint V ((C1.T6 k).Φ '' (S0.K_keep k) ∪ range (C1.T6 k).collar.collarMap) :=
  cdxS1_ambient_keep_of_local L.Q.P0_thin k a.1 a.2.1
    (cdxUltra3A_resolvedV_clean L k a hV)
    ((L.Q.H.hKtor_disj_Uminus ⟨k,a.1,a.2⟩).symm.mono_left hV) h2 h3 h345

/-- The exact part of a single resolved handle used by the graft. The
meridian carrier is retained, not discarded in the surgery. -/
structure CdxUltra3AResolvedGraftLocal (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (a : CdxS1PosHandle (S0.dec k)) where
  atTail : ∀ q : CdxUltra3AResolvedTail k a,
    CdxS1GraftAt L.Q.P0_thin k (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨a,q⟩)
  hUeq : ∀ q, (atTail q).U_priv = (L.G k).U (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨a,q⟩)
  hVroom : ∀ q, (atTail q).V_priv ⊆ L.Q.R.U_room ⟨k,a.1,a.2⟩
  hVpw : Pairwise fun q q' => Disjoint (atTail q).V_priv (atTail q').V_priv
  A_ext : Set M
  hAcpt : IsCompact A_ext
  hAroom : A_ext ⊆ closure (L.Q.R.U_room ⟨k,a.1,a.2⟩)
  hAguard : Disjoint A_ext ((C1.T6 k).Φ '' (L.G k).K_priv)
  hV_A : ∀ q, Disjoint (atTail q).V_priv A_ext

/-- The actual local packet is carried along the indexing equivalence; the
source and ambient data of each chart are unchanged. -/
def cdxUltra3A_resolvedGraftAtAll (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (R : ∀ a, CdxUltra3AResolvedGraftLocal L k a)
    (j : CdxUltra3ANegStage5 S0 k) : CdxS1GraftAt L.Q.P0_thin k j := by
  let E := cdxS1_posHandleStage5Equiv (S0.dec k)
  let aq := E.symm j
  exact E.apply_symm_apply j ▸ (R aq.1).atTail aq.2

theorem cdxUltra3A_resolvedGraftAtAll_apply (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (R : ∀ a, CdxUltra3AResolvedGraftLocal L k a)
    (a : CdxS1PosHandle (S0.dec k)) (q : CdxUltra3AResolvedTail k a) :
    cdxUltra3A_resolvedGraftAtAll L k R (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨a,q⟩) = (R a).atTail q := by
  let E := cdxS1_posHandleStage5Equiv (S0.dec k)
  let x : Σ a : CdxS1PosHandle (S0.dec k), CdxUltra3AResolvedTail k a := ⟨a,q⟩
  have hEq (y : Σ a : CdxS1PosHandle (S0.dec k), CdxUltra3AResolvedTail k a)
      (he : E y = E x) : (he ▸ (R y.1).atTail y.2 : CdxS1GraftAt L.Q.P0_thin k (E x)) = (R x.1).atTail x.2 := by
    have e := E.injective he
    subst y
    rfl
  exact hEq (E.symm (E x)) (E.apply_symm_apply (E x))

/-- Across positive handles, the ambient private regions are separated by
existing globally disjoint room closures. -/
theorem cdxUltra3A_resolvedRooms_pairwise (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ) :
    Pairwise fun a a' : CdxS1PosHandle (S0.dec k) =>
      Disjoint (closure (L.Q.R.U_room ⟨k,a.1,a.2⟩)) (closure (L.Q.R.U_room ⟨k,a'.1,a'.2⟩)) := by
  intro a a' hne
  apply L.Q.R.hRoom_pw
  intro e
  apply hne
  exact eq_of_heq (Sigma.mk.inj e).2

/-- Assemble exactly the literal graft input, with one genuine resolved
private chart at each negative Stage-5 outlet. -/
def cdxUltra3A_resolvedGraftInput (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (R : ∀ a, CdxUltra3AResolvedGraftLocal L k a) :
    CdxS1GraftInput L.Q.P0_thin k := by
  let W (a : CdxS1PosHandle (S0.dec k)) := L.Q.R.U_room ⟨k,a.1,a.2⟩
  exact cdxS1_graftInput_of_handlewise L.Q.P0_thin k W (cdxUltra3A_resolvedGraftAtAll L k R)
    (fun a a' hne => (cdxUltra3A_resolvedRooms_pairwise L k hne).mono subset_closure subset_closure)
    (fun a q => cdxUltra3A_resolvedGraftAtAll_apply L k R a q ▸ (R a).hVroom q)
    (fun a q q' hne => by
      dsimp only
      rw [cdxUltra3A_resolvedGraftAtAll_apply,cdxUltra3A_resolvedGraftAtAll_apply]
      exact (R a).hVpw hne)

/-- The resulting chart agrees with the original local packet, including
its replacement stage and actual ambient chart. -/
theorem cdxUltra3A_resolvedGraftInput_stage_eq (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (R : ∀ a, CdxUltra3AResolvedGraftLocal L k a)
    (a : CdxS1PosHandle (S0.dec k)) (q : CdxUltra3AResolvedTail k a) :
    (cdxUltra3A_resolvedGraftInput L k R).stage_new (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨a,q⟩) =
      ((R a).atTail q).stage_new := by
  change (cdxUltra3A_resolvedGraftAtAll L k R _).stage_new = _
  rw [cdxUltra3A_resolvedGraftAtAll_apply]

theorem cdxUltra3A_resolvedGraftInput_Φ_eq (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (R : ∀ a, CdxUltra3AResolvedGraftLocal L k a)
    (a : CdxS1PosHandle (S0.dec k)) (q : CdxUltra3AResolvedTail k a) :
    (cdxUltra3A_resolvedGraftInput L k R).Φ_new (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨a,q⟩) =
      ((R a).atTail q).Φ_new := by
  change (cdxUltra3A_resolvedGraftAtAll L k R _).Φ_new = _
  rw [cdxUltra3A_resolvedGraftAtAll_apply]

theorem cdxUltra3A_resolvedGraftInput_U_eq (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (R : ∀ a, CdxUltra3AResolvedGraftLocal L k a)
    (j : CdxUltra3ANegStage5 S0 k) :
    (cdxUltra3A_resolvedGraftInput L k R).U_priv j = (L.G k).U j := by
  obtain ⟨⟨a,q⟩,rfl⟩ := (cdxS1_posHandleStage5Equiv (S0.dec k)).surjective j
  change (cdxUltra3A_resolvedGraftAtAll L k R _).U_priv = _
  rw [cdxUltra3A_resolvedGraftAtAll_apply]
  exact (R a).hUeq q

/-- Every new private ambient room misses every retained exterior
meridian: the local result for its own handle, and room separation for
all other handles. -/
theorem cdxUltra3A_resolvedGraftInput_disj_carriers (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (R : ∀ a, CdxUltra3AResolvedGraftLocal L k a)
    (j : CdxUltra3ANegStage5 S0 k) (a : CdxS1PosHandle (S0.dec k)) :
    Disjoint ((cdxUltra3A_resolvedGraftInput L k R).V_priv j) (R a).A_ext := by
  obtain ⟨⟨a',q⟩,rfl⟩ := (cdxS1_posHandleStage5Equiv (S0.dec k)).surjective j
  change Disjoint (cdxUltra3A_resolvedGraftAtAll L k R _).V_priv (R a).A_ext
  rw [cdxUltra3A_resolvedGraftAtAll_apply]
  by_cases he : a' = a
  · subst a'; exact (R a).hV_A q
  · exact (cdxUltra3A_resolvedRooms_pairwise L k he).mono
      ((R a').hVroom q |>.trans subset_closure) (R a).hAroom

/-- Perform the simultaneous surgery and retain the actual exterior
meridian carriers inside the resulting chart, with the old/new map
agreement needed for retagging the handle environment. -/
theorem cdxUltra3A_graft_of_resolvedLocal (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (R : ∀ a, CdxUltra3AResolvedGraftLocal L k a) :
    let G := cdxUltra3A_resolvedGraftInput L k R
    let A := fun a => (R a).A_ext
    ∃ B : CdxS1GraftedBase L.Q.P0_thin k,
      ∃ hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 G.stage_new),
        B.dec = (hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 G.stage_new)) ∧
        (∀ a, A a ⊆ B.T6.Φ '' B.T6.W) ∧
        EqOn B.T6.Φ (C1.T6 k).Φ (S0.K_keep k ∪ cdxUltra3A_extraCarrierPullback k A) ∧
        (∀ x ∈ S0.K_keep k ∪ cdxUltra3A_extraCarrierPullback k A,
          B.T6.Φ =ᶠ[𝓝 x] (C1.T6 k).Φ) ∧
        (∀ j, EqOn B.T6.Φ (G.Φ_new j) (G.stage_new j).support) := by
  dsimp only
  exact cdxUltra3A_graft_with_carrier_guards L k (cdxUltra3A_resolvedGraftInput L k R)
    (fun j => (cdxUltra3A_resolvedGraftInput_U_eq L k R j).le)
    (fun a => (R a).A_ext) (fun a => (R a).hAcpt) (fun a => (R a).hAroom)
    (fun a => (R a).hAguard) (cdxUltra3A_resolvedGraftInput_disj_carriers L k R)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_resolvedGraftAtAll_apply
#print axioms Poincare4DModern.Core.cdxUltra3A_resolvedRooms_pairwise
#print axioms Poincare4DModern.Core.cdxUltra3A_resolvedGraftInput
#print axioms Poincare4DModern.Core.cdxUltra3A_resolvedGraftInput_stage_eq
#print axioms Poincare4DModern.Core.cdxUltra3A_resolvedGraftInput_Φ_eq
#print axioms Poincare4DModern.Core.cdxUltra3A_resolvedGraftInput_U_eq
#print axioms Poincare4DModern.Core.cdxUltra3A_resolvedGraftInput_disj_carriers
#print axioms Poincare4DModern.Core.cdxUltra3A_graft_of_resolvedLocal

#print axioms Poincare4DModern.Core.cdxUltra3A_resolvedV_clean
#print axioms Poincare4DModern.Core.cdxUltra3A_resolvedV_keep
