import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_38_GraftReadyLifts4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_15_GraftHandleIndex4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Simultaneous graft preserving the exterior meridian carriers

The exterior guard from the Stage-2 lift protects the pullbacks of
concrete compact ambient carriers. The lemma assembles these pullbacks
over all positive handles of one tower and invokes the actual graft
with extra compactum, preserving its new-stage chart equations.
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

def cdxUltra3A_extraCarrierPullback (k : OG.κ)
    (A : CdxS1PosHandle (S0.dec k) → Set M) : Set complexTwoSpace :=
  ⋃ a, (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' A a

theorem cdxUltra3A_extraCarrier_image
    (k : OG.κ) (A : CdxS1PosHandle (S0.dec k) → Set M)
    (hAchart : ∀ a, A a ⊆ (C1.T6 k).Φ '' (C1.T6 k).W) :
    (C1.T6 k).Φ '' cdxUltra3A_extraCarrierPullback k A = ⋃ a, A a := by
  rw [cdxUltra3A_extraCarrierPullback,image_iUnion]
  apply iUnion_congr
  intro a
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hAchart a hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩

set_option maxHeartbeats 1300000 in
theorem cdxUltra3A_graft_with_carrier_guards
    (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (G : CdxS1GraftInput L.Q.P0_thin k)
    (hU : ∀ j, G.U_priv j ⊆ (L.G k).U j)
    (A : CdxS1PosHandle (S0.dec k) → Set M)
    (hAcpt : ∀ a, IsCompact (A a))
    (hAroom : ∀ a, A a ⊆ closure (L.Q.R.U_room ⟨k,a.1,a.2⟩))
    (hAguard : ∀ a, Disjoint (A a) ((C1.T6 k).Φ '' (L.G k).K_priv))
    (hV : ∀ j a, Disjoint (G.V_priv j) (A a)) :
    ∃ B : CdxS1GraftedBase L.Q.P0_thin k,
      ∃ hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 G.stage_new),
        B.dec = (hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 G.stage_new)) ∧
        (∀ a, A a ⊆ B.T6.Φ '' B.T6.W) ∧
        EqOn B.T6.Φ (C1.T6 k).Φ (S0.K_keep k ∪ cdxUltra3A_extraCarrierPullback k A) ∧
        (∀ x ∈ S0.K_keep k ∪ cdxUltra3A_extraCarrierPullback k A,
          B.T6.Φ =ᶠ[𝓝 x] (C1.T6 k).Φ) ∧
        (∀ j, EqOn B.T6.Φ (G.Φ_new j) (G.stage_new j).support) := by
  let dec := S0.dec k
  have : Finite dec.r₁.Outlet := inferInstance
  have : ∀ i : dec.r₁.Outlet, Finite (dec.r₂ i).Outlet := fun _ => inferInstance
  have : Finite (CdxS1PosHandle dec) := inferInstance
  let K_more := cdxUltra3A_extraCarrierPullback k A
  have hAchart (a : CdxS1PosHandle dec) : A a ⊆ (C1.T6 k).Φ '' (C1.T6 k).W :=
    (hAroom a).trans (L.Q.R.hRoom_chart ⟨k,a.1,a.2⟩)
  have hKc : IsCompact K_more := isCompact_iUnion fun a =>
    cdxUltra3A_chart_pullback_compact (C1.T6 k) (hAcpt a) (hAchart a)
  have hKw : K_more ⊆ (C1.T6 k).W :=
    iUnion_subset fun _ => inter_subset_left
  have hUguard (j : CdxUltra3ANegStage5 S0 k) : Disjoint (G.U_priv j) K_more := by
    refine disjoint_iUnion_right.mpr fun a => ?_
    exact ((cdxUltra3A_guarded_pullback_disj L.Q k (L.G k) ⟨k,a.1,a.2⟩ rfl
      (hAroom a) (hAguard a) j).symm).mono_left (hU j)
  have hVguard (j : CdxUltra3ANegStage5 S0 k) : Disjoint (G.V_priv j) ((C1.T6 k).Φ '' K_more) := by
    rw [cdxUltra3A_extraCarrier_image k A hAchart]
    exact disjoint_iUnion_right.mpr (hV j)
  obtain ⟨B,hTow,hDec,hKnew,hEq,hGerm,hNew⟩ :=
    cdxS1_graft_base_with_extra L.Q.P0_thin k G K_more hKc hKw hUguard hVguard
  refine ⟨B,hTow,hDec,?_,hEq,hGerm,hNew⟩
  intro a y hy
  have hyK : y ∈ (C1.T6 k).Φ '' K_more :=
    (cdxUltra3A_extraCarrier_image k A hAchart).symm ▸ mem_iUnion.mpr ⟨a,hy⟩
  obtain ⟨x,hx,rfl⟩ := hyK
  exact ⟨x,hKnew hx,hEq (Or.inr hx)⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_extraCarrier_image
#print axioms Poincare4DModern.Core.cdxUltra3A_graft_with_carrier_guards
