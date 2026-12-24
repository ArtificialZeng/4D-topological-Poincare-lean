import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_46_ResolvedGraftInputs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The positive-handle room is disjoint from every graft on another
negative subtree; the canonical positive-handle indexing supplies
exactly the first-pair inequality used by post-graft transport. -/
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

theorem cdxUltra3A_resolvedGraftInput_disj_foreignRoom
    (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (R : ∀ a, CdxUltra3AResolvedGraftLocal L k a)
    (a : CdxS1PosHandle (S0.dec k)) (j : CdxUltra3ANegStage5 S0 k)
    (hne : (⟨j.1.1, j.1.2.1⟩ : Σ i : (S0.dec k).r₁.Outlet, ((S0.dec k).r₂ i).Outlet) ≠
      ⟨a.1, p1bStep3_dualStage2Outlet (S0.dec k) a.2.1⟩) :
    Disjoint (L.Q.R.U_room ⟨k,a⟩) ((cdxUltra3A_resolvedGraftInput L k R).V_priv j) := by
  obtain ⟨⟨a',q⟩,rfl⟩ := (cdxS1_posHandleStage5Equiv (S0.dec k)).surjective j
  change Disjoint (L.Q.R.U_room ⟨k,a⟩) (cdxUltra3A_resolvedGraftAtAll L k R _).V_priv
  rw [cdxUltra3A_resolvedGraftAtAll_apply]
  have ha : a ≠ a' := by
    intro he; subst a'
    exact hne rfl
  exact (cdxUltra3A_resolvedRooms_pairwise L k ha).mono subset_closure
    ((R a').hVroom q |>.trans subset_closure)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_resolvedGraftInput_disj_foreignRoom
