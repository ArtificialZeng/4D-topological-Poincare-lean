import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_62_RetainLiftTori4D

/-!
# Common open coordinates on the actual lifted tori

Retain the compact model pullback itself during the simultaneous graft.
This upgrades old/new equality to a single open common-coordinate
neighborhood of every lifted torus, so a subsequently chosen meridian
there has identical model-coordinate lifts in the two charts.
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

set_option maxHeartbeats 1800000 in
theorem cdxUltra3A_graft_commonTorusCoordinates
    (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (O : ∀ a : CdxS1PosHandle (S0.dec k),
      RouteB07C1OutletsPkg (L.B ⟨k,a⟩) (cdxS1_outPriv L ⟨k,a⟩)) :
    let G := cdxUltra3A_resolvedGraftInput L k (fun a => cdxUltra3A_torusGraftLocal L k a (O a))
    let A := fun a : CdxS1PosHandle (S0.dec k) => cdxUltra3A_liftTorus L ⟨k,a⟩
    ∃ B : CdxS1GraftedBase L.Q.P0_thin k,
      ∃ hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 G.stage_new),
        B.dec = (hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 G.stage_new)) ∧
        (∀ j, EqOn B.T6.Φ (G.Φ_new j) (G.stage_new j).support) ∧
        EqOn B.T6.Φ (C1.T6 k).Φ (S0.K_keep k) ∧
        ∃ U : Set complexTwoSpace, IsOpen U ∧
          U ⊆ (C1.T6 k).W ∩ B.T6.W ∧
          EqOn B.T6.Φ (C1.T6 k).Φ U ∧
          (∀ a, A a ⊆ (C1.T6 k).Φ '' U) ∧
          (C1.T6 k).Φ '' U = B.T6.Φ '' U ∧ IsOpen ((C1.T6 k).Φ '' U) := by
  let R := fun a : CdxS1PosHandle (S0.dec k) => cdxUltra3A_torusGraftLocal L k a (O a)
  let G := cdxUltra3A_resolvedGraftInput L k R
  let A := fun a : CdxS1PosHandle (S0.dec k) => cdxUltra3A_liftTorus L ⟨k,a⟩
  let K_more := cdxUltra3A_extraCarrierPullback k A
  have hAroom (a : CdxS1PosHandle (S0.dec k)) : A a ⊆ closure (L.Q.R.U_room ⟨k,a⟩) :=
    (R a).hAroom
  have hAchart (a : CdxS1PosHandle (S0.dec k)) : A a ⊆ (C1.T6 k).Φ '' (C1.T6 k).W :=
    (hAroom a).trans (L.Q.R.hRoom_chart ⟨k,a⟩)
  have hAguard (a : CdxS1PosHandle (S0.dec k)) : Disjoint (A a) ((C1.T6 k).Φ '' (L.G k).K_priv) :=
    (R a).hAguard
  have : Finite (S0.dec k).r₁.Outlet := inferInstance
  have : ∀ i : (S0.dec k).r₁.Outlet, Finite ((S0.dec k).r₂ i).Outlet := fun _ => inferInstance
  have : Finite (CdxS1PosHandle (S0.dec k)) := inferInstance
  have hKc : IsCompact K_more := isCompact_iUnion fun a =>
    cdxUltra3A_chart_pullback_compact (C1.T6 k) (cdxUltra3A_liftTorus_compact L ⟨k,a⟩) (hAchart a)
  have hKw : K_more ⊆ (C1.T6 k).W := iUnion_subset fun _ => inter_subset_left
  have hUguard (j : CdxUltra3ANegStage5 S0 k) : Disjoint (G.U_priv j) K_more := by
    refine disjoint_iUnion_right.mpr fun a => ?_
    exact ((cdxUltra3A_guarded_pullback_disj L.Q k (L.G k) ⟨k,a⟩ rfl
      (hAroom a) (hAguard a) j).symm).mono_left (cdxUltra3A_resolvedGraftInput_U_eq L k R j).le
  have hVguard (j : CdxUltra3ANegStage5 S0 k) : Disjoint (G.V_priv j) ((C1.T6 k).Φ '' K_more) := by
    rw [cdxUltra3A_extraCarrier_image k A hAchart]
    exact disjoint_iUnion_right.mpr (cdxUltra3A_resolvedGraftInput_disj_carriers L k R j)
  obtain ⟨B,hTow,hDec,hKnew,hEq,hGerm,hNew⟩ :=
    cdxS1_graft_base_with_extra L.Q.P0_thin k G K_more hKc hKw hUguard hVguard
  let U := ((C1.T6 k).W ∩ B.T6.W) ∩ interior {x : complexTwoSpace | B.T6.Φ x = (C1.T6 k).Φ x}
  have hUo : IsOpen U := ((C1.T6 k).openW.inter B.T6.openW).inter isOpen_interior
  have hKU : K_more ⊆ U := by
    intro x hx
    exact ⟨⟨hKw hx,hKnew hx⟩,mem_interior_iff_mem_nhds.mpr (hGerm x (Or.inr hx))⟩
  have hUsub : U ⊆ (C1.T6 k).W ∩ B.T6.W := inter_subset_left
  have hEqU : EqOn B.T6.Φ (C1.T6 k).Φ U := by
    intro x hx
    exact (show x ∈ {x : complexTwoSpace | B.T6.Φ x = (C1.T6 k).Φ x} from interior_subset hx.2)
  have hVopen : IsOpen ((C1.T6 k).Φ '' U) :=
    p1bStep3_open_image_of_contMDiff_bij hUo
      ((C1.T6 k).smooth.mono (hUsub.trans inter_subset_left))
      (fun x hx => (C1.T6 k).regular x (hUsub hx).1) hUo Subset.rfl
  refine ⟨B,hTow,hDec,hNew,hEq.mono subset_union_left,U,hUo,hUsub,hEqU,?_,hEqU.image_eq.symm,hVopen⟩
  intro a
  exact (subset_iUnion A a).trans
    ((cdxUltra3A_extraCarrier_image k A hAchart).symm ▸ image_mono hKU)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_graft_commonTorusCoordinates
