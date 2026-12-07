import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_32_CloseEquatorSlide4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_22_GlobalGuardedGraft4D

/-! Actual negative Stage-6 graft retaining carrier monotonicity from the literal input. -/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}

/-- The guarded packet and actual Stage-6 surgeries exist over an
arbitrary supplied P0, preserving its clean rooms and raw carriers.
The fresh-packet shortcut is no longer needed for these fields. -/
theorem cdxS1_arbitrary_input_guarded_stage6_graft
    (hCol : P1BStep3CollarAndLShrunk C1) (P0 : P1BStep3Prop181Step0Data C1 S0) :
    ∃ Q : P1BStep3Prop181Step0Data C1 S0,
      Q.U_clean = P0.U_clean ∧
      (∀ k i, (Q.S_raw k i).closedCarrier ⊆ (P0.S_raw k i).closedCarrier) ∧
      (∀ k i, (Q.S_raw k i).mvfClosedCarrier ⊆ (P0.S_raw k i).mvfClosedCarrier) ∧
      ∃ G : ∀ k, CdxS1GraftInput Q k,
      ∀ k, ∃ B : CdxS1GraftedBase Q k,
        ∃ hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 (G k).stage_new),
          B.dec = (hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 (G k).stage_new)) ∧
          ∀ j, EqOn B.T6.Φ ((G k).Φ_new j) ((G k).stage_new j).support := by
  obtain ⟨Q₀,hU,hC,hM,hP⟩ := cdxS1_guardedParentThinning_uncond ε P OG D H5 C1 S0 P0
  obtain ⟨L⟩ := cdxUltra3A_graftReadyLifts hCol Q₀ hP
  obtain ⟨G⟩ := cdxS1_actual_graft_of_guarded_lifts L
  refine ⟨L.Q.P0_thin,L.Q.hU.trans hU,
    fun k i => (L.Q.hC k i).trans (hC k i),fun k i => (L.Q.hM k i).trans (hM k i),G,fun k => ?_⟩
  obtain ⟨B,hTow,hDec,_,_,_,hNew⟩ := cdxS1_graft_base_with_extra L.Q.P0_thin k (G k)
    ∅ isCompact_empty (empty_subset _) (fun _ => disjoint_empty _) (fun _ => by simp)
  exact ⟨B,hTow,hDec,hNew⟩

/-- Both the literal rich Piece 1 and the original frozen endpoints
are now reduced to the linked post-graft environment and rich Piece 2. -/
theorem cdxS1_step1_of_readyEnv_and_piece2
    (hEnv : CdxUltra3AGraftEnvOfReady) (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxS1_step1_of_two_rich_pieces (cdxS1_piece1Rich_of_readyEnv_only hEnv) hP2

theorem cdxS1_hP1B_v3_of_readyEnv_and_piece2
    (hEnv : CdxUltra3AGraftEnvOfReady) (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  cdxS1_hP1B_v3_of_two_rich_pieces (cdxS1_piece1Rich_of_readyEnv_only hEnv) hP2

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_arbitrary_input_guarded_stage6_graft
#print axioms Poincare4DModern.Core.cdxS1_step1_of_readyEnv_and_piece2
#print axioms Poincare4DModern.Core.cdxS1_hP1B_v3_of_readyEnv_and_piece2
