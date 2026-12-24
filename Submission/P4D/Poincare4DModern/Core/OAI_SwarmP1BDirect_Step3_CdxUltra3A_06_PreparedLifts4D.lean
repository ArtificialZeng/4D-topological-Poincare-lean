import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_05_Stage2LiftInputs4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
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

structure CdxUltra3APreparedLifts (P0 : P1BStep3Prop181Step0Data C1 S0) where
  P0_thin : P1BStep3Prop181Step0Data C1 S0
  hC : ∀ k i₁, (P0_thin.S_raw k i₁).closedCarrier ⊆ (P0.S_raw k i₁).closedCarrier
  hM : ∀ k i₁, (P0_thin.S_raw k i₁).mvfClosedCarrier ⊆ (P0.S_raw k i₁).mvfClosedCarrier
  hU : P0_thin.U_clean = P0.U_clean
  hW : P0_thin.W_pi1_clean = P0.W_pi1_clean
  R : CdxUltra3AInitialRooms P0_thin
  H : CdxUltra3AStage2LiftInputs P0_thin R
  B : ∀ h : CdxUltra3AHandleIdx S0,
    UniEngStage2BaseLiftPkg (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
      (R.U_room h) (cdxUltra3A_minusRoom R h) (cdxUltra3A_Krest h) (cdxUltra3A_Zraw P0_thin) ∅

/-- Actual simultaneous lift output for every positive handle of an arbitrary
admissible Step-0 instance. All normal thinning and geometric rooms are chosen
here, rather than supplied as additional premises. -/
theorem cdxUltra3A_prepared_lifts
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0) :
    Nonempty (CdxUltra3APreparedLifts P0) := by
  obtain ⟨Q, hC, hM, hFar, hU, hW⟩ := cdxUltra3A_thin_precontractData P0
  obtain ⟨R⟩ := cdxUltra3A_initial_rooms Q
  obtain ⟨H⟩ := cdxUltra3A_stage2Lift_inputs hCol Q R hFar
  exact ⟨⟨Q, hC, hM, hU, hW, R, H, fun h => Classical.choice (cdxUltra3A_stage2Lift_actual H h)⟩⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_prepared_lifts
