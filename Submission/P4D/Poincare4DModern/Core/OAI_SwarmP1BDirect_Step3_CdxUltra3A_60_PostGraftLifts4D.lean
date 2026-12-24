import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_22_GlobalGuardedGraft4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_R1_03_PrecompactSubRoomsAndBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Actual fresh graft and simultaneous post-graft lifts

The compiled guarded outlet charts suffice to construct the new towers
before selecting any exterior dual at all. Independently prepare new
post-graft rooms and Stage-2 lifts; this permits an exterior-only
resolver stated directly on the rebuilt objects, without transporting
a pre-graft environment.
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

structure CdxUltra3APostGraftReady
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1) where
  P0 : P1BStep3Prop181Step0Data C1 S0
  G : ∀ k, CdxS1GraftInput P0 k
  base : ∀ k, CdxS1GraftedBase P0 k
  hTow : ∀ k, (base k).T6.tower =
    (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 (G k).stage_new)
  hDec : ∀ k, (base k).dec = ((hTow k).symm ▸
    p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 (G k).stage_new))
  hNew : ∀ k j, EqOn (base k).T6.Φ ((G k).Φ_new j) ((G k).stage_new j).support
  HR : P1BStep3P181S3_R1_HandleRoomsData P0 base
  lifts : ∀ h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec),
    UniEngStage2BaseLiftPkg (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1
      (HR.U_room h) (HR.U_minus h) (HR.K_avoid_tor h) HR.Z_Sraw ∅

set_option maxHeartbeats 2200000 in
/-- Construct genuine fresh Stage-6 replacements, their common ambient
charts, and all post-graft room and base-lift packets simultaneously. -/
theorem cdxUltra3A_postGraftReady (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1) :
    Nonempty (CdxUltra3APostGraftReady C1 S0) := by
  classical
  obtain ⟨Q,G,h⟩ := cdxS1_fresh_guarded_stage6_graft hCol S0
  choose base hTow hOnly using h
  obtain ⟨HR⟩ := p1bStep3_p181s3_r1_build_handleRooms hCol Q base
  exact ⟨{
    P0 := Q, G := G, base := base, hTow := hTow,
    hDec := fun k => (hOnly k).1,
    hNew := fun k => (hOnly k).2, HR := HR,
    lifts := fun h => Classical.choice (p1bStep3_p181s3_r1_stage2BaseLift_empty HR h) }⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_postGraftReady
