import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_33_CaseABodyClosedLoc4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_InitialNoHitClosure4D

/-! Exact round-1 assembly with the now-constructed literal bodies.
The remaining positive-genus hypotheses (initial B-core separation,
closed-local-fill clearance, and the two child-cap factories) are explicit. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

theorem cdxUltra25_round1_of_initial_B_cores_closedLoc_children
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (hB_core : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x,u) = (y,v))
    (hChildA : Extra05ESub25_ChildACapFactory)
    (hChildB : Extra05ESub25_ChildBCapFactory) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨G,Sel,_,⟨Body⟩⟩ :=
    cdxUltra25_exists_literal_body_of_initial_B_cores_closedLoc hFull probe hClear hClosed hB_core
  obtain ⟨chA⟩ := hChildA η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G Sel Body
  obtain ⟨chB⟩ := hChildB η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G Sel Body
  exact cdx25B_round1_of_joint_data probe hClear.1 Body chA chB

#print axioms cdxUltra25_round1_of_initial_B_cores_closedLoc_children
end Poincare4DModern.Core
