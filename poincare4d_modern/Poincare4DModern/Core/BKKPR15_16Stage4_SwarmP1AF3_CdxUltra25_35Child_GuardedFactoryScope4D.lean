import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_33_CaseABodyClosedLoc4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_13_AnyABranchNoGo4D

/-! The already constructed selected wide body makes the unrestricted
ChildA interface impossible on every guarded input with a parallel branch.
This distinguishes the remaining selected-cap problem from the universal
factory problem without changing the frozen target. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- The selected Case-A construction supplies the actual Body input
needed for the sibling lane's unrestricted ChildA no-go. In particular
the conditional bridge with the universal ChildA factory cannot establish
a non-vacuous positive-genus case on these guarded inputs. -/
theorem cdxUltra25_guarded_childAFactory_forces_noPar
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
    (hP2 : Extra05ESub25_ChildACapFactory) :
    IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) := by
  obtain ⟨G,Sel,_,⟨Body⟩⟩ :=
    cdxUltra25_exists_literal_body_of_initial_B_cores_closedLoc hFull probe hClear hClosed hB_core
  exact cdx25p1_childAFactory_forces_noPar Qv hLift hFull outCaps probe hε hεA
    S1 hClear.1 sep G Body hP2

/-- A guarded nonempty parallel-branch input itself rules out the
unrestricted original ChildA factory: no global P1 hypothesis is needed. -/
theorem cdxUltra25_guarded_childAFactory_false_of_par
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
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ¬ Extra05ESub25_ChildACapFactory :=
  fun hP2 => (cdxUltra25_guarded_childAFactory_forces_noPar hFull probe hε hεA
    hClear hClosed hB_core hP2).false x

#print axioms cdxUltra25_guarded_childAFactory_forces_noPar
#print axioms cdxUltra25_guarded_childAFactory_false_of_par
end Poincare4DModern.Core
