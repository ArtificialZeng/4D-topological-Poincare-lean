import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_14_UniversalFactoryCollapse4D

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Audit-only characterization of the input space; this is not a
replacement invariant or a new target in the final Poincare theorem. -/
def Cdx25p1AllSeparatedInputsNoPar : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        P1AStage4Stage1Clear ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) ,
        IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)

/-- Exact logical scope of the three original modular factories:
their conjunction holds precisely when all their separated-cap inputs
have empty parallel-branch index. In the reverse direction the empty
families are explicit, not geometrically constructed caps. -/
theorem cdx25p1_factory_triple_iff_all_separated_noPar :
    (Extra05ESub25_FingerShellBodies ∧ Extra05ESub25_ChildACapFactory ∧
      Extra05ESub25_ChildBCapFactory) ↔ Cdx25p1AllSeparatedInputsNoPar := by
  constructor
  · rintro ⟨hP1, hP2, _⟩
    intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep
    exact cdx25p1_P1_P2_force_noPar Qv hLift hFull outCaps probe hε hεA S1 hClear sep hP1 hP2
  · intro hNoPar
    have hP1 : Extra05ESub25_FingerShellBodies := by
      intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel
      have hEmpty := hNoPar η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep
      refine ⟨?_⟩
      constructor <;> intro x <;> exact (hEmpty.false x).elim
    have hP2 : Extra05ESub25_ChildACapFactory := by
      intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel Body
      have hEmpty := hNoPar η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep
      refine ⟨?_⟩
      constructor <;> intro x <;> exact (hEmpty.false x).elim
    exact ⟨hP1, hP2, cdx25p1_childBFactory_of_childAFactory hP2⟩

#print axioms Cdx25p1AllSeparatedInputsNoPar
#print axioms cdx25p1_factory_triple_iff_all_separated_noPar
end Poincare4DModern.Core
