import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_13_AnyABranchNoGo4D

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Under the exact universal P2 factory, P3 follows only by the
absence of any admissible parallel branches on an input Body. This
logical implication is not a construction of meridian top caps. -/
theorem cdx25p1_childBFactory_of_childAFactory
    (hP2 : Extra05ESub25_ChildACapFactory) :
    Extra05ESub25_ChildBCapFactory := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel Body
  let hEmpty := cdx25p1_childAFactory_forces_noPar Qv hLift hFull outCaps probe hε hεA
    S1 hClear sep G Body hP2
  refine ⟨?_⟩
  constructor <;> intro x <;> exact (hEmpty.false x).elim

section FinalTest
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
  (hLift : SwarmCliffordModelLiftEq_v5 Qv)
  (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
  (outCaps : Sub24OutwardCaps Qv hLift)
  (probe : Sub24ForeignBaseProbe Qv hLift)
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
  (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
  (hClear : P1AStage4Stage1Clear ε
    (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
  (Sel : Extra05EPunctureSelection G)
  (Body : Extra05ESub25BodyData G)

include hFull probe hε hεA hClear

/-- If P1 and P2 both hold, every admissible separated-cap input has no
parallel torus. The generic family and selection are supplied by the
existing unconditional Step 1 theorem, not extra hypotheses. -/
theorem cdx25p1_P1_P2_force_noPar
    (hP1 : Extra05ESub25_FingerShellBodies)
    (hP2 : Extra05ESub25_ChildACapFactory) :
    IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) := by
  obtain ⟨G', ⟨Sel'⟩⟩ := extra05E_sub25_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
  obtain ⟨Body'⟩ := hP1 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G' Sel'
  exact cdx25p1_childAFactory_forces_noPar Qv hLift hFull outCaps probe hε hεA S1 hClear sep G' Body' hP2

/-- Hence an admitted separated-cap input with an actual parallel torus
is a witness to the failure of at least one of the two universal interfaces. -/
theorem cdx25p1_P1_P2_incompatible_of_par
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ¬ (Extra05ESub25_FingerShellBodies ∧ Extra05ESub25_ChildACapFactory) := by
  rintro ⟨hP1, hP2⟩
  exact (cdx25p1_P1_P2_force_noPar Qv hLift hFull outCaps probe hε hεA S1 hClear sep hP1 hP2).false x

end FinalTest
#print axioms cdx25p1_childBFactory_of_childAFactory
#print axioms cdx25p1_P1_P2_force_noPar
#print axioms cdx25p1_P1_P2_incompatible_of_par
end Poincare4DModern.Core
