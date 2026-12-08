import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49B2_JointChildAChildBBody4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_53B2_SameBodyChildBPerPuncture4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D

/-! Unconditional closure of Root Slot #3 (`V0D04JointCaseAR2BV3AndChildB` in
`V0_03D_04_V15WitnessChainBridge4D.lean`) on ONE concrete selected wide Case-A body `D`
(on the original `(G, Sel)`), delivering BOTH `Nonempty (R2BSub25ChildAShellSpecV3 D.Body)`
AND `∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`! -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Joint `ChildA` (`R2BSub25ChildAShellSpecV3`) + `ChildB` (`CdxUltra25WideCoreEntryCap`)
on ONE concrete selected wide Case-A body `D`** (keeping the original `(G, Sel)`). -/
theorem cdx25B2_exists_joint_caseA_r2bV3_and_childB
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      ∀ x (j : Fin (D.B.branch x).g),
        CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j) := by
  obtain ⟨D, Room, hSpec, hJ⟩ :=
    cdx25B2_exists_joint_childA_and_childB_body Qv hLift hFull outCaps probe S1 hClear sep G Sel hCaseA
  exact ⟨D, hSpec, fun x j => cdx25B2_sameBody_childB_per_puncture hFull probe hClear D Room hJ x j⟩

/-- **UNCONDITIONAL CLOSURE OF ROOT SLOT #3 (`V0D04JointCaseAR2BV3AndChildB`)**! -/
theorem cdx25B2_v15_joint_caseA_r2bV3_and_childB : V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε _ _ S1 hClear sep G Sel hCaseA
  obtain ⟨D, hSpec, hChildB⟩ :=
    cdx25B2_exists_joint_caseA_r2bV3_and_childB η_fill Qv hLift hFull outCaps probe S1 hClear sep G Sel hCaseA
  exact ⟨G, Sel, D, hSpec, hChildB⟩

#print axioms cdx25B2_exists_joint_caseA_r2bV3_and_childB
#print axioms cdx25B2_v15_joint_caseA_r2bV3_and_childB

end Poincare4DModern.Core
