import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Separate concrete ChildA/ChildB leaves quantified only over
certified tight selected wide geometry. Both consume the same body.
The closed-local-fill route supplies the compact limit guard; the
literal V3 route records just that selected guard explicitly. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- This concrete provider ranges over actual selected tight geometric
certificates, not arbitrary abstract literal bodies. -/
def CdxUltra25BSelectedLiteralChildFactory (isB : Bool) : Prop :=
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
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          cdxUltra25_selectedLimitClear Sel →
          ∀ D : CdxUltra25SelectedWideBodyData Sel,
            if isB then Nonempty (Extra05ESub25ChildBData D.Body)
            else Nonempty (Extra05ESub25ChildAData D.Body)

abbrev CdxUltra25BSelectedLiteralChildAFactory := CdxUltra25BSelectedLiteralChildFactory false
abbrev CdxUltra25BSelectedLiteralChildBFactory := CdxUltra25BSelectedLiteralChildFactory true

section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}

def CdxUltra25BGuardedCaseA
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop :=
  ∃ (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G),
    (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
    cdxUltra25_selectedLimitClear Sel

theorem cdxUltra25B_guardedCaseA_of_closedLoc
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (hClosed : V0Stage1ClosedLocalFillClear S1) (hCase : CdxUltra25BSelectedCaseA sep) :
    CdxUltra25BGuardedCaseA sep := by
  obtain ⟨G,Sel,hSel⟩ := hCase
  exact ⟨G,Sel,hSel,cdxUltra25_selectedLimitClear_of_closedLoc hClosed⟩

/-- Retain the same selected family, tight body and literal children.
This is a joint existential certificate, with neither an arbitrary
Body factory nor any additional body-existence input. -/
theorem cdxUltra25B_literalChildren_of_guardedCaseA
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (hCase : CdxUltra25BGuardedCaseA sep) :
    CdxUltra25BSelectedLiteralChildren sep := by
  obtain ⟨G,Sel,hSel,hGuard⟩ := hCase
  obtain ⟨D⟩ := cdxUltra25_exists_selectedWideBodyData_limitClear hFull subset_union_right
    hClear.1 hClear.2.1 Sel hGuard hSel
  exact ⟨G,Sel,hSel,D,
    hA η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hSel hGuard D,
    hB η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hSel hGuard D⟩

end Pointwise

def CdxUltra25BGuardedCaseAPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => CdxUltra25BGuardedCaseA sep

theorem cdxUltra25B_sub25V3_on_guardedCaseA_literalChildren
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) :
    CdxUltra25BSub25V3OnChoice CdxUltra25BGuardedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  exact cdxUltra25B_sub25V3_on_selectedLiteralChildren η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep
    (cdxUltra25B_literalChildren_of_guardedCaseA hA hB hFull probe hε hεA hClear hReady)

theorem cdxUltra25B_sub2V3_of_guardedCaseA_literalChildren
    (h24 : CdxUltra25BSub24V3WithChoice CdxUltra25BGuardedCaseAPred)
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_chosen_sep h24 (cdxUltra25B_sub25V3_on_guardedCaseA_literalChildren hA hB)

theorem cdxUltra25B_hP1A_v3_of_guardedCaseA_literalChildren
    (h24 : CdxUltra25BSub24V3WithChoice CdxUltra25BGuardedCaseAPred)
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) : Poincare4DModern.Core.hP1A_v3 :=
  Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3
    (cdxUltra25B_sub2V3_of_guardedCaseA_literalChildren h24 hA hB)

/-- Under the closed-local-fill Stage-1 route, the selected limit guard
is automatic. This theorem consumes only the two literal child leaves
on a selected all-Case-A family. -/
theorem cdxUltra25B_sub25ClosedLoc_on_selectedCaseA_literalChildren
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) :
    CdxUltra25BSub25ClosedLocOnChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  exact cdxUltra25B_sub25V3_on_selectedLiteralChildren η_fill Qv hLift hFull oc probe hε hεA S1 hClear.1 sep
    (cdxUltra25B_literalChildren_of_guardedCaseA hA hB hFull probe hε hεA hClear.1
      (cdxUltra25B_guardedCaseA_of_closedLoc hClear.2 hReady))

theorem cdxUltra25B_sub2ClosedLoc_of_restore_relativeBCores_literalChildren
    (hRestore : CdxUltra25BRestoreWithChoice CdxUltra25BRelativeBCoresPred)
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2ClosedLoc_of_chosen_sep
    (cdxUltra25B_sub24ClosedLoc_of_restore_choice
      (cdxUltra25B_restore_choice_caseA_of_relativeBCores hRestore))
    (cdxUltra25B_sub25ClosedLoc_on_selectedCaseA_literalChildren hA hB)

theorem cdxUltra25B_hP1A_v3_of_restore_relativeBCores_literalChildren
    (hRestore : CdxUltra25BRestoreWithChoice CdxUltra25BRelativeBCoresPred)
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) : Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_sub2ClosedLoc
    (cdxUltra25B_sub2ClosedLoc_of_restore_relativeBCores_literalChildren hRestore hA hB)

#print axioms CdxUltra25BSelectedLiteralChildFactory
#print axioms CdxUltra25BSelectedLiteralChildAFactory
#print axioms CdxUltra25BSelectedLiteralChildBFactory
#print axioms CdxUltra25BGuardedCaseA
#print axioms cdxUltra25B_guardedCaseA_of_closedLoc
#print axioms cdxUltra25B_literalChildren_of_guardedCaseA
#print axioms CdxUltra25BGuardedCaseAPred
#print axioms cdxUltra25B_sub25V3_on_guardedCaseA_literalChildren
#print axioms cdxUltra25B_sub2V3_of_guardedCaseA_literalChildren
#print axioms cdxUltra25B_hP1A_v3_of_guardedCaseA_literalChildren
#print axioms cdxUltra25B_sub25ClosedLoc_on_selectedCaseA_literalChildren
#print axioms cdxUltra25B_sub2ClosedLoc_of_restore_relativeBCores_literalChildren
#print axioms cdxUltra25B_hP1A_v3_of_restore_relativeBCores_literalChildren
end Poincare4DModern.Core
