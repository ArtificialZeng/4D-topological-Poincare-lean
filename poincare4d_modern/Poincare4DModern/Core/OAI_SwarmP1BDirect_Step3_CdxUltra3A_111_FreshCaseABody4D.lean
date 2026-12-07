import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_110_ClosedLocSub25Root4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedBodyLimit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_InitialNoHitClosure4D

/-!
# Fresh separated-cap witness and actual Case-A body for Sub2.5

The output V0Round1WitnessV3 does not depend on the supplied separated
cap witness. Thus the solver may replace its parallel B caps through a
fresh separated packet, rather than trying to remove intersections
inside the arbitrarily fixed original framing ranges. The actual
selected Case-A body constructor already gives the literal frozen body
from that fresh witness and the closed-local-fill Stage-1 guard.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Fresh initial B-core injectivity, rather than injectivity of the
arbitrarily supplied separated cap family. The complete fresh packet
must still meet every original separation and validity field. -/
def CdxUltra3ASub25FreshBCores : Prop :=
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
        V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 →
        ∃ sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
          ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
            x.2.1.isRight = true → y.2.1.isRight = true →
            (extra05E_sub25_initCap sep' x).disc.core u =
              (extra05E_sub25_initCap sep' y).disc.core v → (x,u) = (y,v)

/-- More generally suffice a fresh separated-cap packet with an actual
selected Case-A generic family. No assertion on the original packet's
initial B cores is imposed. -/
def CdxUltra3ASub25FreshCaseASelection : Prop :=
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
        V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 →
        ∃ sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
          ∃ G : Extra05EGenericCapFamily
            (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep'.hG_eq))
            (extra05E_sub25_initCap sep') P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep'),
            ∃ Sel : Extra05EPunctureSelection G,
              ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false

theorem cdxUltra3A_sub25FreshCaseASelection_of_freshBCores
    (h : CdxUltra3ASub25FreshBCores) : CdxUltra3ASub25FreshCaseASelection := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep
  obtain ⟨sep',hB⟩ := h η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep
  obtain ⟨G,Sel,hSel⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB
  exact ⟨sep',G,Sel,fun p => hSel p.1 p.2⟩

/-- Only the actual selected wide geometry needs simultaneous ChildA and
ChildB data. This avoids the unrestricted abstract-body factory. -/
def CdxUltra3ASub25SelectedChildren : Prop :=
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
        V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily
            (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∀ D : CdxUltra25SelectedWideBodyData Sel,
            Nonempty (Extra05ESub25ChildAData D.Body × Extra05ESub25ChildBData D.Body)

theorem cdxUltra3A_sub25ClosedLoc_of_freshCaseA_selectedChildren
    (hSel : CdxUltra3ASub25FreshCaseASelection)
    (hChild : CdxUltra3ASub25SelectedChildren) :
    CdxUltra3ASub25ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep
  obtain ⟨sep',G,Sel,hA⟩ := hSel η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep
  exact cdxUltra25_round1_of_selectedLimit_and_selectedChildren hFull probe hClear.1 Sel
    (cdxUltra25_selectedLimitClear_of_closedLoc Sel hClear.2)
    hA (hChild η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep' G Sel hA)

theorem cdxUltra3A_hP1A_v3_of_restore_freshBCores_selectedChildren
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hB : CdxUltra3ASub25FreshBCores)
    (hChild : CdxUltra3ASub25SelectedChildren) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra3A_hP1A_v3_of_restore_sub25ClosedLoc hRestore
    (cdxUltra3A_sub25ClosedLoc_of_freshCaseA_selectedChildren
      (cdxUltra3A_sub25FreshCaseASelection_of_freshBCores hB) hChild)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_sub25FreshCaseASelection_of_freshBCores
#print axioms Poincare4DModern.Core.cdxUltra3A_sub25ClosedLoc_of_freshCaseA_selectedChildren
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1A_v3_of_restore_freshBCores_selectedChildren
