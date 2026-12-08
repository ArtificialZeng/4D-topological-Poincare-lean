import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_56_WideTaperReady4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_57_ActualCarrierBaseTurn4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D

/-! After the positive-genus obstruction on SpecV2, use the new SpecV3
tracking proposition. The underlying direct ChildB construction does
not depend on any ChildA spec. The joint version preserves the single
actual chosen body and avoids a universal selected-body provider. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
def Cdx25BSelectedWideIncomingProviderV3 : Prop :=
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
          (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∀ (D : CdxUltra25SelectedWideBodyData Sel),
            R2BSub25ChildAShellSpecV3 D.Body →
            ∀ x (j : Fin (D.B.branch x).g),
              ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
                (⋃ y, (D.B.branch y).bodyEnv) (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1)
                (d : ℝ), Cdx25BWideExitReady D.B x j Sph d ∧
                Cdx25BWideIncomingCorridor D.B x j Sph d


def Cdx25BJointWideIncomingProviderV3 : Prop :=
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
          (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∃ (G' : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel' : Extra05EPunctureSelection G')
            (D : CdxUltra25SelectedWideBodyData Sel'),
            Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
            ∀ x (j : Fin (D.B.branch x).g),
              ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
                (⋃ y, (D.B.branch y).bodyEnv) (s2bParBranchTorusIdx (Sel'.partner x ((D.B.branch x).puncEquiv j)).1).1)
                (d : ℝ), Cdx25BWideExitReady D.B x j Sph d ∧
                Cdx25BWideIncomingCorridor D.B x j Sph d


theorem cdx25B_v15_childB_of_selected_incoming
    (hIncoming : Cdx25BSelectedWideIncomingProviderV3) :
    V0D04SelectedCaseAChildBOnWideBodyV3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel hCaseA D Spec x j
  obtain ⟨Sph,d,hExit,hAnn⟩ :=
    hIncoming η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA D Spec x j
  exact cdx25B_wide_coreEntry_of_incoming D.B x j Sph hExit hAnn

theorem cdx25B_v15_joint_of_selected_incoming
    (hIncoming : Cdx25BJointWideIncomingProviderV3) :
    V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel hCaseA
  obtain ⟨G',Sel',D,hSpec,hIn⟩ :=
    hIncoming η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA
  refine ⟨G',Sel',D,hSpec,fun x j => ?_⟩
  obtain ⟨Sph,d,hExit,hAnn⟩ := hIn x j
  exact cdx25B_wide_coreEntry_of_incoming D.B x j Sph hExit hAnn

#print axioms cdx25B_v15_childB_of_selected_incoming
#print axioms cdx25B_v15_joint_of_selected_incoming
end Poincare4DModern.Core
