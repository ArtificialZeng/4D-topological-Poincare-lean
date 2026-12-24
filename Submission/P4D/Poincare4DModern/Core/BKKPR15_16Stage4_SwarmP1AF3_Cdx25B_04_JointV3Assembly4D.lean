import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_02_PointwiseRound1Assembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A joint existential interface for the frozen V3 target. Neither ChildA nor
ChildB is required to exist for a body not chosen by the construction. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The exact literal body and children are constructed together, retaining
the stronger Stage-1 clearance data. This interface also allows exterior
corridor bodies which need not be pinched shells. -/
def Cdx25BJointBodyCapsFactory : Prop :=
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
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
          Extra05EPunctureSelection G →
          ∃ Body : Extra05ESub25BodyData G,
            Nonempty (Extra05ESub25ChildAData Body) ∧ Nonempty (Extra05ESub25ChildBData Body)

/-- Concrete pinched-shell route: the body with ChildA and the full original
S31C corridor certificate is jointly chosen. -/
def Cdx25BConcreteBodyAFactory : Prop :=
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
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
          Extra05EPunctureSelection G →
          ∃ Body : Extra05ESub25BodyData G,
            Nonempty (Extra05ESub25ChildAData Body) ∧ Nonempty (S31CSub25ConcreteShellBodySpec Body)


theorem cdx25B_sub25V3_of_joint_factory
    (hJoint : Cdx25BJointBodyCapsFactory) :
    V0Sub2_5_Stage2GropeResolution_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep
  obtain ⟨G, ⟨Sel⟩⟩ := extra05E_sub25_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
  obtain ⟨Body, ⟨chA⟩, ⟨chB⟩⟩ :=
    hJoint η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
  exact cdx25B_round1_of_joint_data probe hClear.1 Body chA chB

/-- The original three-piece interface implies the joint one, but the direct
assembly does not require constructing caps on unrelated Body values. -/
theorem cdx25B_joint_factory_of_literal_pieces
    (hP1 : Extra05ESub25_FingerShellBodies)
    (hP2 : Extra05ESub25_ChildACapFactory)
    (hP3 : Extra05ESub25_ChildBCapFactory) :
    Cdx25BJointBodyCapsFactory := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel
  obtain ⟨Body⟩ := hP1 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G Sel
  exact ⟨Body, hP2 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G Sel Body,
    hP3 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G Sel Body⟩

/-- Assemble the selected concrete shell route, with the ownProbe witness
extracted from the literal V3 Stage-1 clearance. -/
theorem cdx25B_joint_factory_of_concrete
    (hBA : Cdx25BConcreteBodyAFactory)
    (hDual : S31CSub25DualSpherePiece)
    (hTube : S31CSub25MeridianTubePiece) :
    Cdx25BJointBodyCapsFactory := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel
  obtain ⟨ownProbe, hOwn⟩ := hClear.2.2.2
  obtain ⟨Body, hA, ⟨Spec⟩⟩ := hBA η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
  exact ⟨Body, hA, s31c_sub25_childB_of_pieces hDual hTube Qv hLift hFull outCaps ownProbe S1 hOwn sep G Body Spec⟩

theorem cdx25B_sub25V3_of_concrete
    (hBA : Cdx25BConcreteBodyAFactory)
    (hDual : S31CSub25DualSpherePiece)
    (hTube : S31CSub25MeridianTubePiece) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  cdx25B_sub25V3_of_joint_factory (cdx25B_joint_factory_of_concrete hBA hDual hTube)

#print axioms cdx25B_sub25V3_of_joint_factory
#print axioms cdx25B_joint_factory_of_literal_pieces
#print axioms cdx25B_joint_factory_of_concrete
#print axioms cdx25B_sub25V3_of_concrete
end Poincare4DModern.Core
