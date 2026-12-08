import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_38_SelectedCoreEntryAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52B_OutCorTargetNecessity4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_03_V14WitnessChainBridge4D

/-! Audit the exact newly staged V14 witness chain. Its intermediate
V2 record permits only empty selected punctures; hence its ChildB
slot alone is vacuous. A genuine corrected chain packages literal
ChildA and direct ChildB on one selected body, without that record. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Audit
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
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

theorem cdx25p1_selectedWide_specV2_empty_punc
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Spec : R2BSub25ChildAShellSpecV2 D.Body) :
    IsEmpty (S2BPuncIdx Sel) :=
  ⟨fun p => cdx25p1_selectedWide_no_specV2 D p ⟨Spec⟩⟩

/-- The old V2 record cannot inhabit a selected body on any input
whose independent crossing slab forces positive genus, even when a
different generic family and a different selection are chosen. -/
theorem cdx25p1_crossingSlab_no_specV2
    (Body : Extra05ESub25BodyData G)
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hne : x ≠ y)
    (H : CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y) :
    ¬ Nonempty (R2BSub25ChildAShellSpecV2 Body) := by
  rintro ⟨Spec⟩
  rcases cdxUltra25_crossingSlab_forces_genus sep G Body hne H with hx | hy
  · exact cdx25p1_childA_specV2_no_positive_genus Body Spec x ⟨0,hx⟩
  · exact cdx25p1_childA_specV2_no_positive_genus Body Spec y ⟨0,hy⟩

/-- Exact V14 Slot 3 obstruction on an admitted crossing-slab input.
The crossing condition must itself be realized on an admitted input
before this can be used as a refutation without additional premises. -/
theorem cdx25p1_v14_slot3_obstruction_of_crossing
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hne : x ≠ y)
    (H : CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y) :
    ¬ V0D03CaseABodyWithR2BChildASpecV2 := by
  intro h
  obtain ⟨G',Sel',_,D,hSpec⟩ := h η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA
  exact cdx25p1_crossingSlab_no_specV2 D.Body hne H hSpec

end Audit

/-- Literal V14 Slot 4 is inhabited for an EMPTY reason: its antecedent
V2 certificate forces every wide-body genus to be zero. This is an
audit, not a meridian-cap construction. It must not count as progress
toward positive-genus ChildB. -/
theorem cdx25p1_v14_slot4_vacuous_due_specV2 :
    V0D03SelectedCaseAChildBOnWideBody := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel hCaseA D Spec x j
  exact (cdx25p1_selectedWide_specV2_empty_punc D Spec).false ⟨x,(D.B.branch x).puncEquiv j⟩ |>.elim

/-- The two older existential V14 forms have exactly the same burden:
the purported independent meridian slot supplies no genuine cap. -/
theorem cdx25p1_v14_joint_iff_body_due_specV2 :
    V0D03JointCaseAR2BAndChildB ↔ V0D03CaseABodyWithR2BChildASpecV2 := by
  constructor
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel hCaseA
    obtain ⟨G',Sel',D,⟨Spec⟩,_⟩ := h η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA
    refine ⟨G',Sel',fun p => (cdx25p1_selectedWide_specV2_empty_punc D Spec).false p |>.elim,D,⟨Spec⟩⟩
  · intro h
    exact v0d03_jointCaseAR2BAndChildB_of_bodyR2B_and_childB h cdx25p1_v14_slot4_vacuous_due_specV2

/-- Corrected joint constructive witness-chain obligation. The chosen
body carries its ACTUAL complete longitude cap and its direct meridian
core/entry caps, not an unnecessarily universal collar certificate.
This accepts either the path-specific taper constructor or the direct
Case-A taper of another lane. -/
def Cdx25p1JointCaseAChildren : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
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
          (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∃ (G' : Cdx25p1CorridorGenericFamily sep) (Sel' : Extra05EPunctureSelection G')
            (D : CdxUltra25SelectedWideBodyData Sel'),
            Nonempty (Extra05ESub25ChildAData D.Body) ∧
            ∀ x (j : Fin (D.B.branch x).g),
              CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)

/-- Same joint obligation but with the concrete corrected path witness
as the longitude input, which is enough to obtain the actual ChildA. -/
def Cdx25p1JointCaseAPathAndChildB : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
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
          (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∃ (G' : Cdx25p1CorridorGenericFamily sep) (Sel' : Extra05EPunctureSelection G')
            (D : CdxUltra25SelectedWideBodyData Sel'),
            Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
            ∀ x (j : Fin (D.B.branch x).g),
              CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)

theorem cdx25p1_jointCaseAChildren_of_path
    (h : Cdx25p1JointCaseAPathAndChildB) : Cdx25p1JointCaseAChildren := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel hCaseA
  obtain ⟨G',Sel',D,⟨Spec⟩,hB⟩ := h η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA
  exact ⟨G',Sel',D,
    cdx25p1_childA_of_pathSpec Qv hLift hFull outCaps probe hε hεA S1 hClear.1.1 sep G' D.Body Spec,hB⟩

/-- Exact repair of the V14 witness-chain assembly, keeping its actual
ClosedLoc and Stage-aware Case-A choice and its frozen final goal. -/
theorem cdx25p1_sub25ClosedLoc_of_jointCaseAChildren
    (hJoint : Cdx25p1JointCaseAChildren) :
    CdxUltra25BSub25ClosedLocOnChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep hSelA
  obtain ⟨G,Sel,hCaseA⟩ := hSelA
  obtain ⟨G',Sel',D,⟨A⟩,hB⟩ := hJoint η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA
  exact cdxUltra25_round1_of_wide_coreEntry probe hClear.1.1 D.B (cdx25p1_selected_childA_coreEntry D A) hB

theorem cdx25p1_hP1A_v3_of_narrowShell_jointCaseAChildren
    (h24 : Sub24NarrowShellStepC_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : Cdx25p1JointCaseAChildren) : Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_closedLoc_choice
    (v0d03_sub24ClosedLoc_caseAChoice (sub24_v3_closedLoc_of_narrowShellStepC h24) hCaseA)
    (cdx25p1_sub25ClosedLoc_of_jointCaseAChildren hJoint)

theorem cdx25p1_hP1A_v3_of_narrowShell_jointCaseAPathAndChildB
    (h24 : Sub24NarrowShellStepC_ClosedLoc)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : Cdx25p1JointCaseAPathAndChildB) : Poincare4DModern.Core.hP1A_v3 :=
  cdx25p1_hP1A_v3_of_narrowShell_jointCaseAChildren h24 hCaseA
    (cdx25p1_jointCaseAChildren_of_path hJoint)

#print axioms cdx25p1_selectedWide_specV2_empty_punc
#print axioms cdx25p1_crossingSlab_no_specV2
#print axioms cdx25p1_v14_slot3_obstruction_of_crossing
#print axioms cdx25p1_v14_slot4_vacuous_due_specV2
#print axioms cdx25p1_v14_joint_iff_body_due_specV2
#print axioms cdx25p1_jointCaseAChildren_of_path
#print axioms cdx25p1_sub25ClosedLoc_of_jointCaseAChildren
#print axioms cdx25p1_hP1A_v3_of_narrowShell_jointCaseAChildren
#print axioms cdx25p1_hP1A_v3_of_narrowShell_jointCaseAPathAndChildB
end Poincare4DModern.Core
