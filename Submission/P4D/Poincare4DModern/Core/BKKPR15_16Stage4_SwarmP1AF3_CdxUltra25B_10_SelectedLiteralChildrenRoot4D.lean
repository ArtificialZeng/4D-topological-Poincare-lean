import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_30_SelectedWideDirectCapAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Literal ChildA and ChildB on the same selected tight body feed the
carrier-only assembly. This retains both framed attaching maps, not
merely equality of carrier sets. The joint leaf does not require a
provider on unrelated choices of generic families or bodies. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- A single selected wide body and the two literal cap packages on the
very same Body suffice. The full closed-local-fill guard does not enter
the transport from this joint witness to the frozen target. -/
def CdxUltra25BSelectedLiteralChildren
    (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop :=
  ∃ (G' : Cdx25p1CorridorGenericFamily sep') (Sel' : Extra05EPunctureSelection G'),
    (∀ p : S2BPuncIdx Sel', (Sel'.partner p.1 p.2).1.2.1.isRight = false) ∧
    ∃ D : CdxUltra25SelectedWideBodyData Sel',
      Nonempty (Extra05ESub25ChildAData D.Body) ∧ Nonempty (Extra05ESub25ChildBData D.Body)

/-- At the pointwise stage the body still exists without any assumption
on either of the children, under the compact selected-limit guard.
Independent providers for the two literal child families can be called
on that same witness. -/
theorem cdxUltra25B_round1_tight_literal_of_children
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hA : ∀ D : CdxUltra25SelectedWideBodyData Sel, Nonempty (Extra05ESub25ChildAData D.Body))
    (hB : ∀ D : CdxUltra25SelectedWideBodyData Sel, Nonempty (Extra05ESub25ChildBData D.Body)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨D⟩ := cdxUltra25_exists_selectedWideBodyData_limitClear hFull subset_union_right
    hClear.1 hClear.2.1 Sel hGuard hCaseA
  obtain ⟨A⟩ := hA D
  obtain ⟨B⟩ := hB D
  exact cdx25p1_round1_of_selected_children probe hClear.1 D A B

end Pointwise

def CdxUltra25BSelectedLiteralChildrenPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => CdxUltra25BSelectedLiteralChildren sep

theorem cdxUltra25B_sub25V3_on_selectedLiteralChildren :
    CdxUltra25BSub25V3OnChoice CdxUltra25BSelectedLiteralChildrenPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  obtain ⟨G,Sel,hCaseA,D,⟨A⟩,⟨B⟩⟩ := hReady
  exact cdx25p1_round1_of_selected_children probe hClear.1 D A B

theorem cdxUltra25B_sub2V3_of_joint_selectedLiteralChildren
    (h : CdxUltra25BSub24V3WithChoice CdxUltra25BSelectedLiteralChildrenPred) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_chosen_sep h cdxUltra25B_sub25V3_on_selectedLiteralChildren

theorem cdxUltra25B_hP1A_v3_of_joint_selectedLiteralChildren
    (h : CdxUltra25BSub24V3WithChoice CdxUltra25BSelectedLiteralChildrenPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_chosen_sep h cdxUltra25B_sub25V3_on_selectedLiteralChildren

/-- Permit the repair to choose the separated witness jointly with both
children. It is given only the existence of an admissible Sub2.4 output. -/
theorem cdxUltra25B_sub2V3_of_repair_selectedLiteralChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hRepair : CdxUltra25BPostSeparationChoice CdxUltra25BSelectedLiteralChildrenPred) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_joint_selectedLiteralChildren
    (cdxUltra25B_sub24_choice_of_post_separation h24 hRepair)

theorem cdxUltra25B_hP1A_v3_of_repair_selectedLiteralChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hRepair : CdxUltra25BPostSeparationChoice CdxUltra25BSelectedLiteralChildrenPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3
    (cdxUltra25B_sub2V3_of_repair_selectedLiteralChildren h24 hRepair)

#print axioms CdxUltra25BSelectedLiteralChildren
#print axioms cdxUltra25B_round1_tight_literal_of_children
#print axioms CdxUltra25BSelectedLiteralChildrenPred
#print axioms cdxUltra25B_sub25V3_on_selectedLiteralChildren
#print axioms cdxUltra25B_sub2V3_of_joint_selectedLiteralChildren
#print axioms cdxUltra25B_hP1A_v3_of_joint_selectedLiteralChildren
#print axioms cdxUltra25B_sub2V3_of_repair_selectedLiteralChildren
#print axioms cdxUltra25B_hP1A_v3_of_repair_selectedLiteralChildren
end Poincare4DModern.Core
