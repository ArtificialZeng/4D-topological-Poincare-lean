import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A modular quantifier seam for a post-separation repair. The existing
Sub2.4 output need only be nonempty; the repair may choose an entirely
different legal separated witness, and the final constructor is run only
on that chosen witness. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Input to a postprocessing repair is existence of a legal separation,
not a universally prescribed separating family. -/
def CdxUltra25BPostSeparationChoice (Ready : CdxUltra25BSepPredicate) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Sub24OutwardCaps Qv hLift) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) →
      ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
        Ready η_fill Qv hLift oc S1 sep

/-- Upgrade the ordinary Sub2.4 leaf without redoing its slab pairings
or strengthening its returning function. -/
theorem cdxUltra25B_sub24_choice_of_post_separation
    {Ready : CdxUltra25BSepPredicate}
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hRepair : CdxUltra25BPostSeparationChoice Ready) :
    CdxUltra25BSub24V3WithChoice Ready := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hCl,hW,hC,build⟩ := h24 η_fill Qv hLift hFull oc probe
  refine ⟨Z,hCl,hW,hC,?_⟩
  intro ε hε hεA S1 hClear F pair Zsl hZcl hZdisj hDisc
  exact hRepair η_fill Qv hLift hFull oc S1
    (build hε hεA S1 hClear pair Zsl hZcl hZdisj hDisc)

/-- Exact frozen V3 F3-Sub2 follows from the unchanged Sub2.4 leaf,
a post-separation choice, and resolution on that chosen witness alone. -/
theorem cdxUltra25B_sub2V3_of_post_separation_choice
    {Ready : CdxUltra25BSepPredicate}
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hRepair : CdxUltra25BPostSeparationChoice Ready)
    (h25 : CdxUltra25BSub25V3OnChoice Ready) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_chosen_sep (cdxUltra25B_sub24_choice_of_post_separation h24 hRepair) h25

theorem cdxUltra25B_hP1A_of_post_separation_choice
    {Ready : CdxUltra25BSepPredicate}
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hRepair : CdxUltra25BPostSeparationChoice Ready)
    (h25 : CdxUltra25BSub25V3OnChoice Ready) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_chosen_sep (cdxUltra25B_sub24_choice_of_post_separation h24 hRepair) h25

/-- Compose a no-parallel separated restoration with an existential
postprocessing choice. This keeps the closed-local-fill route available. -/
def CdxUltra25BOrdinaryRestore : Prop :=
  CdxUltra25BRestoreWithChoice (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)

theorem cdxUltra25B_restore_choice_of_post_separation
    {Ready : CdxUltra25BSepPredicate}
    (hRestore : CdxUltra25BOrdinaryRestore)
    (hRepair : CdxUltra25BPostSeparationChoice Ready) :
    CdxUltra25BRestoreWithChoice Ready := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc S1 noPar
  obtain ⟨sep,_⟩ := hRestore η_fill Qv hLift hFull oc S1 noPar
  exact hRepair η_fill Qv hLift hFull oc S1 ⟨sep⟩

/-- The closed-local-fill root consumes only the chosen relative B cores
and the matching child leaf: ordinary restoration is separately enough
to start the postprocessing. -/
theorem cdxUltra25B_hP1A_of_restore_repair_matched_children
    (hRestore : CdxUltra25BOrdinaryRestore)
    (hRepair : CdxUltra25BPostSeparationChoice CdxUltra25BRelativeBCoresPred)
    (hChildren : CdxUltra25BSelectedMatchedChildLeaf) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_restore_relativeBCores_and_matched_children
    (cdxUltra25B_restore_choice_of_post_separation hRestore hRepair) hChildren

#print axioms CdxUltra25BPostSeparationChoice
#print axioms cdxUltra25B_sub24_choice_of_post_separation
#print axioms cdxUltra25B_sub2V3_of_post_separation_choice
#print axioms cdxUltra25B_hP1A_of_post_separation_choice
#print axioms CdxUltra25BOrdinaryRestore
#print axioms cdxUltra25B_restore_choice_of_post_separation
#print axioms cdxUltra25B_hP1A_of_restore_repair_matched_children
end Poincare4DModern.Core
