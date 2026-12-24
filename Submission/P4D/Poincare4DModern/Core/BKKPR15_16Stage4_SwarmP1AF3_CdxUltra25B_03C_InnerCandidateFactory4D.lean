import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03B_InnerHalfSep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_07_DirectChildChoice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Connect the concrete relative inner-half cap replacement to the
existential Sub2.4/Sub2.5 handoff without imposing a condition on the
particular separating witness returned by the ordinary Sub2.4 factory. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

/-- The remaining relative inner-half candidate geometry, comprising the
six precise conditions from the B-side replacement theorem. -/
def CdxUltra25BInnerCandidateGeom
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop :=
  ∃ C : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      SmoothCap4D (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) x),
    (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (p : StandardHandle),
      x.2.1.isRight = true → (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (C x).disc.framing p = (extra05E_sub25_initCap sep x).disc.framing p) ∧
    (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), x.2.1.isRight = true →
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (C x).disc.framing)) ∧
    (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      x.2.1.isRight = true → ‖(u : Euc 2)‖ < 1 / 2 →
      (C x).disc.core u ∉ extra05E_sub25_Zopen Qv S1) ∧
    (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      x.2.1.isRight = true → ‖(u : Euc 2)‖ < 1 / 2 →
      (C x).disc.core u ∉ extra05E_sub25_Zcore sep x) ∧
    (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (C x).disc.core u = (C y).disc.core v → (x,u) = (y,v)) ∧
    (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ →
      (C x).disc.core u ≠ (extra05E_sub25_initCap sep y).disc.core v)

end Pointwise

/-- Given mere existence of an admissible separating witness, choose one
witness with an inner-half B-cap candidate family. The returned witness
need not be the one supplied by the original Sub2.4 construction. -/
def CdxUltra25BInnerCandidateFactory : Prop :=
  CdxUltra25BPostSeparationChoice
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => CdxUltra25BInnerCandidateGeom sep)

/-- The inner-half candidate factory is sufficient to remove all Case-B
targets at the actual existential handoff, rather than for a fixed
arbitrary separating witness. -/
theorem cdxUltra25B_postSeparation_caseA_of_inner_candidate
    (hFactory : CdxUltra25BInnerCandidateFactory) :
    CdxUltra25BPostSeparationChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc S1 hSep
  obtain ⟨sep,C,hCol,hSmall,hInnerOpen,hInnerCore,hInj,hIO⟩ :=
    hFactory η_fill Qv hLift hFull oc S1 hSep
  obtain ⟨sep',_,G,Sel,hSel⟩ :=
    cdxUltra25B_exists_caseA_relative_B sep C hCol hSmall hInnerOpen hInnerCore hFull hInj hIO
  exact ⟨sep',G,Sel,fun p => hSel p.1 p.2⟩

/-- Direct frozen-target reduction with three explicitly separated
remaining inputs: ordinary Sub2.4, the relative inner candidate geometry,
and the chosen all-Case-A Round-1 child/body resolution. -/
theorem cdxUltra25B_hP1A_of_inner_candidate_factory
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hFactory : CdxUltra25BInnerCandidateFactory)
    (h25 : CdxUltra25BSub25V3OnChoice CdxUltra25BSelectedCaseAPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_of_post_separation_choice h24
    (cdxUltra25B_postSeparation_caseA_of_inner_candidate hFactory) h25


/-- The carrier-only path resolves the literal F3-Sub2 from the same
relative candidate factory and the direct child geometry, without a
closed-local-fill guard outside the original frozen statement. -/
theorem cdxUltra25B_sub2V3_of_inner_candidate_directChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hFactory : CdxUltra25BInnerCandidateFactory)
    (hChild : CdxUltra25BSelectedDirectChildLeaf) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_caseA_repair_directChildren h24
    (cdxUltra25B_postSeparation_caseA_of_inner_candidate hFactory) hChild

theorem cdxUltra25B_hP1A_of_inner_candidate_directChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hFactory : CdxUltra25BInnerCandidateFactory)
    (hChild : CdxUltra25BSelectedDirectChildLeaf) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_caseA_repair_directChildren h24
    (cdxUltra25B_postSeparation_caseA_of_inner_candidate hFactory) hChild

#print axioms CdxUltra25BInnerCandidateGeom
#print axioms CdxUltra25BInnerCandidateFactory
#print axioms cdxUltra25B_postSeparation_caseA_of_inner_candidate
#print axioms cdxUltra25B_hP1A_of_inner_candidate_factory
#print axioms cdxUltra25B_sub2V3_of_inner_candidate_directChildren
#print axioms cdxUltra25B_hP1A_of_inner_candidate_directChildren
end Poincare4DModern.Core
