import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Guard-free carrier-only resolution with children on one selected
all-Case-A family. The exact literal F3-Sub2 can use this route without
assuming closed-local-fill clearance beyond its original hypotheses. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Only one chosen all-Case-A generic family and selection need a direct
child provider; no arbitrary literal-body factory or extra guard. -/
def CdxUltra25BSelectedDirectChildLeaf : Prop :=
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
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
        CdxUltra25BSelectedCaseA sep →
        ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
          (∀ (ρ : Qv.Q.S.κ → ℝ)
            (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
            (W : CdxUltra25WideGlobalPlan Sel V ρ)
            (GN : CdxUltra25WideGluedNeckAndOuterData W)
            (B : CdxUltra25WideBodyData GN), Nonempty (CdxUltra25WideDirectCaps B))

theorem cdxUltra25B_sub25V3_on_selected_caseA_direct
    (hChild : CdxUltra25BSelectedDirectChildLeaf) :
    CdxUltra25BSub25V3OnChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hCase
  obtain ⟨G,Sel,hCaseA,hChild'⟩ :=
    hChild η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep hCase
  exact cdxUltra25_round1_caseA_of_direct_child_provider (Sel := Sel) hFull probe hClear hCaseA hChild'

/-- Literal F3-Sub2 from selected relative B cores at Sub2.4 and only the
actual direct child geometries of the resulting Case-A construction. -/
theorem cdxUltra25B_sub2V3_of_relativeBCores_directChildren
    (h24 : CdxUltra25BSub24V3WithChoice CdxUltra25BRelativeBCoresPred)
    (hChild : CdxUltra25BSelectedDirectChildLeaf) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_chosen_sep (cdxUltra25B_sub24V3_choice_caseA_of_relativeBCores h24)
    (cdxUltra25B_sub25V3_on_selected_caseA_direct hChild)

theorem cdxUltra25B_hP1A_v3_of_relativeBCores_directChildren
    (h24 : CdxUltra25BSub24V3WithChoice CdxUltra25BRelativeBCoresPred)
    (hChild : CdxUltra25BSelectedDirectChildLeaf) : Poincare4DModern.Core.hP1A_v3 :=
  Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3
    (cdxUltra25B_sub2V3_of_relativeBCores_directChildren h24 hChild)

/-- A selected repair can be appended to the original Sub2.4 driver
without changing its existing internal geometry or pairings. -/
theorem cdxUltra25B_sub2V3_of_caseA_repair_directChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hRepair : CdxUltra25BPostSeparationChoice CdxUltra25BSelectedCaseAPred)
    (hChild : CdxUltra25BSelectedDirectChildLeaf) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_post_separation_choice h24 hRepair
    (cdxUltra25B_sub25V3_on_selected_caseA_direct hChild)

theorem cdxUltra25B_hP1A_v3_of_caseA_repair_directChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hRepair : CdxUltra25BPostSeparationChoice CdxUltra25BSelectedCaseAPred)
    (hChild : CdxUltra25BSelectedDirectChildLeaf) : Poincare4DModern.Core.hP1A_v3 :=
  Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3
    (cdxUltra25B_sub2V3_of_caseA_repair_directChildren h24 hRepair hChild)

#print axioms CdxUltra25BSelectedDirectChildLeaf
#print axioms cdxUltra25B_sub25V3_on_selected_caseA_direct
#print axioms cdxUltra25B_sub2V3_of_relativeBCores_directChildren
#print axioms cdxUltra25B_hP1A_v3_of_relativeBCores_directChildren
#print axioms cdxUltra25B_sub2V3_of_caseA_repair_directChildren
#print axioms cdxUltra25B_hP1A_v3_of_caseA_repair_directChildren
end Poincare4DModern.Core
