import Poincare4DModern.Core.OAI_A8_ThreeLevelP1CBridge4D
import Poincare4DModern.Core.OAI_A8_ThreeLevelNonVacuity4D

/-!
# Acceptance file for Task W2-A8 Continuation 1 (3-Level Partial OAI Tower Family & P1C Input Bridge)

Exports:
- `Poincare4DModern.Accept.a8b_closed : Poincare4DModern.Core.A8ThreeLevelTowerFamilyProducer`:
  Produces the exact 5-hypothesis 3-level `[.uncapped, .uncapped, .partiallyCapped]` OAI
  `TowerFamily I V` input of `P1CSecondLayerSeparated` inside the `ε_T`-control-small region from
  A9's 2-level body realizations (`OAIBodyStagesWithOutletDisks_A8`), P1B's balanced separated
  first-layer caps (`V3BalancedCoreCaps Q`), A8's local kinky-stage gluing
  (`kinkyDisc_oai_stage_in_outletDisk_open_A8`), P1B's compiled `exists_secondLayer_controlledFills`,
  and root dual spheres `Q.dual` transported via `A8SecondLayerFillChartExtension`.
- `Poincare4DModern.Accept.a8b_p1c_to_inwardCharts`:
  Exact type-level composition with `P1CSecondLayerSeparated` producing pairwise-disjoint 4-level
  `OAIInwardTowerChart M`s (`HasLevels Tower.cappingPattern`).
- `Poincare4DModern.Accept.a8b_prepared_to_inwardCharts`:
  Exact type-level composition with P1C's unconditional Decision-15
  `P1CPreparedRootTorusGeometry.exists_cappingPattern` producing pairwise-disjoint 4-level
  `OAIInwardTowerChart M`s (`HasLevels Tower.cappingPattern`).
- `Poincare4DModern.Accept.a8b_nonvacuous`:
  Concrete positive-genus Decision 8/9 non-vacuity witness (`Nonempty G.Terminal` at all 3 levels!)
  inhabiting ALL FIVE hypotheses of `P1CSecondLayerSeparated`, P1C's `P1CPreparedRootTorusGeometry G`,
  and producing an unconditional 4-level `OAIInwardTowerChart complexTwoSpace`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Accept

open Poincare4DModern.Core
open OAI.DifferentialTopology.Handles

theorem a8b_closed : Poincare4DModern.Core.A8ThreeLevelTowerFamilyProducer :=
  Poincare4DModern.Core.a8_threeLevelTowerFamilyProducer

theorem a8b_p1c_to_inwardCharts
    {M : Type} [TopologicalSpace M]
    {I : Type} [Finite I] {V : Set complexTwoSpace} {V_M : Set M}
    (chart : V_M ≃ₜ V) (hV_open : IsOpen V) (hVM_open : IsOpen V_M)
    (G : TowerFamily I V)
    (hG_pw : G.PairwiseDisjoint)
    (hG_lev : ∀ i, (G i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped])
    (hG_span : ∀ j : G.Terminal, ∃ d, SpanningDisk V (G.terminalBoundary j).circle d)
    (hG_mer : ∀ i, ∃ x ∈ (G i).collar.interiorSupport, HasTrivialMeridian V G.support x)
    (hP1C : P1CSecondLayerSeparated) :
    ∃ C : I → OAIInwardTowerChart M,
      Pairwise (fun i₁ i₂ => Disjoint (C i₁).V (C i₂).V) ∧
      (∀ i, (C i).V ⊆ V_M) ∧
      (∀ i, (C i).tower.HasLevels Tower.cappingPattern) ∧
      (∀ i, SameBoundaryGerm (C i).tower.attachingBoundary.chart (G i).collar.boundary.chart) :=
  Poincare4DModern.Core.exists_inwardTowerCharts_of_threeLevel_and_p1c_A8
    chart hV_open hVM_open G hG_pw hG_lev hG_span hG_mer hP1C

theorem a8b_prepared_to_inwardCharts
    {M : Type} [TopologicalSpace M]
    {I : Type} [Finite I] {V : Set complexTwoSpace} {V_M : Set M}
    (chart : V_M ≃ₜ V) (hVM_open : IsOpen V_M)
    {G : TowerFamily I V} (P_tori : P1CPreparedRootTorusGeometry G) :
    ∃ C : I → OAIInwardTowerChart M,
      Pairwise (fun i₁ i₂ => Disjoint (C i₁).V (C i₂).V) ∧
      (∀ i, (C i).V ⊆ V_M) ∧
      (∀ i, (C i).tower.HasLevels Tower.cappingPattern) ∧
      (∀ i, SameBoundaryGerm (C i).tower.attachingBoundary.chart (G i).collar.boundary.chart) :=
  Poincare4DModern.Core.exists_inwardTowerCharts_of_preparedRootTori_A8 chart hVM_open P_tori

theorem a8b_nonvacuous :
    ∃ (G : TowerFamily Unit p1cCornerRegion),
      IsOpen p1cCornerRegion ∧
      G.PairwiseDisjoint ∧
      (∀ i, (G i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped]) ∧
      Nonempty G.Terminal ∧
      (∀ j : G.Terminal, ∃ d, SpanningDisk p1cCornerRegion (G.terminalBoundary j).circle d) ∧
      (∀ i, ∃ x ∈ (G i).collar.interiorSupport, HasTrivialMeridian p1cCornerRegion G.support x) ∧
      Nonempty (P1CPreparedRootTorusGeometry G) ∧
      ∃ C : OAIInwardTowerChart complexTwoSpace,
        C.V ⊆ p1cCornerRegion ∧ C.tower.HasLevels Tower.cappingPattern :=
  Poincare4DModern.Core.a8b_threeLevel_p1c_input_nonvacuous

end Poincare4DModern.Accept

#print axioms Poincare4DModern.Accept.a8b_closed
#print axioms Poincare4DModern.Accept.a8b_p1c_to_inwardCharts
#print axioms Poincare4DModern.Accept.a8b_prepared_to_inwardCharts
#print axioms Poincare4DModern.Accept.a8b_nonvacuous
