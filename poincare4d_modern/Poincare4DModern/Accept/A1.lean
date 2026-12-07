import Poincare4DModern.Outer.BKKPR20_Step1_A1_ZigZagObstruction5D
import Poincare4DModern.Outer.BKKPR20_Step1_A1_WallTrappedSameLevel5D
import Poincare4DModern.Outer.BKKPR20_Step1_A1_FixedWallCountermodel5D

/-!
# W2-A1 Acceptance File (Step 1B — Fixed-Wall Refutation, Same-Level Closure, & Non-Vacuity)

Exports all compiled deliverables of helper lane W2-A1 under LEAD Decisions 4, 8, 9, 11, 13, 14,
14a, 16, and 17:

1. `a1_fixedWallTrade_refuted : ¬ Poincare4DModern.Outer.W2WallTrappedOneFourTrade5D`
   — Unconditional compiled negation of the fixed-wall trade statement (Decision 14a / S1B
   14:19Z–14:33Z radial countermodel).
2. `a1_leveledTrade_input_nonvacuous`
   — Decision 8/9/17 non-vacuity witness of the input type of `W2PreparedLeveledTrade5D` on
   `CappedCylinder (Set.univ : Set Euc4)`, carrying an actual index-1 critical point at level `1`.
3. `a1_sameLevel_closed : Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1`
   — Unconditional closure of the canonical standalone same-level statement (built on A5's
   compiled single-critical-point move `w2_move_wallTrapped_critical_to_exact_level_A5`).
4. `a1_zigZag_obstruction`
   — Compiled finite-layer `FlowBoxBarrierData5D` zig-zag obstruction to the original residual
   `W2SameLevelPlanHyp5D` (which led to its replacement by `W2WallTrappedSameLevel5D_A1`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Accept

open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff

/-- Unconditional compiled refutation of `W2WallTrappedOneFourTrade5D` (Decision 14a). -/
theorem a1_fixedWallTrade_refuted : ¬ Poincare4DModern.Outer.W2WallTrappedOneFourTrade5D :=
  Poincare4DModern.Outer.not_w2WallTrappedOneFourTrade5D_A1

/-- Decision 8/9/17 non-vacuity witness of the input of `W2PreparedLeveledTrade5D` carrying an
actual index-1 critical point at exact height `1`. -/
theorem a1_leveledTrade_input_nonvacuous :
    ∃ (S : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv a2Euc4Delta)
      (_ : CappedBoundaryCollarData5D S),
      (∀ t : HalfLine, a2Euc4Delta t ≤ 1 / 8) ∧
      W2No05 S.toBoundedSpread ∧
      W2CapFreeSlabs5D S ∧
      HasControlledEndPaths5D S.toBoundedSpread 1 ∧
      W2SameLevel S.toBoundedSpread ∧
      ∃ p : CappedInterior (Set.univ : Set Euc4),
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
        (S.critIdx p).1 = 1 ∧
        S.F_self p.1 = 1 :=
  Poincare4DModern.Outer.w2PreparedLeveledTrade5D_input_nonvacuous_A1

/-- Unconditional closure of `W2WallTrappedSameLevel5D_A1`. -/
theorem a1_sameLevel_closed : Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1 :=
  Poincare4DModern.Outer.w2WallTrappedSameLevel5D_A1

/-- Finite-layer `FlowBoxBarrierData5D` zig-zag obstruction to the retired residual
`W2SameLevelPlanHyp5D`. -/
theorem a1_zigZag_obstruction
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {S : BoundedSpreadMorseStructure5D hU D eU δ} {C : BoundedSpreadBoundaryCollar5D S}
    (hZ : HasIndex2ZigZagTail5D S) :
    ¬ W2SurgeryPlan5D (fun S' => W2Pure23 S' ∧ W2SameLevel S') S C :=
  Poincare4DModern.Outer.not_w2SurgeryPlan_sameLevel_of_zigZag_5d hZ

#print axioms a1_fixedWallTrade_refuted
#print axioms a1_leveledTrade_input_nonvacuous
#print axioms a1_sameLevel_closed
#print axioms a1_zigZag_obstruction

end Poincare4DModern.Accept
