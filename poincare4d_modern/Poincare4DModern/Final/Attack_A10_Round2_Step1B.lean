import Poincare4DModern.Outer.BKKPR20_Step1_A1_ZigZagObstruction5D
import Poincare4DModern.Outer.BKKPR20_Step1_A2_ZigzagObstruction5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeWallObstruction5D

/-!
# W2-A10 Round 2 Attack — Group 6 (Step 1B `W2OneFourPlanHyp5D`, `W2SameLevelPlanHyp5D`,
  and the replacement `W2WallTrappedOneFourTrade5D`)

Independent compiled refutation reductions for BOTH original Step 1B frontier residuals
and the fixed-wall replacement trade residual currently on `Accept/S1B.lean`:
1. `W2OneFourPlanHyp5D` (`Outer/BKKPR20_Step1_W2Reduction5D.lean:184`, retired 14:16Z),
2. `W2SameLevelPlanHyp5D` (`Outer/BKKPR20_Step1_W2Reduction5D.lean:196`, retired 14:16Z),
3. `W2WallTrappedOneFourTrade5D` (`Outer/BKKPR20_Step1_W2TradeStatement5D.lean:41`, active on
   `Accept/S1B.lean` and UNDER ATTACK per LEAD Decision 14a).

## Root Causes
- **Original plan residuals (`W2OneFourPlanHyp5D`, `W2SameLevelPlanHyp5D`)**: both universally
  quantify over arbitrary `BoundedSpreadMorseStructure5D` inputs and demand a `W2SurgeryPlan5D`
  whose every `edit` / `cancel` step is gated by a finite-layer pairwise-disjoint
  `FlowBoxBarrierData5D`. Because `B.χ i` is flow-invariant on `W i` and
  `layerSqueezeCutoff Δ s > 0` on `|s| < (3/2) Δ`, any compact edit touching an infinite
  zig-zag tail accumulating at height `1` (`HasIndex1ZigZagTail5D_A2`) or at height `2`
  (`HasIndex2ZigZagTail5D`) traps the entire infinite tail inside a single open box `W i`,
  leaving an infinite tail untouched after every step.
- **Replacement fixed-wall trade (`W2WallTrappedOneFourTrade5D`)**: requires the pure-2/3
  output `T` to retain the EXACT radial walls (`T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut`),
  while the hypotheses (`W2No05`, `W2CapFreeSlabs5D`, `W2LocalDistinctCriticalHeights5D`,
  `HasControlledEndPaths5D S.toBoundedSpread 1`) do NOT forbid a backward-trapping chamber
  `slabWindow S n R` (`Even (n + R)`) from merging two distinct clopen bottom components
  `Q` and `Qᶜ` (as realized by S1B's explicit smooth `t`-dependent radial bump model).

## Repaired Statements
- **Same-level**: `W2WallTrappedSameLevel5D_A1` (`Outer/BKKPR20_Step1_A1_SameLevelStatement5D.lean`)
  — **SURVIVES** (no `W2SurgeryPlan5D`; A5's single-point move `Accept/A5d.lean` already gated).
- **1/4 trade**: repair `W2WallTrappedOneFourTrade5D` EITHER by relaxing
  `T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut` to controlled radial wall motion preserving
  `T.Wctrl = S.Wctrl` and bounded spread, OR by restricting the prepared source to a
  chamber-color-preserving (e.g., `t`-independent / product-slice) radial wall function
  (forbidding merging bottom/top clopen components in every radial chamber).

All exported theorems use strictly `[propext, Classical.choice, Quot.sound]`, with zero
`instance` declarations (Decision 11).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- **DEFECT 3 (`W2OneFourPlanHyp5D` Obstruction)**:
Any concrete `BoundedSpreadMorseStructure5D` on a contractible 4-manifold `P` satisfying the
hypotheses of `W2OneFourPlanHyp5D` (`δ ≤ 1/8`, `W2No05`, `HasControlledEndPaths5D S 1`,
`W2CollarVertical5D C`) and carrying an infinite index-1 zig-zag tail (`HasIndex1ZigZagTail5D_A2 S`)
refutes `W2OneFourPlanHyp5D`. -/
theorem w2OneFourPlanHyp5D_of_zigZag_false_A10
    (hWitness :
      ∃ (P : Type) (_ : MetricSpace P) (_ : SecondCountableTopology P) (_ : LocallyCompactSpace P)
        (_ : ChartedSpace Euc4 P) (_ : IsManifold (𝓘(ℝ, Euc4)) ∞ P) (_ : ContractibleSpace P)
        (U : Set P) (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4) (δ : ControlRadius)
        (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
        (∀ t : HalfLine, δ t ≤ 1 / 8) ∧ W2No05 S ∧
        HasControlledEndPaths5D S 1 ∧ W2CollarVertical5D C ∧
        HasIndex1ZigZagTail5D_A2 S) :
    ¬ W2OneFourPlanHyp5D := by
  intro hPlan
  rcases hWitness with ⟨P, _, _, _, _, _, _, U, hU, D, eU, δ, S, C, hδ, hNo05, hEnd, hVert, hZig⟩
  exact a2_not_w2SurgeryPlan_pure23_of_zigZag_5d hZig (hPlan S C hδ hNo05 hEnd hVert)

/-- **DEFECT 4 (`W2SameLevelPlanHyp5D` Obstruction)**:
Any concrete `BoundedSpreadMorseStructure5D` on a contractible 4-manifold `P` satisfying the
hypotheses of `W2SameLevelPlanHyp5D` (`δ ≤ 1/8`, `W2Pure23`, `HasControlledEndPaths5D S 1`,
`W2CollarVertical5D C`) and carrying an infinite index-2 zig-zag tail (`HasIndex2ZigZagTail5D S`)
refutes `W2SameLevelPlanHyp5D`. -/
theorem w2SameLevelPlanHyp5D_of_zigZag_false_A10
    (hWitness :
      ∃ (P : Type) (_ : MetricSpace P) (_ : SecondCountableTopology P) (_ : LocallyCompactSpace P)
        (_ : ChartedSpace Euc4 P) (_ : IsManifold (𝓘(ℝ, Euc4)) ∞ P) (_ : ContractibleSpace P)
        (U : Set P) (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4) (δ : ControlRadius)
        (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
        (∀ t : HalfLine, δ t ≤ 1 / 8) ∧ W2Pure23 S ∧
        HasControlledEndPaths5D S 1 ∧ W2CollarVertical5D C ∧
        HasIndex2ZigZagTail5D S) :
    ¬ W2SameLevelPlanHyp5D := by
  intro hPlan
  rcases hWitness with ⟨P, _, _, _, _, _, _, U, hU, D, eU, δ, S, C, hδ, hPure, hEnd, hVert, hZig⟩
  exact not_w2SurgeryPlan_sameLevel_of_zigZag_5d hZig (hPlan S C hδ hPure hEnd hVert)

/-- **DEFECT 5 (`W2WallTrappedOneFourTrade5D` Chamber-Merging Obstruction)**:
Any concrete `WallTrappedSelfIndexedStructure` satisfying all hypotheses of the replacement
fixed-wall trade residual `W2WallTrappedOneFourTrade5D` (`δ ≤ 1/8`, `W2No05`, `W2CapFreeSlabs5D`,
`W2LocalDistinctCriticalHeights5D`, `HasControlledEndPaths5D S.toBoundedSpread 1`) together with
a backward-trapping chamber `slabWindow S n R` (`Even (n + R)`) that joins two distinct clopen
bottom components `Q` and `Qᶜ` refutes `W2WallTrappedOneFourTrade5D`. -/
theorem w2WallTrappedOneFourTrade5D_of_mergingChamber_false_A10
    (hWitness :
      ∃ (P : Type) (_ : MetricSpace P) (_ : SecondCountableTopology P) (_ : LocallyCompactSpace P)
        (_ : ChartedSpace Euc4 P) (_ : IsManifold (𝓘(ℝ, Euc4)) ∞ P) (_ : ContractibleSpace P)
        (U : Set P) (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4) (δ : ControlRadius)
        (S : WallTrappedSelfIndexedStructure hU D eU δ) (_C : CappedBoundaryCollarData5D S)
        (n R : ℕ) (p : CappedInterior U)
        (Q : Set {x : P // cappedBottom U x ∈ slabWindow S n R})
        (x y : {x : P // cappedBottom U x ∈ slabWindow S n R}),
        (∀ t : HalfLine, δ t ≤ 1 / 8) ∧ W2No05 S.toBoundedSpread ∧
        W2CapFreeSlabs5D S ∧ W2LocalDistinctCriticalHeights5D S ∧
        HasControlledEndPaths5D S.toBoundedSpread 1 ∧
        Even (n + R) ∧ p.1 ∈ slabWindow S n R ∧ IsClopen Q ∧
        x ∈ Q ∧ y ∉ Q ∧
        (⟨cappedBottom U y.1, y.2⟩ : slabWindow S n R) ∈
          connectedComponent (⟨cappedBottom U x.1, x.2⟩ : slabWindow S n R)) :
    ¬ W2WallTrappedOneFourTrade5D := by
  intro hTrade
  rcases hWitness with ⟨P, _, _, _, _, _, _, U, hU, D, eU, δ, S, C, n, R, p, Q, x, y,
    hδ, hNo05, hCap, hDist, hEnd, heven, hp, hQ, hx, hy, hjoin⟩
  obtain ⟨T, CT, _, hr, hcut, _, hPure⟩ := hTrade S C hδ hNo05 hCap hDist hEnd
  exact w2_no_pure23_same_walls_of_merging_bottom_colors S heven p hp Q hQ x y hx hy hjoin
    ⟨T, CT, hr, hcut, hPure⟩

/-- **Step-Preservation Packaging**: Under EVERY `W2LocalEditCertificate5D` or
`W2CancellationBatch5D` step, both `HasIndex1ZigZagTail5D_A2` and `HasIndex2ZigZagTail5D` are
strict invariants, explaining why no finite or well-founded `W2SurgeryPlan5D` can eliminate them. -/
theorem w2_zigZag_invariants_A10
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    {S : BoundedSpreadMorseStructure5D hU D eU δ} {C : BoundedSpreadBoundaryCollar5D S} :
    (∀ (E : W2LocalEditCertificate5D S) (R : W2LocalEditResult5D E C),
      (HasIndex1ZigZagTail5D_A2 S → HasIndex1ZigZagTail5D_A2 R.S') ∧
      (HasIndex2ZigZagTail5D S → HasIndex2ZigZagTail5D R.S')) ∧
    (∀ (B : W2CancellationBatch5D S) (R : W2CancellationResult5D B C),
      (HasIndex1ZigZagTail5D_A2 S → HasIndex1ZigZagTail5D_A2 R.S') ∧
      (HasIndex2ZigZagTail5D S → HasIndex2ZigZagTail5D R.S')) :=
  ⟨fun E R => ⟨a2_hasIndex1ZigZagTail_of_edit E R, hasIndex2ZigZagTail_of_edit E R⟩,
   fun B R => ⟨a2_hasIndex1ZigZagTail_of_cancel B R, hasIndex2ZigZagTail_of_cancel B R⟩⟩

#print axioms Poincare4DModern.Final.w2OneFourPlanHyp5D_of_zigZag_false_A10
#print axioms Poincare4DModern.Final.w2SameLevelPlanHyp5D_of_zigZag_false_A10
#print axioms Poincare4DModern.Final.w2WallTrappedOneFourTrade5D_of_mergingChamber_false_A10
#print axioms Poincare4DModern.Final.w2_zigZag_invariants_A10

end Poincare4DModern.Final
