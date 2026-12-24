import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ZeroFiveClosure5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A5 Standalone Statement: Exact Wall-Trapped Same-Level Rearrangement (Step 1B)

Standalone definition-only module exporting `Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A5`
verbatim as posted at 2026-12-05T13:54Z (LEAD Decision 14), for direct import by S1B's repaired
Step 1B consumer and A5's closure/acceptance modules.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- Exact wall-trapped same-level rearrangement statement for Step 1B:
moves every critical point of any no-0/5 (in particular pure-2/3) `WallTrappedSelfIndexedStructure`
to exact height `((S₀.critIdx p).1 : ℝ)` while preserving `Wctrl`, `r_sm`, `slabCut`, `δ_wall`,
`critIdx`, and the exact critical set (requiring neither `W2LocalDistinctCriticalHeights5D` nor
`W2CapFreeSlabs5D`). -/
def W2WallTrappedSameLevel5D_A5 : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S₀ : WallTrappedSelfIndexedStructure hU D eU δ)
    (_ : CappedBoundaryCollarData5D S₀),
    W2No05 S₀.toBoundedSpread →
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S₀.Wctrl ∧ T.r_sm = S₀.r_sm ∧ T.slabCut = S₀.slabCut ∧
      T.δ_wall = S₀.δ_wall ∧ T.critIdx = S₀.critIdx ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) x) ∧
      W2SameLevel T.toBoundedSpread

end Poincare4DModern.Outer
