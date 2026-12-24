import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ZeroFiveClosure5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A1 Standalone Statement: Exact Wall-Trapped Same-Level Rearrangement (`Step 1B`)

Standalone statement module per LEAD Decision 13 and S1B's 14:05Z handoff, so S1B can
import `W2WallTrappedSameLevel5D_A1` directly without extra transitive dependencies.

Starts from any `WallTrappedSelfIndexedStructure` with `W2No05` (in particular any
`W2Pure23` output of `W2WallTrappedOneFourTrade5D`) and a `CappedBoundaryCollarData5D`,
and produces a `WallTrappedSelfIndexedStructure` and collar with the EXACT same
`Wctrl`, `r_sm`, `slabCut`, `δ_wall`, `critIdx`, and critical set, such that
`W2SameLevel T.toBoundedSpread` holds (every critical point `p` has `T.F_self p.1 = (T.critIdx p).1`).
No `W2SurgeryPlan5D`, `W2LocalDistinctCriticalHeights5D`, or `W2CapFreeSlabs5D` is required.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- Exact wall-trapped same-level rearrangement statement for Step 1B (`W2-A1`):
moves every critical point of any no-0/5 (in particular pure-2/3) `WallTrappedSelfIndexedStructure`
to exact height `((S₀.critIdx p).1 : ℝ)` while preserving `Wctrl`, `r_sm`, `slabCut`, `δ_wall`,
`critIdx`, and the exact critical set. -/
def W2WallTrappedSameLevel5D_A1 : Prop :=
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
