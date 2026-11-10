import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

/-!
# Charts through a closed quotient map (frozen target, generic)

Leaf H3a of `SPEC.md` (§8): a continuous surjection `q` of a compact space onto a Hausdorff space is a closed map.
If `U` is an open set all of whose points have singleton fibres (`U` is saturated and `q` is injective on it), then
`q` restricted to `U` is an open embedding: `q` carries open subsets of `U` to open sets.

**`quotientChartTarget`.** In that situation there is an `OpenPartialHomeomorph` with source `U`, target `q '' U`
and underlying map `q`.

Use: the charts of the level criterion live in a quotient of the compact core; they are charts of `Ambient`
followed by the quotient map on an open saturated set off the crushed sets.

Not claimed: any particular quotient, the design, Step 3, Theorem 8.1, standardness, DET, Poincaré.
-/

set_option autoImplicit false

namespace Poincare4D.QuotientChart

open Set

/-- **Charts through a closed quotient map.** -/
def quotientChartTarget : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y] (q : X → Y),
    Continuous q → Function.Surjective q → ∀ U : Set X, IsOpen U →
      (∀ x ∈ U, ∀ x' : X, q x' = q x → x' = x) →
      ∃ k : OpenPartialHomeomorph X Y, k.source = U ∧ k.target = q '' U ∧ ∀ x : X, k x = q x

end Poincare4D.QuotientChart
