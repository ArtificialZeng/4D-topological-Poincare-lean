import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Restriction of a homeomorphism to an invariant set (frozen target)

Generic bookkeeping for Step 3 of Freedman 1982, §8 (`SPEC.md` of this scope, (E′) and (C′)): a shrinking
homeomorphism supported in a stage and preserving its components is to be applied on some components only (those
which miss a hole), and left out on the others.

**`restrictHomeoTarget`.** If a homeomorphism `h` of a topological space preserves a set `F` (`h x ∈ F ↔ x ∈ F`) and
is the identity on the frontier of `F`, then there is a homeomorphism which equals `h` on `F` and the identity off
`F`.

Not claimed: anything about a particular homeomorphism, the design, Step 3, Theorem 8.1, standardness, DET,
Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.RestrictHomeo

open Set

/-- **Restriction of a homeomorphism to an invariant set.** -/
def restrictHomeoTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (h : X ≃ₜ X) (F : Set X), (∀ x, h x ∈ F ↔ x ∈ F) →
    (∀ x ∈ frontier F, h x = x) → ∃ h' : X ≃ₜ X, (∀ x ∈ F, h' x = h x) ∧ ∀ x, x ∉ F → h' x = x

end Poincare4D.RestrictHomeo
