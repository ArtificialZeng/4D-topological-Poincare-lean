import RelativeBing
import CompactQuotientTarget

/-!
# The relative Bing criterion through a quotient (frozen target, generic)

Used for (E′) of `SPEC.md` (§§7, 8): the shrinking homeomorphisms are homeomorphisms of the compact core which
respect a decomposition (they fix its nondegenerate elements pointwise), so they act on the quotient by that
decomposition; the map to be approximated is a map of that quotient.

**`quotientShrinkTarget`.**
1. Let `q : X → Y` be a continuous surjection of a compact metric space onto a metric space and `h : X ≃ₜ X` a
   homeomorphism which respects the fibres of `q` in both directions (`q x = q y ↔ q (h x) = q (h y)`). Then there
   is a homeomorphism `k : Y ≃ₜ Y` with `k (q x) = q (h x)`.
2. Let moreover `b : Y → Z` be a continuous surjection onto a metric space and `A₀ ⊆ X`. If for every `ε > 0`
   there is such an `h` with `q (h x) = q x` on `A₀`, with `dist (q (h x)) (q (h x')) < ε` whenever
   `b (q x) = b (q x')`, and with `dist (b (q x)) (b (q (h x))) < ε` for all `x`, then `b` is approximable by
   homeomorphisms which agree with it on `q '' A₀` (`NearHomeomorphismRel b (q '' A₀)`).

Not claimed: any particular quotient or homeomorphism, the design, Step 3, Theorem 8.1, standardness, DET,
Poincaré.
-/

set_option autoImplicit false

namespace Poincare4D.QuotientShrink

open Set
open Poincare4D.BingShrinking (NearHomeomorphismRel)

/-- **The relative Bing criterion through a quotient.** -/
def quotientShrinkTarget : Prop :=
  (∀ {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] (q : X → Y), Continuous q →
    Function.Surjective q → ∀ h : X ≃ₜ X, (∀ x y : X, q x = q y ↔ q (h x) = q (h y)) →
      ∃ k : Y ≃ₜ Y, ∀ x : X, k (q x) = q (h x)) ∧
  (∀ {X Y Z : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [MetricSpace Z] (q : X → Y) (b : Y → Z),
    Continuous q → Function.Surjective q → Continuous b → Function.Surjective b → ∀ A₀ : Set X,
      (∀ ε : ℝ, 0 < ε → ∃ h : X ≃ₜ X, (∀ x y : X, q x = q y ↔ q (h x) = q (h y)) ∧
        (∀ x ∈ A₀, q (h x) = q x) ∧
        (∀ x x' : X, b (q x) = b (q x') → dist (q (h x)) (q (h x')) < ε) ∧
        ∀ x : X, dist (b (q x)) (b (q (h x))) < ε) →
      NearHomeomorphismRel b (q '' A₀))

end Poincare4D.QuotientShrink
