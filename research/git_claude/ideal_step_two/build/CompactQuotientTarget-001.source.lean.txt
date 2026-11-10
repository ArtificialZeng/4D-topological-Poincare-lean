import Mathlib.Topology.MetricSpace.Basic

/-!
# Quotients of compact metric spaces by closed equivalence relations (frozen target)

Generic point-set topology used for Steps 2 and 3 of Freedman 1982, §8 (pp. 426–431): the successive quotient
spaces `Y/Wh`, `Y/(Wh ∪ disks)`, … are quotients of a compact metric space by upper semicontinuous decompositions.
No hypothesis on the geometry.

* `FamilyRel C`: the relation of a family of sets `C i` — two points are related if they are equal or lie in one
  member of the family.

**`compactQuotientTarget`.**
1. **The quotient.** For a compact metric space `X` and an equivalence relation `r` on `X` which is closed in
   `X × X`, there are a compact metric space `Y` and a continuous surjection `q : X → Y` with
   `q x = q y ↔ r x y`.
2. **Null families.** In a metric space, for a family of closed sets which are pairwise disjoint and null (for every
   `δ > 0` only finitely many members contain two points at distance at least `δ`), `FamilyRel C` is an equivalence
   relation, closed in `X × X`.
3. **Factorization.** If `q : X → Y` is a continuous surjection of a compact metric space onto a metric space and
   `f : X → Z` is continuous and constant on the fibres of `q`, then `f = g ∘ q` for a continuous `g : Y → Z`.

Not claimed: anything about a particular decomposition, the design, Step 2, Step 3, Theorem 8.1, standardness, DET,
Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.CompactQuotient

open Set

/-- The relation of a family of sets: two points are equal or lie in one member. -/
def FamilyRel {X ι : Type} (C : ι → Set X) (x y : X) : Prop := x = y ∨ ∃ i, x ∈ C i ∧ y ∈ C i

/-- **Quotients of compact metric spaces by closed equivalence relations.** -/
def compactQuotientTarget : Prop :=
  (∀ {X : Type} [MetricSpace X] [CompactSpace X] (r : X → X → Prop), Equivalence r →
    IsClosed {p : X × X | r p.1 p.2} →
    ∃ (Y : Type) (_ : MetricSpace Y) (q : X → Y), CompactSpace Y ∧ Continuous q ∧ Function.Surjective q ∧
      ∀ x y : X, q x = q y ↔ r x y) ∧
  (∀ {X : Type} [MetricSpace X] {ι : Type} (C : ι → Set X), (∀ i, IsClosed (C i)) →
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
    (∀ δ : ℝ, 0 < δ → {i | ∃ x ∈ C i, ∃ x' ∈ C i, δ ≤ dist x x'}.Finite) →
    Equivalence (FamilyRel C) ∧ IsClosed {p : X × X | FamilyRel C p.1 p.2}) ∧
  (∀ {X Y Z : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [MetricSpace Z] (q : X → Y) (f : X → Z),
    Continuous q → Function.Surjective q → Continuous f → (∀ x y, q x = q y → f x = f y) →
    ∃ g : Y → Z, Continuous g ∧ ∀ x, g (q x) = f x)

end Poincare4D.CompactQuotient
