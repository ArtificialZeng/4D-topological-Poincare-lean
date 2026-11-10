import RelLevelStagesTarget

/-!
# The level criterion for pairs (frozen target)

Freedman 1982, Theorem 7.4 with Addendum C (pp. 422–424), in the form needed for §8 Step 3 (`SPEC.md` of this
scope, (C′)): the homeomorphism which replaces the model decomposition by the decomposition `𝒢_c` has to carry the
image of the hole onto the image of the hole, as a set.

`NearHomeomorphismRel f A` (the conclusion of the frozen `relLevelStagesTarget`) gives agreement with `f` on `A`
only. The independent pre-proof review of that target (`REVIEW-STEP3-ROUTE-20261110.md`, MAJOR 2) proposed the
statement below and proved it in scratch: the hypotheses on the charted model tori are literally those of
`relLevelStagesTarget`; in addition a closed set `C` with `frontier C ⊆ A` is given.

**`relLevelPairTarget`.** Under these hypotheses, for every `ε > 0` there is a homeomorphism `e : X ≃ₜ Y` with
`dist (f x) (e x) < ε` for all `x`, `e = f` on `A`, and `e '' C = f '' C`.

No further hypothesis on `C` is needed: every charted torus is connected and misses `frontier C ⊆ A`, so it lies in
the interior of `C` or in the complement; hence `C` is saturated and the transported level moves preserve it.
For `C = ∅` the statement is `relLevelStagesTarget`.

Not claimed: charts for any particular decomposition, the design, Addendum C or E for the design, Step 3,
Theorem 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.RelLevelStages

open Set
open Poincare4D.BingShrinking.Whitehead (Ambient solidTorus levelSet levelTube)

/-- **The level criterion for pairs.** -/
def relLevelPairTarget : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y] {f : X → Y}, Continuous f →
    Function.Surjective f → ∀ A C : Set X, IsClosed C → frontier C ⊆ A →
    (∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (φ : Fin n → OpenPartialHomeomorph Ambient X) (s : ℝ), 0 < s ∧
      (∀ m, solidTorus 1 ⊆ (φ m).source) ∧
      (Pairwise fun m m' => Disjoint (φ m '' solidTorus 1) (φ m' '' solidTorus 1)) ∧
      (∀ m, Disjoint (φ m '' solidTorus 1) A) ∧
      (∀ m, ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1, p.1 = q.1 → p.2.2 = q.2.2 → |p.2.1 - q.2.1| ≤ 2 * s →
        dist (φ m p) (φ m q) < ε) ∧
      (∀ m, ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1, |p.2.1 - q.2.1| ≤ s → dist (f (φ m p)) (f (φ m q)) < ε) ∧
      ∀ y : Y, (f ⁻¹' {y}).Nontrivial →
        (∃ m, ∃ t : ℝ, |t| ≤ 1 / 2 ∧ f ⁻¹' {y} ⊆ φ m '' levelSet (levelTube (1 / 64)) t) ∨
        (∃ m, ∃ S : Set Ambient, S ⊆ solidTorus 1 ∧ f ⁻¹' {y} ⊆ φ m '' S ∧
          ∀ p ∈ solidTorus 1, ∀ p' ∈ solidTorus 1, (∃ z ∈ S, |p.2.1 - z.2.1| ≤ s) →
            (∃ z ∈ S, |p'.2.1 - z.2.1| ≤ s) → dist (φ m p) (φ m p') < ε) ∨
        ((∀ m, Disjoint (f ⁻¹' {y}) (φ m '' solidTorus 1)) ∧
          ∀ x ∈ f ⁻¹' {y}, ∀ x' ∈ f ⁻¹' {y}, dist x x' < ε)) →
    ∀ ε : ℝ, 0 < ε → ∃ e : X ≃ₜ Y, (∀ x, dist (f x) (e x) < ε) ∧ (∀ x ∈ A, e x = f x) ∧ e '' C = f '' C

end Poincare4D.RelLevelStages
