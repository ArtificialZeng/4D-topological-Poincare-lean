import LevelUnclasp
import RelativeBing

/-!
# The level criterion of Theorem 7.4, relative and with slabs (frozen target)

Freedman 1982, Theorem 7.4 and Addendum C (pp. 422–424): the decomposition of `D² × S¹ × ℝ` into the level sets
`Δ × {t}` of a Whitehead decomposition is shrinkable, and on a half space the shrinking can be "tapered" so that it
is the identity on the bounding level.

The October criterion `nearHomeomorphism_of_levelWhiteheadStages` is absolute and asks every nondegenerate fibre to
lie in the inner level range of a charted model torus. The statement below is the form needed for §8 Step 3
(`SPEC.md` of this scope, (C′)): a set `A` is fixed, and for every `ε` ONE finite family of pairwise disjoint charted
model tori off `A` is given, with three kinds of nondegenerate fibres:

* a fibre in a charted level set of the standard `1/64`-tube at an inner model level `|t| ≤ 1/2` (it is shrunk by
  the transported level move `exists_levelMove`);
* a fibre in a charted set `S` whose slab — the points of the model torus whose level is within `s` of a level of
  `S` — has an `ε`-small image (the tapering range: the move may displace such a fibre, but only inside the slab);
* a fibre which misses all charted tori and is `ε`-small already.

The two metric hypotheses of the October criterion are asked for the given charts only: vertical segments of
model height `≤ 2s` are `ε`-small, and points of a charted torus whose model levels differ by `≤ s` have `ε`-close
images under `f`.

**`relLevelStagesTarget`.** Under these hypotheses `f` is approximable by homeomorphisms which agree with `f` on `A`
(`NearHomeomorphismRel f A`).

Not claimed: charts for any particular decomposition, the design, Addendum C or E for the design, Step 3,
Theorem 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.RelLevelStages

open Set
open Poincare4D.BingShrinking (NearHomeomorphismRel)
open Poincare4D.BingShrinking.Whitehead (Ambient solidTorus levelSet levelTube)

/-- **The level criterion, relative and with slabs.** -/
def relLevelStagesTarget : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y] {f : X → Y}, Continuous f →
    Function.Surjective f → ∀ A : Set X,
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
    NearHomeomorphismRel f A

end Poincare4D.RelLevelStages
