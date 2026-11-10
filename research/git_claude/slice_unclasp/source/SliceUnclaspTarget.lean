import LocalLevelUnclasp
import DefiningSequence

/-!
# Slice-fixing local unclasping and its stage criterion (frozen targets, revision 2)

Freedman 1982, Lemma 8.1 (p. 427; Diagram 8.2 is on p. 428): the shrinking homeomorphisms of the hairs "consist of an
unclasping (away from `d`) followed by an ambient isotopy which may be taken to be the identity near `d`".

The October criterion `shrinksInside_rel_of_localLevelStages` fixes one horizontal plane of the model and wants the
second strand of the child pushed off that plane. In the ideal path design (the project's realization of Freedman's
design) the hatch of a disk meets both strands of every doubled tube, at different heights, and both traces carry
hairs; inside a level window around one child the disk is a graph over part of a meridional disc and leaves the window
through its top or bottom. The statements below therefore fix the whole meridional slice `{θ = locθ₀}` of the model,
at all heights. (The moves below are the identity ON the slice, not near it; this is all that `ShrinksInside` asks.)

* `slice`: the points of the model with angle `locθ₀` (all heights and all fibre points; the part used below is
  `slice ∩ solidTorus 1`).
* **`sliceMoveTarget`** (the model move). For every `s > 0` there is a homeomorphism of the model which fixes the
  slice pointwise, is the identity off `solidTorus 1`, keeps `solidTorus 1` in itself (this third property follows
  from the second and injectivity; it is stated for convenience), and carries every point of the child `localTube`
  (the standard level tube over the levels `[-1/32, 0]`, NOT shifted) to an angle within `s` of `locθ₀`.
* **`sliceStagesTarget`** (the stage criterion). Nested stages `T k` of a metric space carry finitely many pairwise
  disjoint charted copies of `solidTorus 1`; a point of a charted torus which lies in the fixed set `A` is charted
  from the slice; every component of the next stage lies in a charted `localTube`; and at deep stages the charted
  slices `slice ∩ solidTorus 1` are small, uniformly in the chart. Then the stages shrink relative to `A`
  (`ShrinksInside T A`).

Revision 2 (2026-11-10) changes this comment only (page of the diagram, wording, nestedness mentioned), after the
independent review `REVIEW-SLICE-20261110.md` of revision 1 (commit `d6811b421`). The declarations below are
byte-identical to revision 1.

Not claimed: charts for any particular stages, the design, Lemma 8.1 itself, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.SliceUnclasp

open Set
open Poincare4D.BingShrinking (ShrinksInside)
open Poincare4D.BingShrinking.Whitehead (Ambient solidTorus localTube locθ₀)

/-- The meridional slice of the model at the angle `locθ₀`. -/
def slice : Set Ambient := {p | p.1 = locθ₀}

/-- **Slice-fixing local unclasping.** -/
def sliceMoveTarget : Prop :=
  ∀ s : ℝ, 0 < s → ∃ g : Ambient ≃ₜ Ambient,
    (∀ p ∈ slice, g p = p) ∧ (∀ p, p ∉ solidTorus 1 → g p = p) ∧ (∀ p ∈ solidTorus 1, g p ∈ solidTorus 1) ∧
    ∀ p ∈ localTube, ‖(g p).1 - locθ₀‖ ≤ s

/-- **The stage criterion with a fixed slice.** -/
def sliceStagesTarget : Prop :=
  ∀ {X : Type} [MetricSpace X] {T : ℕ → Set X} {A : Set X}, (∀ k, T (k + 1) ⊆ T k) →
    ∀ {n : ℕ → ℕ} (φ : ∀ k, Fin (n k) → OpenPartialHomeomorph Ambient X),
      (∀ k m, solidTorus 1 ⊆ (φ k m).source) →
      (∀ k m, φ k m '' solidTorus 1 ⊆ T k) →
      (∀ k, Pairwise fun m m' => Disjoint (φ k m '' solidTorus 1) (φ k m' '' solidTorus 1)) →
      (∀ k m, ∀ z ∈ solidTorus 1, φ k m z ∈ A → z ∈ slice) →
      (∀ k, ∀ x ∈ T (k + 1), ∃ m, connectedComponentIn (T (k + 1)) x ⊆ φ k m '' localTube) →
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k, K ≤ k → ∀ m, ∀ q ∈ slice ∩ solidTorus 1, ∀ q' ∈ slice ∩ solidTorus 1,
        dist (φ k m q) (φ k m q') < ε) →
      ShrinksInside T A

end Poincare4D.SliceUnclasp
