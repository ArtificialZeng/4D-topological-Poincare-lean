import MixedStagesTarget
import IdealDiskSepTarget
import IdealDiskDisjointTarget

/-!
# The stages of a path design shrink relative to one disk (frozen target)

Freedman 1982, Lemma 8.1 (p. 427; Diagram 8.2 is on p. 428): the shrinking homeomorphisms of the hairs can be chosen
to be the identity on a disk `d`.

For a path design `P` (no empty paths), a disk family `θ` for a tolerance `ρ` smaller than the gaps
(`IsDiskFamily`, the conclusions of `idealDiskFamilyTarget`) and one disk `(e₀, p₀)` whose hatch pieces are separated
(`IsDiskSep`, exported by `idealDiskSepTarget`):

**`diskShrinkTarget`.** There are depth functions `N ≤ L`, both monotone, `N` unbounded, such that the mixed stages
`mixStage P N L k` (tubes of depth `N k`, cells of depth `L k`; by `mixedStagesTarget` they form a piece system with
the same intersection as the stages `stage4 P n`) shrink relative to the placed disk:
`ShrinksInside (mixStage P N L) (placedDisk p₀ (θ e₀ p₀))`. That is: for every stage `i` and every `ε > 0` there are a
later stage `j` and a homeomorphism of the model which is the identity on the disk and off the stage `i`, keeps every
point of the stage `i` in its component of that stage, and makes every component of the stage `j` smaller than `ε`.

The depth functions depend on the disk (the cells must be shorter than the separation constants of the disk).

Not claimed: one sequence of stages for all disks at once; anything near the boundary of the disk beyond what
`ShrinksInside` says; the decomposition space; Lemma 8.1 (module `IdealLemma81Target`); Steps 2 and 3 of §8;
Theorem 8.1; the adapter to actual tubes; standardness; DET; Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (ShrinksInside)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- **The disk-adapted mixed stages shrink relative to a disk.** -/
def diskShrinkTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    ∀ (e₀ : List Bool), ∀ p₀ ∈ P e₀, IsDiskSep e₀ (lastSign p₀) (relBelow P e₀ p₀) (θ e₀ p₀) →
      ∃ N L : ℕ → ℕ, Monotone N ∧ Monotone L ∧ (∀ k, N k ≤ L k) ∧ (∀ n : ℕ, ∃ k, n ≤ N k) ∧
        ShrinksInside (mixStage P N L) (placedDisk p₀ (θ e₀ p₀))

end Poincare4D.IdealDesign
