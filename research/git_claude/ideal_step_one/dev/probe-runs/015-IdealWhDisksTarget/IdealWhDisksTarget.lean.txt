import IdealStepOneTarget
import IdealDisksTarget

/-!
# Ideal design I5d: the elements of Wh, the disks and the holes (frozen target)

Freedman 1982, §6 p. 407: "(3) No disk `d` intersects any component `ω` of Wh in more than one point. (4) No
component `ω` of Wh intersects more than one disk"; §8 p. 425: the elements of Wh "whose 4th-coordinate … is at a
Cantor set endpoint `c` at the top or bottom of a diagonal `B`" lie in the type II elements through `B`, the others
through the disks.

An element of the decomposition of the stages is a class of the relation "in one piece at every depth"
(`SameStagePiece`, `IdealStepOneTarget`). `idealDiskLimit_holds` treats the sets `limitSet t sel`, which are these
elements only when `t` is no gap endpoint. This leaf states the facts for the elements themselves.

**`idealWhDisksTarget`.** For every path design `P`:
1. two points of one element have the same height;
2. an element which meets the closed hole of `(u, q)`, `q ∈ P u`, lies in it;
and for every disk family of `P` whose tolerance is smaller than the gap widths (no empty paths):
3. a point of all stages whose height lies in a closed gap is on no disk;
4. two points of one element which both lie on disks are equal.

Not claimed: the position of the disks in the decomposition space, flatness there (Lemma 8.1), Steps 2–3,
Theorem 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)

/-- **The elements of Wh, the disks and the holes.** -/
def idealWhDisksTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P →
    (∀ X X' : Ambient, (∀ n : ℕ, SameStagePiece P n X X') → X.2.1 = X'.2.1) ∧
    (∀ X X' : Ambient, (∀ n : ℕ, SameStagePiece P n X X') → ∀ (u : List Bool), ∀ q ∈ P u,
      X ∈ closedHole u q → X' ∈ closedHole u q) ∧
    ((∀ e, ([] : List Step) ∉ P e) →
      ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
        (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
        (∀ X : Ambient, (∀ n : ℕ, SameStagePiece P n X X) → ∀ u : List Bool, X.2.1 ∈ closedGap u →
          X ∉ ⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p)) ∧
        (∀ X X' : Ambient, (∀ n : ℕ, SameStagePiece P n X X') →
          X ∈ (⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p)) →
          X' ∈ (⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p)) → X = X'))

end Poincare4D.IdealDesign
