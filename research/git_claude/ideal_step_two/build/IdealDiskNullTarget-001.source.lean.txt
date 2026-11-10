import IdealStepOneTarget
import IdealDiskDisjointTarget

/-!
# Step 2 for a path design: the images of the disks in the Step 1 quotient (frozen target)

Freedman 1982, §8, Step 2 (p. 427): "Divide out to points the disks `{α₁(dᵢ)}` … the collection `{dⱼₖ}` is null by
construction; since `α₁` is proper, `{α₁(dᵢ)}` is also null."

In the model `Ambient` the placed disks of a path design are NOT small (a deep tube is thin but long, and its
spanning disk is as long as the tube); what is small is their image in the quotient by the Whitehead continua. For a
path design `P` (no empty paths), a disk family `θ` for a tolerance `ρ` smaller than the gaps and a Step 1 map
`π : Ambient → Q` (`IsStepOneMap`):

**`idealDiskNullTarget`.**
1. `π` is injective on the union of all placed disks (an element of the decomposition contains at most one point of
   the disks).
2. The images of two different disks are disjoint.
3. Nullity: for every `δ > 0` only finitely many disks `(e, p)`, `p ∈ P e`, have two points whose images are at
   distance at least `δ`.

Not claimed: flatness of the images (that is `idealLemma81Target`, one disk at a time); the second quotient map
`α₂` or that it is approximable by homeomorphisms; anything about the holes; Step 3; Theorem 8.1; the adapter to
actual tubes; standardness; DET; Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- **The images of the disks in the Step 1 quotient: injectivity, disjointness, nullity.** -/
def idealDiskNullTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
      InjOn π (⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p)) ∧
      (∀ e, ∀ p ∈ P e, ∀ e', ∀ p' ∈ P e', (e ≠ e' ∨ p ≠ p') →
        Disjoint (π '' placedDisk p (θ e p)) (π '' placedDisk p' (θ e' p'))) ∧
      ∀ δ : ℝ, 0 < δ → {i : List Bool × List Step | i.2 ∈ P i.1 ∧
        ∃ x ∈ placedDisk i.2 (θ i.1 i.2), ∃ x' ∈ placedDisk i.2 (θ i.1 i.2), δ ≤ dist (π x) (π x')}.Finite

end Poincare4D.IdealDesign
