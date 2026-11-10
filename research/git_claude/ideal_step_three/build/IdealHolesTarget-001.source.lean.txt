import IdealStepTwoTarget

/-!
# Step 3 for a path design, leaf H1: the closed holes in the quotients (frozen target)

Freedman 1982, §8, Step 3 (p. 429): "Divide out by `D(α₃) = {Qᵢ}`", where `Qᵢ` is the image of the diagonal solid
torus `Bᵢ` (with its disk and the elements of Wh in its two end faces) in the quotient by the Whitehead continua and
the disks.

* `holeImage π α₂ e p`: the image of the closed hole `closedHole e p ⊆ coreK` under a Step 1 map `π` followed by a
  disk quotient `α₂ : ↥(π '' coreK) → X₂`.
* `IsHoleQuotient P π α₂ α₃`: `α₃` is a continuous surjection of `X₂` which identifies two points exactly if they are
  equal or lie in the image of one closed hole (Freedman's `α₃`).

**`idealHolesTarget`.** For a path design `P` (no empty paths), a disk family `θ` for a tolerance below the gaps and
a Step 1 map `π`:
1. every closed hole is saturated (`π ⁻¹' (π '' closedHole e p) = closedHole e p`);
2. the images of two different closed holes are disjoint;
3. the image of a closed hole misses the image of every disk of another index;
and for every disk quotient `α₂` into a metric space:
4. the hole images are closed and pairwise disjoint;
5. they form a null family (for every `δ > 0` only finitely many contain two points at distance at least `δ`);
6. a hole quotient `α₃` into a metric space exists;
7. the image of the collar `{x | x ∉ coreU}` misses every hole image.

Not claimed: that `α₃` is approximable by homeomorphisms (Step 3 proper: star-like charts of the hole images, see
`SPEC.md`); Theorem 8.1; a statement on the whole non-compact model; the adapter to actual tubes; standardness; DET;
Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (restrictPiece)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- The image of a closed hole in a Step 2 quotient. -/
def holeImage {Q : Type} [MetricSpace Q] (π : Ambient → Q) {X₂ : Type} (α₂ : ↥(π '' coreK) → X₂)
    (e : List Bool) (p : List Step) : Set X₂ :=
  α₂ '' (Subtype.val ⁻¹' (π '' closedHole e p))

/-- A quotient map of a Step 2 quotient by the images of the closed holes (Freedman's `α₃`). -/
def IsHoleQuotient (P : List Bool → Set (List Step)) {Q : Type} [MetricSpace Q] (π : Ambient → Q) {X₂ : Type}
    [TopologicalSpace X₂] (α₂ : ↥(π '' coreK) → X₂) {Y : Type} [TopologicalSpace Y] (α₃ : X₂ → Y) : Prop :=
  Continuous α₃ ∧ Function.Surjective α₃ ∧
    ∀ u v : X₂, α₃ u = α₃ v ↔
      u = v ∨ ∃ e : List Bool, ∃ p ∈ P e, u ∈ holeImage π α₂ e p ∧ v ∈ holeImage π α₂ e p

/-- **The closed holes in the quotients.** -/
def idealHolesTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
      (∀ e, ∀ p ∈ P e, π ⁻¹' (π '' closedHole e p) = closedHole e p) ∧
      (∀ e, ∀ p ∈ P e, ∀ e', ∀ p' ∈ P e', (e ≠ e' ∨ p ≠ p') →
        Disjoint (π '' closedHole e p) (π '' closedHole e' p')) ∧
      (∀ e, ∀ p ∈ P e, ∀ e', ∀ p' ∈ P e', (e ≠ e' ∨ p ≠ p') →
        Disjoint (π '' closedHole e p) (π '' placedDisk p' (θ e' p'))) ∧
      ∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
        (∀ e, ∀ p ∈ P e, IsClosed (holeImage π α₂ e p)) ∧
        (∀ e, ∀ p ∈ P e, ∀ e', ∀ p' ∈ P e', (e ≠ e' ∨ p ≠ p') →
          Disjoint (holeImage π α₂ e p) (holeImage π α₂ e' p')) ∧
        (∀ δ : ℝ, 0 < δ → {i : List Bool × List Step | i.2 ∈ P i.1 ∧
          ∃ u ∈ holeImage π α₂ i.1 i.2, ∃ u' ∈ holeImage π α₂ i.1 i.2, δ ≤ dist u u'}.Finite) ∧
        (∃ (Y : Type) (_ : MetricSpace Y) (α₃ : X₂ → Y), IsHoleQuotient P π α₂ α₃) ∧
        ∀ e, ∀ p ∈ P e, ∀ x : ↥coreK, (x : Ambient) ∉ coreU →
          α₂ (restrictPiece π coreK x) ∉ holeImage π α₂ e p

end Poincare4D.IdealDesign
