import IdealDiskSepTarget
import IdealDiskDisjointTarget
import IdealStepOneTarget

/-!
# Lemma 8.1 for a path design: the image of a disk is flat (frozen target, revision 2)

A variant of Freedman 1982, Lemma 8.1 (p. 427). Freedman: the restriction of the quotient map `α₁` (the decomposition
into the elements of the Whitehead type) to a product neighbourhood `d × Δ²` of a disk `d` is approximable by
embeddings which agree with `α₁` on `d` and on a neighbourhood of `∂d`; hence `α₁(d)` is flat. Here: `α₁` is
approximable by homeomorphisms of the whole model which agree with `α₁` on `d` and off any stage.

For a path design `P` (no empty paths), a disk family `θ` for a tolerance `ρ` smaller than the gaps, a Step 1 map
`π : Ambient → Q` (`IsStepOneMap`: continuous, surjective, closed, and `π x = π y` exactly when `x = y` or `x`, `y` lie
in one piece of every stage; by `idealStepOneTarget` such maps exist, and their fibres are the components of the
intersection of the stages and the single points off it) and one disk `(e₀, p₀)` with separated hatch pieces
(`IsDiskSep`):

**`idealLemma81Target`.**
1. For every depth `m` and every `η > 0` there is a homeomorphism `g : Ambient ≃ₜ Q` within `η` of `π`, equal to `π`
   off the stage `stage4 P m` and equal to `π` on the placed disk `placedDisk p₀ (θ e₀ p₀)`.
2. The image `π '' placedDisk p₀ (θ e₀ p₀)` is a flat 2-cell of `Q` (`IsFlatTwoCell`: the image of the standard
   disk under an open embedding of `ℝ⁴`).

One disk at a time: the homeomorphism of 1 depends on the disk.

Revision 2 (2026-11-10), after the independent review `REVIEW-I6A-20261110.md` of revision 1 (commit `68a6a8d00`):
this comment (the statement is a variant of Freedman's; the singleton fibres are mentioned) and the imports (the
file no longer imports `DiskShrinkTarget`). The text of the declaration is unchanged.

Not claimed: agreement with `π` on a neighbourhood of the boundary of the disk (it follows from clause 1 once the
edge of the disk is known to miss a deeper stage; not proved here); a homeomorphism agreeing with `π` on several
disks at once; that the images of the disks form a null family, or are pairwise disjoint (Step 2); Step 3;
Theorem 8.1; the adapter from the ideal path design to actual tubes; standardness; DET; Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (IsFlatTwoCell)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- **Lemma 8.1 for a path design.** -/
def idealLemma81Target : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
    ∀ (e₀ : List Bool), ∀ p₀ ∈ P e₀, IsDiskSep e₀ (lastSign p₀) (relBelow P e₀ p₀) (θ e₀ p₀) →
      (∀ (m : ℕ) (η : ℝ), 0 < η → ∃ g : Ambient ≃ₜ Q,
        (∀ x, dist (g x) (π x) < η) ∧ (∀ x, x ∉ stage4 P m → g x = π x) ∧
        ∀ x ∈ placedDisk p₀ (θ e₀ p₀), g x = π x) ∧
      IsFlatTwoCell (π '' placedDisk p₀ (θ e₀ p₀))

end Poincare4D.IdealDesign
