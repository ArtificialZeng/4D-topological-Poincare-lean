import StarLikeShrinking
import FlatCellStar

/-!
# Theorem 7.2 for null families of flat 2-cells (Freedman §8, Step 2, p. 427)

"If we establish that each `α₁(dᵢ)` is flat, we can apply Theorem 7.2 to conclude that `α₂` is ABH. The
hypothesis is satisfied since a flat `q`-cell … is certainly a star-like equivalent set. Furthermore, the
collection `{dⱼₖ}` is null by construction." This file states that step in the compact constant-`ε`
form: a countable-null decomposition of a compact metric space whose nondegenerate elements are flat
2-cells (`IsFlatTwoCell`, full `ℝ⁴`-chart flatness) is shrinkable, hence its quotient map is
approximable by homeomorphisms. It combines `shrinkable_of_countableNull_of_starLike`
(CL-003-STARLIKE) with `IsFlatTwoCell.nonempty_starLikeChart` (CL-004-STARCELL).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Function

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
  {π : X → Y} (hπ : Continuous π)

include hπ in
/-- **Freedman §8, Step 2 (p. 427), abstract compact form.** A countable-null decomposition of a compact
metric space all of whose nondegenerate elements are flat 2-cells is shrinkable. -/
theorem shrinkable_of_countableNull_of_flatTwoCells
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hflat : ∀ y, (π ⁻¹' {y}).Nontrivial → IsFlatTwoCell (π ⁻¹' {y})) : Shrinkable π :=
  shrinkable_of_countableNull_of_starLike hπ hnull fun y hy => (hflat y hy).nonempty_starLikeChart

include hπ in
/-- The quotient map of a countable-null decomposition into flat 2-cells (and points) is approximable
by homeomorphisms. -/
theorem nearHomeomorphism_of_countableNull_of_flatTwoCells (hsurj : Surjective π)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hflat : ∀ y, (π ⁻¹' {y}).Nontrivial → IsFlatTwoCell (π ⁻¹' {y})) : NearHomeomorphism π :=
  nearHomeomorphism_of_shrinkable π hπ hsurj
    (shrinkable_of_countableNull_of_flatTwoCells hπ hnull hflat)

end Poincare4D.BingShrinking

end
