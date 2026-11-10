import PieceQuotientTarget

/-!
# Deep pieces have small images under maps constant on the classes (frozen target, generic)

Leaf H3b of `SPEC.md` (§8). Let `S`, `K` be a piece system (`IsPieceSystem`: finitely many compact connected
disjoint pieces at every depth, nested). Let `f : Λ × X → Y` be a family of maps into a pseudometric space,
parametrized by a compact space `Λ`, continuous on `Λ ×` (the stage of depth `0`), such that every `f (l, ·)`
takes one value on two points which lie in one piece at every depth.

**`pieceSmallTarget`.** Then for every `ε > 0` there is a depth `n` such that for all `n' ≥ n` every piece of depth
`n'` has an `ε`-small image under every `f (l, ·)`.

Uses in Step 3: the deep tubes along a Cantor branch have small images at the crushed face (in the quotient by the
face continua), and their radial copies have small images in the model quotient, uniformly in the radius.

Not claimed: any particular piece system or map, the design, Step 3, Theorem 8.1, standardness, DET, Poincaré.
-/

set_option autoImplicit false

namespace Poincare4D.PieceSmall

open Set
open Poincare4D.PieceQuotient (IsPieceSystem SamePiece pieceStage)

/-- **Deep pieces have small images.** -/
def pieceSmallTarget : Prop :=
  ∀ {X : Type} [MetricSpace X] {ι : Type} (S : ℕ → Set ι) (K : ι → Set X), IsPieceSystem S K →
    ∀ {Λ : Type} [TopologicalSpace Λ] [CompactSpace Λ] {Y : Type} [PseudoMetricSpace Y] (f : Λ × X → Y),
      ContinuousOn f ((univ : Set Λ) ×ˢ pieceStage S K 0) →
      (∀ (l : Λ) (x y : X), (∀ n : ℕ, SamePiece S K n x y) → f (l, x) = f (l, y)) →
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ n' : ℕ, n ≤ n' → ∀ a ∈ S n', ∀ x ∈ K a, ∀ y ∈ K a, ∀ l : Λ,
        dist (f (l, x)) (f (l, y)) < ε

end Poincare4D.PieceSmall
