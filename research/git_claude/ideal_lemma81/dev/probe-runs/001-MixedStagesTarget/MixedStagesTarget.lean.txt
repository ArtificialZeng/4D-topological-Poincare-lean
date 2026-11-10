import IdealStepOneTarget
import PieceQuotientTarget

/-!
# Mixed stages of a path design (frozen target)

The stages `stage4 P n` use tubes and cells of the same depth. For Lemma 8.1 one disk must meet every charted
torus in one trace disk only; the trace disks of one tube are separated by their heights, so the cells have to be
deeper than the tubes. The mixed stages take the cells of depth `L k` and the tubes over the first `N k` digits of
the word of the cell (`N k ≤ L k`).

* `mixIdx P N L k`: the pairs `(e, p)` with `|e| = L k` and `p ∈ P (e.take (N k))`.
* `mixPiece (e, p) = piece4 e p`; `mixStage P N L k` is the union of the pieces of depth `k`.

**`mixedStagesTarget`.** For a path design and monotone `N`, `L` with `N k ≤ L k` and `N` unbounded, the mixed
pieces form a piece system (`IsPieceSystem`, `PieceQuotientTarget`), and the intersection of the mixed stages is the
intersection of the stages `stage4 P n`.

By `pieceQuotient_holds` every Step 1 map of `P` is then a quotient map of the mixed piece system as well.

Not claimed: shrinking of the mixed stages, Lemma 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking.Whitehead (Ambient)
open Poincare4D.PieceQuotient (IsPieceSystem pieceStage)

/-- The indices of the mixed pieces of depth `k`. -/
def mixIdx (P : List Bool → Set (List Step)) (N L : ℕ → ℕ) (k : ℕ) : Set (List Bool × List Step) :=
  {i | i.1.length = L k ∧ i.2 ∈ P (i.1.take (N k))}

/-- The piece of an index. -/
def mixPiece (i : List Bool × List Step) : Set Ambient := piece4 i.1 i.2

/-- The mixed stage of depth `k`. -/
def mixStage (P : List Bool → Set (List Step)) (N L : ℕ → ℕ) (k : ℕ) : Set Ambient :=
  pieceStage (mixIdx P N L) mixPiece k

/-- **Mixed stages of a path design.** -/
def mixedStagesTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P →
  ∀ (N L : ℕ → ℕ), Monotone N → Monotone L → (∀ k, N k ≤ L k) → (∀ n : ℕ, ∃ k, n ≤ N k) →
    IsPieceSystem (mixIdx P N L) mixPiece ∧ ⋂ k, mixStage P N L k = ⋂ n, stage4 P n

end Poincare4D.IdealDesign
