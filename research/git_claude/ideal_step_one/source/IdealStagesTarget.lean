import IdealDisksTarget

/-!
# Ideal design I5a: the four-dimensional stages of a path design (frozen target)

Freedman 1982, p. 402 and Theorem 7.4 Addendum D (p. 424): the decomposition of the standard handle into the
generalized Whitehead continua has a defining sequence of four-dimensional solid tori, `X_n = ⋃ X_n^e × I(e)`.
Here the stage pieces are `tube p × (padded cell of e)`, for the tubes `p ∈ P e` of a path design.

* `cellN e`: the cell of the word `e` (the interval `[wordMap e 0, wordMap e 1]`), padded on both sides by
  `(1/3)^|e| / 10`. The padding makes the pieces of depth `n + 1` lie in the interior of the height range of the
  pieces of depth `n`, which the shrinking charts need; the padded cells of different words of one length are still
  disjoint, and the intersection over all depths is unchanged.
* `piece4 e p`: the points of `Ambient` whose space point lies in the tube of `p` and whose height lies in
  `cellN e`. `stage4 P n`: the union of the pieces over the words of length `n`.

**`idealStagesTarget`.** For every path design `P`:
1. every piece is compact and connected;
2. two pieces of one depth with different indices are disjoint;
3. every piece over `e ++ [d]` lies in a piece over `e`; the stages are decreasing and compact;
4. the connected component of a stage at a point of a piece lies in that piece;
5. the closed hole of `(e, p)` lies in the piece of `(e, p)`;
6. every depth has finitely many pieces.

Not claimed: shrinking, the quotient, Theorem 7.4, Theorem 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT Ambient)
open DS045CantorGapIntervals (wordMap)

/-- The padding of the cells of depth `n`. -/
def cellPad (n : ℕ) : ℝ := (1 / 3 : ℝ) ^ n / 10

/-- The padded cell of the word `e`. -/
def cellN (e : List Bool) : Set ℝ := Icc (wordMap e 0 - cellPad e.length) (wordMap e 1 + cellPad e.length)

/-- The four-dimensional piece of the tube `p` over the word `e`. -/
def piece4 (e : List Bool) (p : List Step) : Set Ambient :=
  {X | (X.1, X.2.2) ∈ pathMap p '' stageT ∧ X.2.1 ∈ cellN e}

/-- The stage of depth `n` of a path design. -/
def stage4 (P : List Bool → Set (List Step)) (n : ℕ) : Set Ambient :=
  ⋃ e : List Bool, ⋃ (_ : e.length = n), ⋃ p ∈ P e, piece4 e p

/-- **The four-dimensional stages of a path design.** -/
def idealStagesTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P →
    (∀ (e : List Bool) (p : List Step), IsCompact (piece4 e p) ∧ IsConnected (piece4 e p)) ∧
    (∀ (e e' : List Bool) (p p' : List Step), e.length = e'.length → p ∈ P e → p' ∈ P e' → (e ≠ e' ∨ p ≠ p') →
      Disjoint (piece4 e p) (piece4 e' p')) ∧
    (∀ (e : List Bool) (d : Bool), ∀ p' ∈ P (e ++ [d]), ∃ p ∈ P e, piece4 (e ++ [d]) p' ⊆ piece4 e p) ∧
    (∀ n : ℕ, stage4 P (n + 1) ⊆ stage4 P n) ∧
    (∀ n : ℕ, IsCompact (stage4 P n)) ∧
    (∀ (e : List Bool), ∀ p ∈ P e, ∀ x ∈ piece4 e p,
      connectedComponentIn (stage4 P e.length) x ⊆ piece4 e p) ∧
    (∀ (e : List Bool), ∀ p ∈ P e, closedHole e p ⊆ piece4 e p) ∧
    (∀ n : ℕ, {i : List Bool × List Step | i.1.length = n ∧ i.2 ∈ P i.1}.Finite)

end Poincare4D.IdealDesign
