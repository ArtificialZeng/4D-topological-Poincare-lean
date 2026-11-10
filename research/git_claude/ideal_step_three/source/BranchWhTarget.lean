import IdealStepOneTarget
import PieceQuotientTarget

/-!
# Step 3 for a path design, leaf H2: the Whitehead decomposition of a tube along a Cantor branch (frozen target)

Freedman 1982, Theorem 7.4, Addendum A (p. 423): "the nondegenerate elements of a Whitehead decomposition are the
components of `⋂ Tᵢ`, where `Tᵢ` is a finite disjoint union of solid tori and `T_{i+1} ⊆ interior Tᵢ`". In the path
design the elements of Wh at one Cantor level are the level copies of such a three-dimensional decomposition, cut
out by the tubes over the words along the branch of that level. For the two end levels of the gap of a word `e`
the branches are `e, 1, 0, 0, …` (the upper end `rightEndpoint e`) and `e, 0, 1, 1, …` (the lower end
`leftEndpoint e`).

* `branchWord a j`: the word of the first `j` digits of a branch `a : ℕ → Bool`.
* `branchIdx P e a j = P (e ++ branchWord a j)`: the tubes of depth `j` along the branch `a` below `e`.
* `tube3 p = pathMap p '' stageT`: the three-dimensional tube of a path.
* `topBranch`, `botBranch`: the two branches of the end levels of a gap.

**`branchWhTarget`.** For every path design `P`:
1. for every word `e` and branch `a`, the tubes along the branch are a piece system in `Real.Angle × ℂ`
   (`IsPieceSystem (branchIdx P e a) tube3`: finitely many compact connected pairwise disjoint tubes per depth,
   nested);
2. for a point `X` at the height `rightEndpoint e`: `X` and `X'` lie in one piece of every stage if and only if `X'`
   has the height of `X` and the spatial parts of `X`, `X'` lie in one tube of every depth along `topBranch`;
3. the same at the height `leftEndpoint e` with `botBranch`.

Not claimed: anything about the quotient of a tube by this decomposition, Theorem 7.4, Addenda C and E, Step 3,
Theorem 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking.Whitehead (stageT Ambient)
open Poincare4D.PieceQuotient (IsPieceSystem SamePiece)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- The word of the first `j` digits of a branch. -/
def branchWord (a : ℕ → Bool) (j : ℕ) : List Bool := (List.range j).map a

/-- The tubes of depth `j` along the branch `a` below the word `e`. -/
def branchIdx (P : List Bool → Set (List Step)) (e : List Bool) (a : ℕ → Bool) (j : ℕ) : Set (List Step) :=
  P (e ++ branchWord a j)

/-- The three-dimensional tube of a path. -/
def tube3 (p : List Step) : Set (Real.Angle × ℂ) := pathMap p '' stageT

/-- The branch of the upper end level of a gap: the digit `true`, then `false` for ever. -/
def topBranch (k : ℕ) : Bool := decide (k = 0)

/-- The branch of the lower end level of a gap: the digit `false`, then `true` for ever. -/
def botBranch (k : ℕ) : Bool := decide (k ≠ 0)

/-- **The Whitehead decomposition of a tube along a Cantor branch.** -/
def branchWhTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P →
    (∀ (e : List Bool) (a : ℕ → Bool), IsPieceSystem (branchIdx P e a) tube3) ∧
    (∀ (e : List Bool) (X X' : Ambient), X.2.1 = rightEndpoint e →
      ((∀ n : ℕ, SameStagePiece P n X X') ↔
        X'.2.1 = X.2.1 ∧
          ∀ j : ℕ, SamePiece (branchIdx P e topBranch) tube3 j (X.1, X.2.2) (X'.1, X'.2.2))) ∧
    (∀ (e : List Bool) (X X' : Ambient), X.2.1 = leftEndpoint e →
      ((∀ n : ℕ, SameStagePiece P n X X') ↔
        X'.2.1 = X.2.1 ∧
          ∀ j : ℕ, SamePiece (branchIdx P e botBranch) tube3 j (X.1, X.2.2) (X'.1, X'.2.2)))

end Poincare4D.IdealDesign
