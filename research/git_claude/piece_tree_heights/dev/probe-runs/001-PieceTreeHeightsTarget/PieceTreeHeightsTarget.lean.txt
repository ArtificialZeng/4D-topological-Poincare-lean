import WhiteheadRotatedRelevel
import WhiteheadCantorExitDense

/-!
# Lead plan I4a: Cantor-valued heights on an abstract tree of pieces (frozen target)

Freedman 1982, pp. 408–409, the sub-induction, in the form that does not depend on which pieces are used. The
accepted `relevelStep_holds` / `relevelLimit_holds` prove it for the original descendant pieces; their proofs use only
that the pieces are compact, pairwise disjoint at each depth, and that each child lies in the interior of its parent.
This target states exactly that.

* `IsPieceTree par K`: for every depth `j` a finite family `K j i` of compact sets, pairwise disjoint, with
  `K (j + 1) i ⊆ interior (K j (par j i))`. Empty pieces are allowed.
* `StageInv K k j θ b ε`: `θ` is continuous and equals the Cantor exit level `b i` on `K j i`; distinct values are
  `8 ε` apart; every `y` within `4 ε` of a value avoids every closed gap of word length `< k + j`.

**`pieceTreeHeightsTarget`.** From a piece tree and a stage at depth `0` there are stages `θ j, b j, ε j` at every
depth and a limit `θInf` such that:
- the stage at depth `0` is the given one, and every stage satisfies `StageInv`;
- `ε (j + 1) ≤ ε j / 2`; every child value is within `ε j` of its parent's; `θ (j + 1) = θ j` off the interiors of
  the depth-`j` pieces; `|θ (j + 1) − θ j| ≤ ε j`;
- `θInf` is continuous, the stages converge to it uniformly, and `|θInf − θ j| ≤ 2 ε j`;
- `θInf = θ 0` off the interiors of the depth-`0` pieces;
- on `K j i`, `θInf` is within `2 ε j` of `b j i` and avoids every closed gap of word length `< k + j`;
- points of different pieces of one depth have limit heights at least `4 ε j` apart;
- `θInf` is injective on every set whose points are separated by the pieces.

No particular pieces, tubes or disks appear. Not claimed: any geometry.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.PieceTreeHeights

open Set Metric Filter Topology
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels)

/-- A tree of pieces: compact, pairwise disjoint at each depth, each child in the interior of its parent. -/
structure IsPieceTree {X : Type} [MetricSpace X] {ι : ℕ → Type} (par : ∀ j, ι (j + 1) → ι j)
    (K : ∀ j, ι j → Set X) : Prop where
  isCompact : ∀ j i, IsCompact (K j i)
  disjoint : ∀ j (i i' : ι j), i ≠ i' → Disjoint (K j i) (K j i')
  nest : ∀ j (i : ι (j + 1)), K (j + 1) i ⊆ interior (K j (par j i))

/-- The stage invariant at depth `j`. -/
def StageInv {X : Type} [MetricSpace X] {ι : ℕ → Type} (K : ∀ j, ι j → Set X) (k j : ℕ) (θ : X → ℝ)
    (b : ι j → ℝ) (ε : ℝ) : Prop :=
  Continuous θ ∧
  (∀ i, ∀ p ∈ K j i, θ p = b i) ∧
  (∀ i, b i ∈ cantorExitLevels) ∧
  0 < ε ∧
  (∀ i i', i ≠ i' → 8 * ε ≤ |b i - b i'|) ∧
  (∀ (i : ι j) (y : ℝ), |y - b i| < 4 * ε → ∀ v : List Bool, v.length < k + j → y ∉ closedGap v)

/-- **Cantor-valued heights on an abstract tree of pieces.** -/
def pieceTreeHeightsTarget : Prop :=
  ∀ {X : Type} [MetricSpace X] {ι : ℕ → Type} [∀ j, Fintype (ι j)] (par : ∀ j, ι (j + 1) → ι j)
    (K : ∀ j, ι j → Set X) (k : ℕ), IsPieceTree par K →
    ∀ (θ₀ : X → ℝ) (b₀ : ι 0 → ℝ) (ε₀ : ℝ), StageInv K k 0 θ₀ b₀ ε₀ →
    ∃ (θ : ℕ → X → ℝ) (b : ∀ j, ι j → ℝ) (ε : ℕ → ℝ) (θInf : X → ℝ),
      θ 0 = θ₀ ∧ b 0 = b₀ ∧ ε 0 = ε₀ ∧
      (∀ j, StageInv K k j (θ j) (b j) (ε j)) ∧
      (∀ j, ε (j + 1) ≤ ε j / 2) ∧
      (∀ j (i : ι (j + 1)), |b (j + 1) i - b j (par j i)| < ε j) ∧
      (∀ j p, (∀ i : ι j, p ∉ interior (K j i)) → θ (j + 1) p = θ j p) ∧
      (∀ j p, |θ (j + 1) p - θ j p| ≤ ε j) ∧
      Continuous θInf ∧ TendstoUniformly θ θInf atTop ∧
      (∀ j p, |θInf p - θ j p| ≤ 2 * ε j) ∧
      (∀ p, (∀ i : ι 0, p ∉ interior (K 0 i)) → θInf p = θ₀ p) ∧
      (∀ j (i : ι j), ∀ p ∈ K j i, |θInf p - b j i| ≤ 2 * ε j ∧
        ∀ v : List Bool, v.length < k + j → θInf p ∉ closedGap v) ∧
      (∀ j (i i' : ι j), i ≠ i' → ∀ p ∈ K j i, ∀ p' ∈ K j i', 4 * ε j ≤ |θInf p - θInf p'|) ∧
      (∀ Γ : Set X, (∀ p ∈ Γ, ∀ p' ∈ Γ, p ≠ p' → ∃ j, ∃ i i' : ι j, i ≠ i' ∧ p ∈ K j i ∧ p' ∈ K j i') →
        InjOn θInf Γ)

end Poincare4D.PieceTreeHeights
