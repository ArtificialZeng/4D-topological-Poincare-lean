import PieceTreeHeightsTarget

/-!
# Ideal design P4a: Cantor-valued heights when the next pieces depend on the values (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §5. In Freedman's design the tubes over the lower third
and over the upper third of a cell are different (pp. 398–402). So the sub-pieces of a piece of the disk are the
traces of the tubes over the third that contains the piece's value: the next pieces depend on the current values.
`pieceTreeHeights_holds` is the case of a fixed tree.

* `DigitPieceSystem X Lab`: labels with a compact piece `K ℓ`, a Cantor word `word ℓ`, and for each digit `d` a
  finite set `sub ℓ d` of children, with `word = word ℓ ++ [d]`, parent `ℓ`, pieces in the interior of `K ℓ` and
  pairwise disjoint. Children for the two digits may overlap.
* `side w a`: whether `a` lies to the right of the gap of `w`.
* `next S s b`: the children of the labels of `s` on the side of their values.
* `StageInv S s θ b ε`: on the finite set `s` of realized labels, `θ` is continuous and equals the Cantor exit level
  `b ℓ` on `K ℓ`; distinct values are `8 ε` apart; every `y` within `4 ε` of `b ℓ` avoids every closed gap of word
  length `≤ |word ℓ|`; the pieces of `s` are pairwise disjoint.

**`digitPieceHeightsTarget`.** From a stage on a finite set `s₀` there are realized sets `s j`, stages and a limit
`θInf` with:
- `s (j + 1) = next S (s j) (b j)`, every stage satisfies `StageInv`, `ε (j + 1) ≤ ε j / 2`, child values within
  `ε j` of the parent's, `θ (j + 1) = θ j` off the interiors of the pieces of `s j`, `|θ (j + 1) − θ j| ≤ ε j`;
- `θInf` continuous, uniform limit, `|θInf − θ j| ≤ 2 ε j`, `θInf = θ₀` off the interiors of the pieces of `s₀`;
- on a realized piece the limit is within `2 ε j` of its value, avoids every closed gap of word length
  `≤ |word ℓ|`, and lies on the same side of the gap of `word ℓ` as the value;
- points of different realized pieces of one stage have limit heights `4 ε j` apart;
- **exactness**: a child (for either digit) of a realized label, at a point whose limit height lies on that digit's
  side of the parent's gap, is realized;
- `θInf` is injective on every set whose points are separated by realized pieces.

No tube, disk or design appears. Not claimed: any geometry.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.DigitPieceHeights

open Set Metric Filter Topology
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels)

/-- A piece system whose children depend on a digit. -/
structure DigitPieceSystem (X : Type) [MetricSpace X] (Lab : Type) where
  K : Lab → Set X
  word : Lab → List Bool
  sub : Lab → Bool → Finset Lab
  par : Lab → Lab
  isCompact : ∀ ℓ, IsCompact (K ℓ)
  sub_par : ∀ ℓ d, ∀ ℓ' ∈ sub ℓ d, par ℓ' = ℓ
  sub_word : ∀ ℓ d, ∀ ℓ' ∈ sub ℓ d, word ℓ' = word ℓ ++ [d]
  sub_nest : ∀ ℓ d, ∀ ℓ' ∈ sub ℓ d, K ℓ' ⊆ interior (K ℓ)
  sub_disjoint : ∀ ℓ d, ∀ ℓ' ∈ sub ℓ d, ∀ ℓ'' ∈ sub ℓ d, ℓ' ≠ ℓ'' → Disjoint (K ℓ') (K ℓ'')

/-- Whether `a` lies to the right of the gap of the word `w`. -/
def side (w : List Bool) (a : ℝ) : Bool := decide (rightEndpoint w < a)

/-- The statement "`t` is on the side `d` of the gap of `w`". -/
def OnSide (w : List Bool) (d : Bool) (t : ℝ) : Prop :=
  if d then rightEndpoint w < t else t < leftEndpoint w

variable {X : Type} [MetricSpace X] {Lab : Type}

/-- The children of the labels of `s` on the side of their values. -/
def next [DecidableEq Lab] (S : DigitPieceSystem X Lab) (s : Finset Lab) (b : Lab → ℝ) : Finset Lab :=
  s.biUnion fun ℓ => S.sub ℓ (side (S.word ℓ) (b ℓ))

/-- The stage invariant on a finite set of realized labels. -/
def StageInv (S : DigitPieceSystem X Lab) (s : Finset Lab) (θ : X → ℝ) (b : Lab → ℝ) (ε : ℝ) : Prop :=
  Continuous θ ∧
  (∀ ℓ ∈ s, ∀ p ∈ S.K ℓ, θ p = b ℓ) ∧
  (∀ ℓ ∈ s, b ℓ ∈ cantorExitLevels) ∧
  0 < ε ∧
  (∀ ℓ ∈ s, ∀ ℓ' ∈ s, ℓ ≠ ℓ' → 8 * ε ≤ |b ℓ - b ℓ'|) ∧
  (∀ ℓ ∈ s, ∀ y : ℝ, |y - b ℓ| < 4 * ε → ∀ v : List Bool, v.length ≤ (S.word ℓ).length → y ∉ closedGap v) ∧
  (∀ ℓ ∈ s, ∀ ℓ' ∈ s, ℓ ≠ ℓ' → Disjoint (S.K ℓ) (S.K ℓ'))

/-- **Cantor-valued heights on a digit-dependent piece system.** -/
def digitPieceHeightsTarget : Prop :=
  ∀ {X : Type} [MetricSpace X] {Lab : Type} [DecidableEq Lab] (S : DigitPieceSystem X Lab) (s₀ : Finset Lab)
    (θ₀ : X → ℝ) (b₀ : Lab → ℝ) (ε₀ : ℝ), StageInv S s₀ θ₀ b₀ ε₀ →
    ∃ (s : ℕ → Finset Lab) (θ : ℕ → X → ℝ) (b : ℕ → Lab → ℝ) (ε : ℕ → ℝ) (θInf : X → ℝ),
      s 0 = s₀ ∧ θ 0 = θ₀ ∧ b 0 = b₀ ∧ ε 0 = ε₀ ∧
      (∀ j, s (j + 1) = next S (s j) (b j)) ∧
      (∀ j, StageInv S (s j) (θ j) (b j) (ε j)) ∧
      (∀ j, ε (j + 1) ≤ ε j / 2) ∧
      (∀ j, ∀ ℓ ∈ s (j + 1), |b (j + 1) ℓ - b j (S.par ℓ)| < ε j) ∧
      (∀ j p, (∀ ℓ ∈ s j, p ∉ interior (S.K ℓ)) → θ (j + 1) p = θ j p) ∧
      (∀ j p, |θ (j + 1) p - θ j p| ≤ ε j) ∧
      Continuous θInf ∧ TendstoUniformly θ θInf atTop ∧
      (∀ j p, |θInf p - θ j p| ≤ 2 * ε j) ∧
      (∀ p, (∀ ℓ ∈ s₀, p ∉ interior (S.K ℓ)) → θInf p = θ₀ p) ∧
      (∀ j, ∀ ℓ ∈ s j, ∀ p ∈ S.K ℓ, |θInf p - b j ℓ| ≤ 2 * ε j ∧
        (∀ v : List Bool, v.length ≤ (S.word ℓ).length → θInf p ∉ closedGap v) ∧
        OnSide (S.word ℓ) (side (S.word ℓ) (b j ℓ)) (θInf p)) ∧
      (∀ j, ∀ ℓ ∈ s j, ∀ ℓ' ∈ s j, ℓ ≠ ℓ' → ∀ p ∈ S.K ℓ, ∀ p' ∈ S.K ℓ', 4 * ε j ≤ |θInf p - θInf p'|) ∧
      (∀ j, ∀ ℓ ∈ s j, ∀ (d : Bool), ∀ ℓ' ∈ S.sub ℓ d, ∀ p ∈ S.K ℓ', OnSide (S.word ℓ) d (θInf p) →
        ℓ' ∈ s (j + 1)) ∧
      (∀ Γ : Set X, (∀ p ∈ Γ, ∀ p' ∈ Γ, p ≠ p' →
          ∃ j, ∃ ℓ ∈ s j, ∃ ℓ' ∈ s j, ℓ ≠ ℓ' ∧ p ∈ S.K ℓ ∧ p' ∈ S.K ℓ') → InjOn θInf Γ)

end Poincare4D.DigitPieceHeights
