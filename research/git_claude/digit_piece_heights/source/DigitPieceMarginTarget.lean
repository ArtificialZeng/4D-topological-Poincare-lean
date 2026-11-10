import DigitPieceHeightsTarget

/-!
# Ideal design P4a′: Cantor-valued heights with a deeper gap margin (frozen target)

`digitPieceHeightsTarget` keeps, around every value of a realized piece, a margin free of the closed gaps of word
length at most that of the piece. One disk of a design needs one level more: the heights of an ancestor disk on a
piece over the cell `w` must stay away from the closed gaps of the cells `w ++ [d]`, because the disks of the tubes
over `w ++ [d]` live at those heights (outer induction, Freedman 1982, pp. 408–409). The margin depth is a parameter.

* `StageInvM m S s θ b ε`: as `StageInv`, with the margin clause for word length `≤ |word ℓ| + m`.

**`digitPieceMarginTarget`.** For every `m`, from a stage satisfying `StageInvM m` there are realized sets `s j`,
stages and a limit `θInf` with the conclusions of `digitPieceHeightsTarget`, where now:
- every stage satisfies `StageInvM m`;
- on a realized piece the limit avoids every closed gap `v` of word length `≤ |word ℓ| + m` and lies on the same
  side of each such gap as the value;
- for EVERY stage `j`, `θInf = θ j` off the interiors of the pieces of `s j`.

`m = 0` gives the earlier statement. No tube, disk or design appears. Not claimed: any geometry.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.DigitPieceHeights

open Set Metric Filter Topology
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels)

variable {X : Type} [MetricSpace X] {Lab : Type}

/-- The stage invariant with margin depth `m`. -/
def StageInvM (m : ℕ) (S : DigitPieceSystem X Lab) (s : Finset Lab) (θ : X → ℝ) (b : Lab → ℝ) (ε : ℝ) : Prop :=
  Continuous θ ∧
  (∀ ℓ ∈ s, ∀ p ∈ S.K ℓ, θ p = b ℓ) ∧
  (∀ ℓ ∈ s, b ℓ ∈ cantorExitLevels) ∧
  0 < ε ∧
  (∀ ℓ ∈ s, ∀ ℓ' ∈ s, ℓ ≠ ℓ' → 8 * ε ≤ |b ℓ - b ℓ'|) ∧
  (∀ ℓ ∈ s, ∀ y : ℝ, |y - b ℓ| < 4 * ε → ∀ v : List Bool, v.length ≤ (S.word ℓ).length + m → y ∉ closedGap v) ∧
  (∀ ℓ ∈ s, ∀ ℓ' ∈ s, ℓ ≠ ℓ' → Disjoint (S.K ℓ) (S.K ℓ'))

/-- **Cantor-valued heights on a digit-dependent piece system, with margin depth `m`.** -/
def digitPieceMarginTarget : Prop :=
  ∀ (m : ℕ) {X : Type} [MetricSpace X] {Lab : Type} [DecidableEq Lab] (S : DigitPieceSystem X Lab)
    (s₀ : Finset Lab) (θ₀ : X → ℝ) (b₀ : Lab → ℝ) (ε₀ : ℝ), StageInvM m S s₀ θ₀ b₀ ε₀ →
    ∃ (s : ℕ → Finset Lab) (θ : ℕ → X → ℝ) (b : ℕ → Lab → ℝ) (ε : ℕ → ℝ) (θInf : X → ℝ),
      s 0 = s₀ ∧ θ 0 = θ₀ ∧ b 0 = b₀ ∧ ε 0 = ε₀ ∧
      (∀ j, s (j + 1) = next S (s j) (b j)) ∧
      (∀ j, StageInvM m S (s j) (θ j) (b j) (ε j)) ∧
      (∀ j, ε (j + 1) ≤ ε j / 2) ∧
      (∀ j, ∀ ℓ ∈ s (j + 1), |b (j + 1) ℓ - b j (S.par ℓ)| < ε j) ∧
      (∀ j p, (∀ ℓ ∈ s j, p ∉ interior (S.K ℓ)) → θ (j + 1) p = θ j p) ∧
      (∀ j p, |θ (j + 1) p - θ j p| ≤ ε j) ∧
      Continuous θInf ∧ TendstoUniformly θ θInf atTop ∧
      (∀ j p, |θInf p - θ j p| ≤ 2 * ε j) ∧
      (∀ j p, (∀ ℓ ∈ s j, p ∉ interior (S.K ℓ)) → θInf p = θ j p) ∧
      (∀ j, ∀ ℓ ∈ s j, ∀ p ∈ S.K ℓ, |θInf p - b j ℓ| ≤ 2 * ε j ∧
        (∀ v : List Bool, v.length ≤ (S.word ℓ).length + m →
          θInf p ∉ closedGap v ∧ OnSide v (side v (b j ℓ)) (θInf p))) ∧
      (∀ j, ∀ ℓ ∈ s j, ∀ ℓ' ∈ s j, ℓ ≠ ℓ' → ∀ p ∈ S.K ℓ, ∀ p' ∈ S.K ℓ', 4 * ε j ≤ |θInf p - θInf p'|) ∧
      (∀ j, ∀ ℓ ∈ s j, ∀ (d : Bool), ∀ ℓ' ∈ S.sub ℓ d, ∀ p ∈ S.K ℓ', OnSide (S.word ℓ) d (θInf p) →
        ℓ' ∈ s (j + 1)) ∧
      (∀ Γ : Set X, (∀ p ∈ Γ, ∀ p' ∈ Γ, p ≠ p' →
          ∃ j, ∃ ℓ ∈ s j, ∃ ℓ' ∈ s j, ℓ ≠ ℓ' ∧ p ∈ S.K ℓ ∧ p' ∈ S.K ℓ') → InjOn θInf Γ)

end Poincare4D.DigitPieceHeights
