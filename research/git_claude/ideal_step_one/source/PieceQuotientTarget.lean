import DefiningSequence

/-!
# Decompositions given by a piece system (frozen target, general topology)

Freedman 1982, p. 423: the nondegenerate elements of a Whitehead decomposition are "the components of `⋂ T_i`",
where `T_i` is a finite disjoint union of solid tori and `T_{i+1} ⊂ T_i`. This file states the general topology of
that situation once, for use with the stages of the design and with the stages adapted to a disk.

A **piece system** in a metric space `X`: index sets `S n` and pieces `K a` such that, at every depth `n`, there are
finitely many pieces `K a`, `a ∈ S n`, each compact and connected, pairwise disjoint, and every piece of depth
`n + 1` lies in a piece of depth `n`. `pieceStage S K n` is the union of the pieces of depth `n`.

A **quotient map** of the piece system (`IsPieceQuotient`): a continuous closed surjection `π` such that two points
have the same image exactly if they are equal or lie in one piece at every depth.

**`pieceQuotientTarget`.** For every piece system:
1. a quotient map onto a metric space exists;
2. for every quotient map `π` onto a metric space:
   * the stages are a defining sequence for `π` (`DefiningSequenceData`, module `DefiningSequence`);
   * the fibre of a point of `⋂ₙ pieceStage n` is its component in that intersection, and the fibre of every other
     point is the point;
   * if the stages shrink relative to a set `A` (`ShrinksInside`) and the stage of depth `1` lies in the interior of
     the stage of depth `0`, then for every `m` and `ε > 0` there is a homeomorphism `X ≃ₜ Y` within `ε` of `π`
     which agrees with `π` off the stage of depth `m + 1` and on `A`.

Not claimed: that any particular stages shrink (that is an input), anything about the design, standardness, DET,
Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.PieceQuotient

open Set
open Poincare4D.BingShrinking (DefiningSequenceData ShrinksInside)

/-- The stage of depth `n`: the union of the pieces of depth `n`. -/
def pieceStage {X ι : Type} (S : ℕ → Set ι) (K : ι → Set X) (n : ℕ) : Set X := ⋃ a ∈ S n, K a

/-- Two points lie in one piece of depth `n`. -/
def SamePiece {X ι : Type} (S : ℕ → Set ι) (K : ι → Set X) (n : ℕ) (x y : X) : Prop :=
  ∃ a ∈ S n, x ∈ K a ∧ y ∈ K a

/-- A piece system: at every depth finitely many compact connected pairwise disjoint pieces, and every piece of
the next depth lies in a piece of the present depth. -/
structure IsPieceSystem {X ι : Type} [TopologicalSpace X] (S : ℕ → Set ι) (K : ι → Set X) : Prop where
  finite : ∀ n : ℕ, (S n).Finite
  compact : ∀ n : ℕ, ∀ a ∈ S n, IsCompact (K a)
  connected : ∀ n : ℕ, ∀ a ∈ S n, IsConnected (K a)
  disjoint : ∀ n : ℕ, ∀ a ∈ S n, ∀ b ∈ S n, a ≠ b → Disjoint (K a) (K b)
  nest : ∀ n : ℕ, ∀ b ∈ S (n + 1), ∃ a ∈ S n, K b ⊆ K a

/-- A quotient map of the decomposition of a piece system. -/
def IsPieceQuotient {X ι : Type} [TopologicalSpace X] (S : ℕ → Set ι) (K : ι → Set X) {Y : Type}
    [TopologicalSpace Y] (π : X → Y) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ IsClosedMap π ∧
    ∀ x y : X, π x = π y ↔ x = y ∨ ∀ n : ℕ, SamePiece S K n x y

/-- **The decomposition of a piece system.** -/
def pieceQuotientTarget : Prop :=
  ∀ {X : Type} [MetricSpace X] {ι : Type} (S : ℕ → Set ι) (K : ι → Set X), IsPieceSystem S K →
    (∃ (Y : Type) (_ : MetricSpace Y) (π : X → Y), IsPieceQuotient S K π) ∧
    ∀ {Y : Type} [MetricSpace Y] (π : X → Y), IsPieceQuotient S K π →
      DefiningSequenceData π (pieceStage S K) ∧
      (∀ x ∈ ⋂ n, pieceStage S K n, π ⁻¹' {π x} = connectedComponentIn (⋂ n, pieceStage S K n) x) ∧
      (∀ x, x ∉ ⋂ n, pieceStage S K n → π ⁻¹' {π x} = {x}) ∧
      ∀ A : Set X, ShrinksInside (pieceStage S K) A → pieceStage S K 1 ⊆ interior (pieceStage S K 0) →
        ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ h : X ≃ₜ Y,
          (∀ x, dist (h x) (π x) < ε) ∧ (∀ x, x ∉ pieceStage S K (m + 1) → h x = π x) ∧ ∀ x ∈ A, h x = π x

end Poincare4D.PieceQuotient
