import IdealDiskLimitTarget

/-!
# Ideal design P5: the disks of a path design (frozen target, capstone)

Freedman 1982, §6: the disks of the design in the standard handle and their properties (1)–(4), for a design whose
tubes depend on the Cantor branch (pp. 398–402). This statement only collects the leaves P5a–P5b-3b into one
existence statement and records a non-vacuous instance.

**`idealDisksTarget`.**
1. For every path design `P` without empty paths there is a disk family for the tolerance "half the gap width"
   (`IsDiskFamily`: the full one-disk package of `idealDiskHeightsTarget` for every tube, and the separation of
   every disk from its ancestors) such that:
   - every placed disk is a flat 2-cell of `Ambient`;
   - placed disks of different indices are disjoint;
   - a placed disk misses the closed hole of every other index and meets its own closed hole exactly in its
     boundary longitude;
   - the disk of a tube over `e ++ [d]` lies in the open tube of a tube over `e`, at heights closer to the closed
     gap of `e ++ [d]` than its width;
   - every limit set `limitSet t sel` (height on words of every length, nested selection of tubes) meets the union
     of all placed disks in at most one point.
2. `uniformDesign n₀ s₀ m` with `0 < m`, `0 < n₀` is a path design without empty paths and with nonempty levels.

Not claimed: the decomposition of the standard handle, Theorem 7.4, Lemma 8.1, Theorem 8.1, the comparison with
the actual Casson tubes, the `β` side, standardness, DET, Poincaré. The original theorem is INCOMPLETE.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking (IsFlatTwoCell)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)

/-- **The disks of a path design.** -/
def idealDisksTarget : Prop :=
  (∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
    ∃ (ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
      IsDiskFamily P (fun e => (rightEndpoint e - leftEndpoint e) / 2) ε κ W θ ∧
      (∀ e, ∀ p ∈ P e, IsFlatTwoCell (placedDisk p (θ e p))) ∧
      (∀ e, ∀ p ∈ P e, ∀ e', ∀ p' ∈ P e', (e ≠ e' ∨ p ≠ p') →
        Disjoint (placedDisk p (θ e p)) (placedDisk p' (θ e' p'))) ∧
      (∀ e, ∀ p ∈ P e, ∀ e', ∀ p' ∈ P e', (e ≠ e' ∨ p ≠ p') →
        Disjoint (placedDisk p (θ e p)) (closedHole e' p')) ∧
      (∀ e, ∀ p ∈ P e, placedDisk p (θ e p) ∩ closedHole e p = placedEdge p (θ e p)) ∧
      (∀ (e : List Bool) (d : Bool), ∀ p ∈ P (e ++ [d]), ∃ q ∈ P e, placedDisk p (θ (e ++ [d]) p) ⊆
        {X : Ambient | (X.1, X.2.2) ∈ pathMap q '' ((univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2) ∧
          ∃ y ∈ closedGap (e ++ [d]), |X.2.1 - y| < rightEndpoint (e ++ [d]) - leftEndpoint (e ++ [d])}) ∧
      (∀ (t : ℝ) (sel : List Bool → List Step),
        (∀ n : ℕ, ∃ e : List Bool, e.length = n ∧ OnWord [] e t) →
        (∀ e : List Bool, OnWord [] e t → sel e ∈ P e) →
        (∀ (e : List Bool) (d : Bool), OnWord [] (e ++ [d]) t → sel e <+: sel (e ++ [d])) →
        (limitSet t sel ∩ ⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p)).Subsingleton)) ∧
  (∀ (n₀ : ℕ) (s₀ : Bool) (m : ℕ), 0 < m → 0 < n₀ →
    IsPathDesign (uniformDesign n₀ s₀ m) ∧ (∀ e, ([] : List Step) ∉ uniformDesign n₀ s₀ m e) ∧
    ∀ e : List Bool, (uniformDesign n₀ s₀ m e).Nonempty)

end Poincare4D.IdealDesign
