import IdealDiskSetsTarget

/-!
# Ideal design P5b-2b: the placed disks are flat and pairwise disjoint (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §7; Freedman 1982, §6, properties (1) and (2) of the
disks, for a path design.

* `IsDiskFamily P ρ ε κ W θ`: the conclusions of `idealDiskFamilyTarget` for the tolerance `ρ`, as a predicate on a
  family of heights. (`idealDiskFamily_holds` says that such a family exists for every positive `ρ`.)
* `placedDisk p θ = lift4 (placeOf p) '' (heightLift θ '' truncDisk 2)`: the disk of the tube `p` in
  `Ambient = Real.Angle × ℝ × ℂ`.

**`idealDiskDisjointTarget`.** Let `P` be a path design without empty paths, `ρ e` less than the width of the gap
of `e`, and `(ε, κ, W, θ)` a disk family for `ρ`. Then
1. every `placedDisk p (θ e p)`, `p ∈ P e`, is a flat 2-cell;
2. two placed disks with different indices `(e, p) ≠ (e', p')` are disjoint.

The statement is universal in the family, so later leaves (holes, limit elements, nullity) are about the same
disks.

Not claimed: avoidance of the holes, limit elements, nullity, the decomposition, shrinking, standardness, DET,
Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking (IsFlatTwoCell)
open Poincare4D.BingShrinking.Whitehead (spanMap hatchHomeo heightLift truncDisk Ambient)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)

/-- A disk family for the tolerance `ρ`: the conclusions of `idealDiskFamilyTarget`. -/
def IsDiskFamily (P : List Bool → Set (List Step)) (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ)
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) : Prop :=
  (∀ e, 0 < ε e ∧ 0 < κ e ∧ ε e + κ e ≤ ρ e) ∧
  (∀ e, ∀ p ∈ P e, IsDiskHeight e (lastSign p) (relBelow P e p) (ε e) (κ e) (W e p) (θ e p)) ∧
  (∀ (e w : List Bool) (d : Bool), ∀ p ∈ P e, ∀ r ∈ relBelow P e p w, ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 →
    spanMap (hatchHomeo h z) ∈ coreTube (lastSign p) r → OnWord e w (θ e p (hatchHomeo h z)) →
    (∀ y ∈ closedGap (e ++ w ++ [d]),
      ε (e ++ w ++ [d]) + κ (e ++ w ++ [d]) < |θ e p (hatchHomeo h z) - y|) ∧
    (∀ p' ∈ P (e ++ w ++ [d]), ∀ x' : ℝ × ℝ,
      θ e p (hatchHomeo h z) ≠ θ (e ++ w ++ [d]) p' x')) ∧
  (∀ e, ∀ p ∈ P e, ∀ x : ℝ × ℝ, ∃ y ∈ closedGap e, |θ e p x - y| < ε e + κ e)

/-- The placed disk of the tube `p` with the height `θ`. -/
def placedDisk (p : List Step) (θ : ℝ × ℝ → ℝ) : Set Ambient :=
  lift4 (placeOf p) '' (heightLift θ '' truncDisk 2)

/-- **The placed disks are flat and pairwise disjoint.** -/
def idealDiskDisjointTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsFlatTwoCell (placedDisk p (θ e p))) ∧
    (∀ e, ∀ p ∈ P e, ∀ e', ∀ p' ∈ P e', (e ≠ e' ∨ p ≠ p') →
      Disjoint (placedDisk p (θ e p)) (placedDisk p' (θ e' p')))

end Poincare4D.IdealDesign
