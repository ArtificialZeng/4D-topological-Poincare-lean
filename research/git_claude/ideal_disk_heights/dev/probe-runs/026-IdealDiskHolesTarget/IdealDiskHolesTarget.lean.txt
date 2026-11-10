import IdealDiskDisjointTarget

/-!
# Ideal design P5b-3a: the placed disks and the closed holes (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §7; Freedman 1982, §6 property (1) and the shape of
a type II element (§8: the disk meets its solid torus along one boundary circle at the middle level).

* `closedHole e p`: the closed hole of the tube `p` over the word `e`, the tube times the closed gap of `e`.
* `placedEdge p θ`: the boundary longitude of the placed disk, the image of the truncated boundary.

**`idealDiskHolesTarget`.** Under the hypotheses of `idealDiskDisjointTarget` (a path design without empty paths,
`ρ e` below the gap width, a disk family for `ρ`):
1. a placed disk misses the closed hole of every other index: `(e, p) ≠ (e', p')` gives
   `Disjoint (placedDisk p (θ e p)) (closedHole e' p')`;
2. a placed disk meets its own closed hole exactly in its boundary longitude:
   `placedDisk p (θ e p) ∩ closedHole e p = placedEdge p (θ e p)`;
3. the disk of a tube over `e ++ [d]` lies in the open tube of a tube over `e`, at heights closer to the closed gap
   of `e ++ [d]` than the width of that gap. (After the Whitehead continua are collapsed these stage pieces are
   small; this is the source of the null property of the disks in Freedman's Step 2.)

Not claimed: the limit elements (next leaf), the decomposition, shrinking, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT heightLift truncEdge Ambient)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)

/-- The closed hole of the tube `p` over the word `e`. -/
def closedHole (e : List Bool) (p : List Step) : Set Ambient :=
  {X | (X.1, X.2.2) ∈ pathMap p '' stageT ∧ X.2.1 ∈ closedGap e}

/-- The boundary longitude of the placed disk of the tube `p`. -/
def placedEdge (p : List Step) (θ : ℝ × ℝ → ℝ) : Set Ambient :=
  lift4 (placeOf p) '' (heightLift θ '' truncEdge 2)

/-- **The placed disks and the closed holes.** -/
def idealDiskHolesTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, ∀ e', ∀ p' ∈ P e', (e ≠ e' ∨ p ≠ p') →
      Disjoint (placedDisk p (θ e p)) (closedHole e' p')) ∧
    (∀ e, ∀ p ∈ P e, placedDisk p (θ e p) ∩ closedHole e p = placedEdge p (θ e p)) ∧
    (∀ (e : List Bool) (d : Bool), ∀ p ∈ P (e ++ [d]), ∃ q ∈ P e, placedDisk p (θ (e ++ [d]) p) ⊆
      {X : Ambient | (X.1, X.2.2) ∈ pathMap q '' ((univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2) ∧
        ∃ y ∈ closedGap (e ++ [d]), |X.2.1 - y| < rightEndpoint (e ++ [d]) - leftEndpoint (e ++ [d])})

end Poincare4D.IdealDesign
