import IdealPlacementTarget

/-!
# Ideal design P5b-2a: the spatial facts of the placed capsules (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §7. With `idealDiskFamilyTarget` (heights) these are
the inputs of the disjointness of the disks.

* `lastStep p`: the last step of a path; `placeOf p = placeMap p.dropLast (lastStep p)` is the placement of the
  capsule of the tube `p`.

**`idealDiskSpatialTarget`.**
1. **Heights near a closed gap are on the word.** If `t` is closer to the closed gap of `e` than the width of that
   gap, then `t` lies on the side `d` of the gap of `u` for every prefix `u ++ [d]` of `e`.
2. For `p ≠ []`: `p = p.dropLast ++ [lastStep p]` and `lastSign p = (lastStep p).s`.
3. The capsule of `a ++ t :: u` lies in the sub-solid-torus of the step `t` in the frame of `a`. So two paths that
   first differ at two ports of one valence have disjoint capsules.
4. A point of the capsule of `p` that lies in the open tube of `p` is a hatch point.
5. A point of the capsule of `p` that lies in the tube of `p ++ r` lies in `coreTube (lastSign p) r`.
6. The capsule of `p ++ r`, `r ≠ []`, lies in the open tube of `p` and in the tube of `p ++ r.dropLast`.

Not claimed: disjointness of the disks, holes, nullity, the decomposition, shrinking, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT spanMap spanDomain truncDisk hatchHomeo)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)
open Poincare4D.DigitPieceHeights (OnSide)

/-- The last step of a path (a default step for the empty path). -/
def lastStep (p : List Step) : Step := p.getLast?.getD ⟨1, 0, false⟩

/-- The placement of the capsule of the tube `p`. -/
def placeOf (p : List Step) : Real.Angle × ℂ → Real.Angle × ℂ := placeMap p.dropLast (lastStep p)

/-- **The spatial facts of the placed capsules.** -/
def idealDiskSpatialTarget : Prop :=
  (∀ (e : List Bool) (t y : ℝ), y ∈ closedGap e → |t - y| < rightEndpoint e - leftEndpoint e →
    ∀ (u : List Bool) (d : Bool), u ++ [d] <+: e → OnSide u d t) ∧
  (∀ p : List Step, p ≠ [] → p = p.dropLast ++ [lastStep p] ∧ lastSign p = (lastStep p).s) ∧
  (∀ (a : List Step) (t : Step) (u : List Step),
    placeOf (a ++ t :: u) '' (spanMap '' spanDomain) ⊆ pathMap a '' subTorus t) ∧
  (∀ (a : List Step) (t t' : Step) (u u' : List Step), t.n = t'.n → (t.k : ℕ) ≠ (t'.k : ℕ) →
    Disjoint (placeOf (a ++ t :: u) '' (spanMap '' spanDomain))
      (placeOf (a ++ t' :: u') '' (spanMap '' spanDomain))) ∧
  (∀ p : List Step, p ≠ [] → ∀ x ∈ truncDisk 2,
    placeOf p (spanMap x) ∈ pathMap p '' ((univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2) →
    ∃ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 ∧ x = hatchHomeo h z) ∧
  (∀ p : List Step, p ≠ [] → ∀ (r : List Step), ∀ x ∈ spanDomain,
    placeOf p (spanMap x) ∈ pathMap (p ++ r) '' stageT → spanMap x ∈ coreTube (lastSign p) r) ∧
  (∀ p r : List Step, r ≠ [] →
    placeOf (p ++ r) '' (spanMap '' spanDomain) ⊆ pathMap p '' ((univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2) ∧
    placeOf (p ++ r) '' (spanMap '' spanDomain) ⊆ pathMap (p ++ r.dropLast) '' stageT)

end Poincare4D.IdealDesign
