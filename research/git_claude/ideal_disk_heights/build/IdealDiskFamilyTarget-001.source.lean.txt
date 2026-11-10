import IdealPathDesignTarget

/-!
# Ideal design P5a: the heights of all disks of a path design (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §7 (the outer induction); Freedman 1982, pp. 408–409.
`idealDiskHeightsTarget` gives one disk. Here every tube `p ∈ P e` of a path design gets its disk height, and the
disks over a word are built after the disks over its proper prefixes, inside their clearances.

* `lastSign p`: the sign bit of the last step of `p` (the sign bit of the capsule of the tube `p`).
* `IsDiskHeight e s R ε κ W θ`: the conclusions of `idealDiskHeightsTarget` for one disk, as a predicate.

**`idealDiskFamilyTarget`.** For every path design `P` and every positive tolerance `ρ : List Bool → ℝ` there are
`ε κ : List Bool → ℝ`, `W` and `θ` (indexed by a word and a path) with:
1. `0 < ε e`, `0 < κ e`, `ε e + κ e ≤ ρ e`;
2. for every `p ∈ P e`: `IsDiskHeight e (lastSign p) (relBelow P e p) (ε e) (κ e) (W e p) (θ e p)`;
3. **separation from the ancestors.** Let `p ∈ P e`, `r` a path below `p` over `e ++ w`, and `x` a hatch point of
   the disk of `(e, p)` in the tube of `r` whose height is on the word `w`. Then for every digit `d` that height is
   more than `ε e' + κ e'` away from the closed gap of `e' = e ++ w ++ [d]`, and it differs from every height of
   every disk over `e'`;
4. every height of a disk over `e` is less than `ε e + κ e` away from the closed gap of `e`.

Items 3 and 4 are statements about heights only. With the spatial facts of the design (a disk lies in the
sub-solid-torus of its last step; a later disk lies inside the tubes of its ancestors) they give the disjointness
of the disks (SPEC §7, cases 1–3).

Not claimed: the four-dimensional design, disjointness of the disks as sets, the decomposition, shrinking,
standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking (IsFlatTwoCell)
open Poincare4D.BingShrinking.Whitehead (spanMap hatchHomeo boxHeight spanHatchLow spanHatchHigh truncEdge
  truncDisk heightLift spanDomain spanOpenBox)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.DigitPieceHeights (OnSide)

/-- The sign bit of the last step of a path (`false` for the empty path). -/
def lastSign (p : List Step) : Bool := (p.getLast?.map fun st => st.s).getD false

/-- The facts about the height of one disk: the conclusions of `idealDiskHeightsTarget`. -/
def IsDiskHeight (e : List Bool) (s : Bool) (R : List Bool → Set (List Step)) (ε κ W : ℝ) (θ : ℝ × ℝ → ℝ) :
    Prop :=
  gapHalfWidth e < W ∧ W < gapHalfWidth e + ε ∧
  gapCentre e - W ∈ cantorExitLevels ∧ gapCentre e + W ∈ cantorExitLevels ∧
  Continuous θ ∧
  (∀ p, |θ p - (gapCentre e + boxHeight W p)| ≤ κ) ∧
  (∀ p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) →
    θ p = gapCentre e + boxHeight W p) ∧
  (∀ p ∈ truncEdge 2, θ p = gapCentre e) ∧
  (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θ (r, 0) ≠ θ (r + 2 * π, 0)) ∧
  InjOn (heightLift θ) spanDomain ∧
  IsFlatTwoCell (heightLift θ '' truncDisk 2) ∧
  Disjoint (heightLift θ '' truncDisk 2) (spanOpenBox 2 (gapCentre e) (gapHalfWidth e)) ∧
  (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → OnSide e h (θ (hatchHomeo h z))) ∧
  (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ (w : List Bool), ∀ r ∈ R w,
    spanMap (hatchHomeo h z) ∈ coreTube s r → OnWord e w (θ (hatchHomeo h z)) →
    ∀ v : List Bool, v.length ≤ e.length + w.length + 1 → θ (hatchHomeo h z) ∉ closedGap v) ∧
  (∀ (w v : List Bool), v.length ≤ e.length + w.length + 1 → ∃ δ : ℝ, 0 < δ ∧
    ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ r ∈ R w, spanMap (hatchHomeo h z) ∈ coreTube s r →
      OnWord e w (θ (hatchHomeo h z)) → ∀ y ∈ closedGap v, δ ≤ |θ (hatchHomeo h z) - y|) ∧
  InjOn θ {p | ∃ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 ∧ p = hatchHomeo h z ∧
    ∀ j : ℕ, ∃ (w : List Bool) (r : List Step), w.length = j ∧ r ∈ R w ∧
      spanMap p ∈ coreTube s r ∧ OnWord e w (θ p)}

/-- **The heights of all disks of a path design.** -/
def idealDiskFamilyTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → ∀ ρ : List Bool → ℝ, (∀ e, 0 < ρ e) →
    ∃ (ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
      (∀ e, 0 < ε e ∧ 0 < κ e ∧ ε e + κ e ≤ ρ e) ∧
      (∀ e, ∀ p ∈ P e, IsDiskHeight e (lastSign p) (relBelow P e p) (ε e) (κ e) (W e p) (θ e p)) ∧
      (∀ (e w : List Bool) (d : Bool), ∀ p ∈ P e, ∀ r ∈ relBelow P e p w, ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 →
        spanMap (hatchHomeo h z) ∈ coreTube (lastSign p) r → OnWord e w (θ e p (hatchHomeo h z)) →
        (∀ y ∈ closedGap (e ++ w ++ [d]),
          ε (e ++ w ++ [d]) + κ (e ++ w ++ [d]) < |θ e p (hatchHomeo h z) - y|) ∧
        (∀ p' ∈ P (e ++ w ++ [d]), ∀ x' : ℝ × ℝ,
          θ e p (hatchHomeo h z) ≠ θ (e ++ w ++ [d]) p' x')) ∧
      (∀ e, ∀ p ∈ P e, ∀ x : ℝ × ℝ, ∃ y ∈ closedGap e, |θ e p x - y| < ε e + κ e)

end Poincare4D.IdealDesign
