import IdealHatchPiecesTarget
import DigitPieceMarginTarget

/-!
# Ideal design P4b: the heights of one disk of a path design (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §4–§5; Freedman 1982, pp. 408–409, for one disk. The
October prototype `exists_rotated_subinduction` did this for one fixed tower. Here the tubes below the disk's tube
depend on the Cantor cell (Freedman pp. 398–402).

The disk belongs to a tube over the cell of a word `e`; the last step of the tube has the sign bit `s`. The disk is
the accepted model capsule (`spanMap`, `truncDisk 2`, the two hatches `hatchHomeo h '' closedBall 0 2`) lifted by a
height `θ`.

* `IsRelDesign R`: the tubes below the disk's tube. `R w` is the finite set of relative paths over the cell
  `e ++ w`; `R [] = {[]}`; every path over `w ++ [d]` extends a path over `w` by a nonempty path (ext); two different
  paths over one word first differ at two steps with the same valence and different ports (anti).
  `coreTube s r` is the tube of `r` in the frame of the capsule (`IdealHatchPiecesTarget`).
* `OnWord e w t`: the height `t` lies on the sides prescribed by the digits of `w`: for every prefix `u ++ [d]` of
  `w`, on the side `d` of the gap of `e ++ u`. Every `t` in the cell of `e ++ w` satisfies it.

**`idealDiskHeightsTarget`.** For every word `e`, sign bit `s`, relative design `R`, exit tolerance `ε > 0` and
budget `κ > 0` there are `W` and a continuous `θ` with:
1. (as in the prototype) `gapHalfWidth e < W < gapHalfWidth e + ε`, both exits `gapCentre e ∓ W` are Cantor exit
   levels; `|θ − (gapCentre e + boxHeight W)| ≤ κ`, with equality off the interiors of the two hatches; `θ` is the
   gap centre on the truncated boundary; clasp separation, an injective lift, a flat 2-cell; the lifted disk misses
   the open box of the gap of `e`.
2. Hatch sides: on the hatch `h` the height lies on the side `h` of the gap of `e`.
3. **Gap avoidance.** A hatch point in the tube of `r ∈ R w` whose height is on the word `w` has its height in no
   closed gap of word length `≤ |e| + |w| + 1`. In particular it is not in the closed gap of `e ++ w`, the hole of
   that tube, and not in the closed gaps of the two sub-cells.
4. **Clearance.** For every `w` and every such gap there is one `δ > 0` with: all those heights are `δ` away from
   the gap. This is the room in which the disks of the tubes over `e ++ w ++ [d]` are built later.
5. **Injectivity on the limit set**: `θ` is injective on the hatch points which, for every depth `j`, lie in the
   tube of some `r ∈ R w`, `|w| = j`, with height on the word `w`.

Non-vacuity: `fun w => {List.replicate w.length ⟨1, 0, false⟩}` (one unary tower) is a relative design
(`isRelDesign_unary`, proof module).

Not claimed: several disks, disjointness of different disks, the four-dimensional design, the decomposition,
shrinking, standardness, DET, Poincaré.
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

/-- A relative path design below one tube: `R w` is the set of relative paths over the cell of `w`. -/
structure IsRelDesign (R : List Bool → Set (List Step)) : Prop where
  nil : R [] = {[]}
  finite : ∀ w : List Bool, (R w).Finite
  ext : ∀ (w : List Bool) (d : Bool), ∀ r ∈ R (w ++ [d]), ∃ q ∈ R w, ∃ r' : List Step, r' ≠ [] ∧ r = q ++ r'
  anti : ∀ w : List Bool, ∀ r ∈ R w, ∀ r' ∈ R w, r ≠ r' →
    ∃ (q : List Step) (st st' : Step) (t t' : List Step),
      r = q ++ st :: t ∧ r' = q ++ st' :: t' ∧ st.n = st'.n ∧ (st.k : ℕ) ≠ (st'.k : ℕ)

/-- The height `t` lies on the sides prescribed by the digits of `w` below the word `e`. -/
def OnWord (e w : List Bool) (t : ℝ) : Prop :=
  ∀ (u : List Bool) (d : Bool), u ++ [d] <+: w → OnSide (e ++ u) d t

/-- **The heights of one disk of a path design.** -/
def idealDiskHeightsTarget : Prop :=
  ∀ (e : List Bool) (s : Bool) (R : List Bool → Set (List Step)), IsRelDesign R →
  ∀ (ε κ : ℝ), 0 < ε → 0 < κ →
    ∃ (W : ℝ) (θ : ℝ × ℝ → ℝ),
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
      -- hatch sides
      (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → OnSide e h (θ (hatchHomeo h z))) ∧
      -- gap avoidance
      (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ (w : List Bool), ∀ r ∈ R w,
        spanMap (hatchHomeo h z) ∈ coreTube s r → OnWord e w (θ (hatchHomeo h z)) →
        ∀ v : List Bool, v.length ≤ e.length + w.length + 1 → θ (hatchHomeo h z) ∉ closedGap v) ∧
      -- clearance
      (∀ (w v : List Bool), v.length ≤ e.length + w.length + 1 → ∃ δ : ℝ, 0 < δ ∧
        ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ r ∈ R w, spanMap (hatchHomeo h z) ∈ coreTube s r →
          OnWord e w (θ (hatchHomeo h z)) → ∀ y ∈ closedGap v, δ ≤ |θ (hatchHomeo h z) - y|) ∧
      -- injectivity on the limit set
      InjOn θ {p | ∃ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 ∧ p = hatchHomeo h z ∧
        ∀ j : ℕ, ∃ (w : List Bool) (r : List Step), w.length = j ∧ r ∈ R w ∧
          spanMap p ∈ coreTube s r ∧ OnWord e w (θ p)}

end Poincare4D.IdealDesign
