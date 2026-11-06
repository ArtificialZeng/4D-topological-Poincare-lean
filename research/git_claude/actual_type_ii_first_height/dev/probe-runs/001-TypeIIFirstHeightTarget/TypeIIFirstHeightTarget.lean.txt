import TypeIIOpenRoomTarget
import WhiteheadCantorExitDense
import WhiteheadSpanningDiskHeight

/-!
# CL-ACTUAL-TYPE-II-FIRST-HEIGHT: frozen raw target (S10 item 4, first Cantor-height refinement)

Codex root's spec `CX-TYPE-II-NEXT-ORIGINAL-CONSUMER-SPEC-20261107`
(`codex-desk/.../actual_type_ii_next_original_consumer_spec/REPORT.md`) answers Claude's handoff question. Item 4
comes first, starting with the first genuine Cantor-height refinement on the SAME original signed and ramified
child. Its proposed raw is `actualSignedTypeIIFirstHeightRefinementTarget`, stated here as
`firstHeightRefinementTarget`.

Freedman 1982, pp. 407–408: on the hatched disks, `θ` takes Cantor-set values outside the box levels. Each
component of the next stage meets the disk in pieces on which the level is constant at distinct Cantor values.

**Setting.**
- The original `T`, `D`, `w : Vertex T (D + 1)`, a literal middle-third word `e : List Bool`, and `ε > 0`.
- The level and half-width are the ORIGINAL gap data: `L = gapCentre e` and `w₀ = gapHalfWidth e`.
- `P = stagePlacement T D w`, the SAME same-child placement.
- The immediate successors of `w` are `Succ T D w = {v : Vertex T (D + 2) // (T.children (D + 1) v).1 = w}`.
- `tubeOf T n v = toPair '' range (stdPath T n v)`.
- `hatch true = spanHatchHigh 2` and `hatch false = spanHatchLow 2`, the ORIGINAL hatched disks.
- `sourceRead p` reads the spatial point of `P (heightLift (fun _ => L) p)`.
- The successor pieces are `K (h, v) = hatch h ∩ sourceRead ⁻¹' tubeOf T (D + 2) v`.

**`firstHeightRefinementTarget`.**
1. **The exact finite trace.**
   - Every `K i` is compact, and `K i ⊆ interior (hatch i.1)`.
   - Distinct indices give disjoint pieces.
   - For every successor `v` and every `p ∈ truncDisk 2`, `sourceRead p ∈ tubeOf T (D + 2) v` iff `p ∈ K (h, v)`
     for some `h`.

   Empty traces are allowed. No sign, port or hatch is discarded.
2. **The produced first height.** There are `W, κ, θ₁, a` with the following properties.
   - `w₀ < W < w₀ + ε`, and `L ∓ W` are Cantor exit levels.
   - `0 < κ < W - w₀`.
   - `θ₁` is continuous.
   - `a` is injective with Cantor exit values, each within `κ` of its base exit `L ± W`.
   - `θ₁ = a i` on `K i`.
   - `|θ₁ - (L + boxHeight W)| ≤ κ` everywhere, with equality outside both hatch interiors.
   - The clasp separation holds.
3. **Boundary, gap, marks, room and flatness.**
   - `θ₁ = L` on `truncEdge 2`.
   - The closed-gap biconditional on `truncDisk 2`.
   - The ORIGINAL box is `{xy ∈ tubeOf (D + 1) w ∧ height ∈ closedGap e}`, and it equals `P '' spanBox 2 L w₀`.
   - The same-child `J`, `Fdisk`, with every old mark recovered.
   - An open room `E` carrying the complete `stageOpenRoomTarget` fields, and also `heightLift θ₁ '' spanDomain`.
   - The pointwise marked boundary.
   - The placed `d₁ = P '' (heightLift θ₁ '' truncDisk 2)` is a flat 2-cell, and `d₁ ∩ B` is exactly the marked
     boundary circle.

Not claimed:
- later refinements, nesting, limit traces, and all-depth radial avoidance (Freedman §6 (1)–(4));
- the hairs and their one-disk incidence;
- the shared-prefix identification of the paper's diagonal index with `D + 1` (§5, pp. 398–402);
- relative Lemma 8.1, and Step 3 / `hstar₃`;
- Casson standardness, DET and Poincaré.

No desired `θ`, disjoint disk family, shrinking or quotient flatness is assumed.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIFirstHeight

open Set
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- The immediate successors of the selected child `w`. -/
def Succ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) : Type :=
  {v : Vertex T (D + 1 + 1) // (T.children (D + 1) v).1 = w}

/-- The ORIGINAL standard tube of a vertex, in `S¹ × ℂ`. -/
def tubeOf (T : LevelTree) (n : ℕ) (v : Vertex T n) : Set (Real.Angle × ℂ) :=
  toPair '' Set.range (stdPath T n v)

/-- The ORIGINAL hatched disks: the upper one for `true`, the lower one for `false`. -/
def hatch (h : Bool) : Set (ℝ × ℝ) := if h then spanHatchHigh 2 else spanHatchLow 2

/-- The spatial point read by the SAME placement at the constant level `L`. -/
def sourceRead (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (p : ℝ × ℝ) : Real.Angle × ℂ :=
  ((stagePlacement T D w (heightLift (fun _ => L) p)).1, (stagePlacement T D w (heightLift (fun _ => L) p)).2.2)

/-- The source piece of a successor tube in a hatch. -/
def successorPiece (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (i : Bool × Succ T D w) :
    Set (ℝ × ℝ) :=
  hatch i.1 ∩ sourceRead T D w L ⁻¹' tubeOf T (D + 1 + 1) i.2.val

/-- **The first genuine Cantor-height refinement on the SAME original signed child.** -/
def firstHeightRefinementTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (ε : ℝ), 0 < ε →
    -- (1) the exact finite trace
    (∀ i, IsCompact (successorPiece T D w (gapCentre e) i) ∧
      successorPiece T D w (gapCentre e) i ⊆ interior (hatch i.1)) ∧
    (∀ i j, i ≠ j → Disjoint (successorPiece T D w (gapCentre e) i) (successorPiece T D w (gapCentre e) j)) ∧
    (∀ (v : Succ T D w) (p : ℝ × ℝ), p ∈ truncDisk 2 →
      (sourceRead T D w (gapCentre e) p ∈ tubeOf T (D + 1 + 1) v.val ↔
        ∃ h : Bool, p ∈ successorPiece T D w (gapCentre e) (h, v))) ∧
    -- (2) the produced first height, and (3) boundary, gap, marks, room and flatness
    ∃ (W κ : ℝ) (θ₁ : ℝ × ℝ → ℝ) (a : Bool × Succ T D w → ℝ),
      gapHalfWidth e < W ∧ W < gapHalfWidth e + ε ∧
      gapCentre e - W ∈ cantorExitLevels ∧ gapCentre e + W ∈ cantorExitLevels ∧
      0 < κ ∧ κ < W - gapHalfWidth e ∧
      Continuous θ₁ ∧
      Function.Injective a ∧ (∀ i, a i ∈ cantorExitLevels) ∧
      (∀ i, |a i - (if i.1 then gapCentre e + W else gapCentre e - W)| < κ) ∧
      (∀ i, ∀ p ∈ successorPiece T D w (gapCentre e) i, θ₁ p = a i) ∧
      (∀ p, |θ₁ p - (gapCentre e + boxHeight W p)| ≤ κ) ∧
      (∀ p, p ∉ interior (hatch true) → p ∉ interior (hatch false) → θ₁ p = gapCentre e + boxHeight W p) ∧
      (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θ₁ (r, 0) ≠ θ₁ (r + 2 * Real.pi, 0)) ∧
      (∀ p ∈ truncEdge 2, θ₁ p = gapCentre e) ∧
      (∀ p ∈ truncDisk 2, (spanMap p ∈ spanClosedTube 2 ∧ θ₁ p ∈ closedGap e) ↔ p ∈ truncEdge 2) ∧
      stageBox T D w (gapCentre e) (gapHalfWidth e) =
        {x : Ambient | (x.1, x.2.2) ∈ tubeOf T (D + 1) w ∧ x.2.1 ∈ closedGap e} ∧
      stagePlacement T D w '' spanBox 2 (gapCentre e) (gapHalfWidth e) =
        stageBox T D w (gapCentre e) (gapHalfWidth e) ∧
      ∃ (J : Parameters ≃ₜ Parameters) (Fdisk : Parameters → Parameters)
          (E : OpenPartialHomeomorph Ambient Ambient),
        (∀ b, J b = parameterGauge true (T.sign D (T.children D w).1 (T.children D w).2) (diskTwist b)) ∧
        (∀ b, Fdisk b = stdPath T (D + 1) w (J b)) ∧
        (∀ b, Fdisk (J.symm b) = stdPath T (D + 1) w b) ∧
        {x : Ambient | ‖x.2.2‖ ≤ 2} ⊆ E.source ∧
        (∀ W' L' : ℝ, boxLift W' L' '' spanDomain ⊆ E.source) ∧
        (∀ L' w' : ℝ, spanBox 2 L' w' ⊆ E.source) ∧
        (∀ x : Ambient, ‖x.2.2‖ ≤ 2 → E x = stagePlacement T D w x) ∧
        (∀ x ∈ E.source, (E x).2.1 = x.2.1) ∧
        heightLift θ₁ '' spanDomain ⊆ E.source ∧
        (∀ u : Real.Angle, stagePlacement T D w (heightLift θ₁ (innerCircleMap 2 u)) =
          ((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ))) ∧
        Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift θ₁ '' truncDisk 2)) ∧
        stagePlacement T D w '' (heightLift θ₁ '' truncDisk 2) ∩ stageBox T D w (gapCentre e) (gapHalfWidth e) =
          range (fun u : Real.Angle => (((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)) : Ambient))

end Poincare4D.ActualTypeIIFirstHeight
