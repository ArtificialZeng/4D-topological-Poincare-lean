import TypeIIRelevelStepTarget

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-STEP: frozen complete literal contract (root review 5c28da50a)

Root's scoped raw review (`integration 5c28da50a`, `ROOT_RAW_REVIEW.md`) passes `StageInv`, `relevelStepTarget` and
`relevelBaseTarget`. Before the proof it asks for one more frozen contract, in a separate file, so that the accepted raw
bytes are not altered. The frozen `relevelLiteralConsumerTarget` stays as an extra, projected consumer.

**`relevelFullLiteralTarget`.** It is the ENTIRE `relevelBaseTarget`, every field unchanged, under ONE returned tuple
`W / κ / θ₁ / a / δ / J / Fdisk / E`, with its tail written out:
- `StageInv 0 θ₁ (a ∘ (id × eqDesc0)) ε₀`, expanded clause by clause, then the budget `4 ε₀ ≤ δ` and
  `κ + 2 ε₀ < W − gapHalfWidth e`;
- ONE relevel step at depth `0` under that SAME tuple and `ε₀`, giving `θ₂, b₂, ε₁, r`.

The step's fields are:
- `StageInv 1 θ₂ b₂ ε₁`, expanded, with the new closed-gap cutoff `e.length + (0 + 1) + 3`;
- `r > 0` and `ε₁ ≤ ε₀ / 2`;
- child values within `ε₀` of `a` at the literal parent `eqDesc0 (par 0 v)`;
- the empty-aware thickening clause;
- `θ₂ = θ₁` off the parent interiors, and off the child thickenings;
- `|θ₂ − θ₁| ≤ ε₀`.

It uses the ORIGINAL `descPiece` / `par` / `eqDesc0` names. There is no second invocation and no reselected base
tuple.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRelevelStep

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The complete literal contract**: ONE base tuple, its expanded depth-zero invariant and budget, and ONE expanded
relevel step at depth `0` under the SAME tuple. -/
def relevelFullLiteralTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (ε : ℝ), 0 < ε →
    -- (1) the exact finite trace
    (∀ i, IsCompact (successorPiece T D w (gapCentre e) i) ∧
      successorPiece T D w (gapCentre e) i ⊆ interior (hatch i.1)) ∧
    (∀ i j, i ≠ j → Disjoint (successorPiece T D w (gapCentre e) i) (successorPiece T D w (gapCentre e) j)) ∧
    (∀ (v : Succ T D w) (p : ℝ × ℝ), p ∈ truncDisk 2 →
      (sourceRead T D w (gapCentre e) p ∈ tubeOf T (D + 1 + 1) v.val ↔
        ∃ h : Bool, p ∈ successorPiece T D w (gapCentre e) (h, v))) ∧
    -- (2) the produced first height, and (3) boundary, gap, marks, room and flatness
    ∃ (W κ : ℝ) (θ₁ : ℝ × ℝ → ℝ) (a : Bool × Succ T D w → ℝ) (δ : ℝ),
      gapHalfWidth e < W ∧ W < gapHalfWidth e + ε ∧
      gapCentre e - W ∈ cantorExitLevels ∧ gapCentre e + W ∈ cantorExitLevels ∧
      0 < κ ∧ κ < W - gapHalfWidth e ∧
      Continuous θ₁ ∧
      Function.Injective a ∧ (∀ i, a i ∈ cantorExitLevels) ∧
      0 < δ ∧ (∀ (i : Bool × Succ T D w) (y : ℝ), |y - a i| < δ →
        ∀ v : List Bool, v.length < e.length + 3 → y ∉ closedGap v) ∧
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
          range (fun u : Real.Angle => (((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)) : Ambient)) ∧
        (∀ (h : Bool) (v : Desc T D w 0),
          descPiece T D w (gapCentre e) 0 (h, v) = successorPiece T D w (gapCentre e) (h, eqDesc0 T D w v)) ∧
        ∃ ε₀ : ℝ,
          (Continuous θ₁ ∧
            (∀ (i : Bool × Desc T D w 0), ∀ p ∈ descPiece T D w (gapCentre e) 0 i,
              θ₁ p = a (i.1, eqDesc0 T D w i.2)) ∧
            (∀ i : Bool × Desc T D w 0, a (i.1, eqDesc0 T D w i.2) ∈ cantorExitLevels) ∧
            0 < ε₀ ∧
            (∀ i i' : Bool × Desc T D w 0, i ≠ i' →
              8 * ε₀ ≤ |a (i.1, eqDesc0 T D w i.2) - a (i'.1, eqDesc0 T D w i'.2)|) ∧
            (∀ (i : Bool × Desc T D w 0) (y : ℝ), |y - a (i.1, eqDesc0 T D w i.2)| < 4 * ε₀ →
              ∀ v : List Bool, v.length < e.length + 0 + 3 → y ∉ closedGap v)) ∧
          4 * ε₀ ≤ δ ∧ κ + 2 * ε₀ < W - gapHalfWidth e ∧
          ∃ (θ₂ : ℝ × ℝ → ℝ) (b₂ : Bool × Desc T D w (0 + 1) → ℝ) (ε₁ r : ℝ),
            (Continuous θ₂ ∧
              (∀ (i : Bool × Desc T D w (0 + 1)), ∀ p ∈ descPiece T D w (gapCentre e) (0 + 1) i, θ₂ p = b₂ i) ∧
              (∀ i : Bool × Desc T D w (0 + 1), b₂ i ∈ cantorExitLevels) ∧
              0 < ε₁ ∧
              (∀ i i' : Bool × Desc T D w (0 + 1), i ≠ i' → 8 * ε₁ ≤ |b₂ i - b₂ i'|) ∧
              (∀ (i : Bool × Desc T D w (0 + 1)) (y : ℝ), |y - b₂ i| < 4 * ε₁ →
                ∀ v : List Bool, v.length < e.length + (0 + 1) + 3 → y ∉ closedGap v)) ∧
            0 < r ∧ ε₁ ≤ ε₀ / 2 ∧
            (∀ i : Bool × Desc T D w (0 + 1), |b₂ i - a (i.1, eqDesc0 T D w (par T D w 0 i.2))| < ε₀) ∧
            (∀ i : Bool × Desc T D w (0 + 1), (descPiece T D w (gapCentre e) (0 + 1) i).Nonempty →
              thickening r (descPiece T D w (gapCentre e) (0 + 1) i) ⊆
                interior (descPiece T D w (gapCentre e) 0 (i.1, par T D w 0 i.2))) ∧
            (∀ p, (∀ i : Bool × Desc T D w 0, p ∉ interior (descPiece T D w (gapCentre e) 0 i)) → θ₂ p = θ₁ p) ∧
            (∀ p, (∀ i : Bool × Desc T D w (0 + 1), (descPiece T D w (gapCentre e) (0 + 1) i).Nonempty →
              p ∉ thickening r (descPiece T D w (gapCentre e) (0 + 1) i)) → θ₂ p = θ₁ p) ∧
            (∀ p, |θ₂ p - θ₁ p| ≤ ε₀)

end Poincare4D.ActualTypeIIRelevelStep
