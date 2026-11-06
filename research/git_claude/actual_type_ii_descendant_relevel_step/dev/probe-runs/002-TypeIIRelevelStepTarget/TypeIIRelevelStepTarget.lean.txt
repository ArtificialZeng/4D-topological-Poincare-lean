import TypeIIFirstHeightMarginTarget
import TypeIIDescendantTrace

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-STEP: frozen raw targets (root d69830390)

Codex root dispatched this successor (`integration d69830390`, `CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-STEP/TASK.md`):
the exact arbitrary-finite-depth relevel of the ORIGINAL descendant pieces.

**Setting.** Fix the original `T`, `D`, `w`, `e`, and put `k = e.length`, `L = gapCentre e`.
- The index at depth `j` is `I_j = Bool × Desc T D w j`.
- The pieces are `K_j = descPiece T D w L j`.
- The parent of `(h, v)` is `(h, par T D w j v)`.

**`StageInv T D w e j θ b ε`** is the induction invariant, verbatim from root. It is not a replacement for the original
base producer.
- `θ` is continuous, and `θ = b i` on every piece `K_j i`.
- Every `b i` is a Cantor exit level, and `ε > 0`.
- Distinct indices satisfy `8 ε ≤ |b i − b i'|`.
- Every `y` with `|y − b i| < 4 ε` avoids every `closedGap v` with `v.length < k + j + 3`.

**`relevelStepTarget`.** From `StageInv j θ b ε` there are `θ', b', ε', r` such that:
- `StageInv (j + 1) θ' b' ε'`, `r > 0` and `ε' ≤ ε / 2`;
- every child value is within `ε` of `b` at its literal parent;
- for each NONEMPTY child piece, `thickening r K_{j+1} i ⊆ interior K_j (parent i)`;
- `θ' = θ` outside the union of all parent interiors, and also off the child thickenings;
- `|θ' − θ| ≤ ε` pointwise.

Empty pieces and empty index families are allowed.

**`relevelBaseTarget`.** This is the original base consumer, in the SAME packet. It invokes the first-height margin
once and keeps its entire tuple:
- the full `firstHeightMarginTarget` literal, with the margin `δ` made an explicit witness and every other field
  byte-identical;
- the depth-zero identity `descPiece … 0 (h, v) = successorPiece … (h, eqDesc0 v)`;
- `StageInv 0 θ₁ (a ∘ (id × eqDesc0)) ε₀` with `4 ε₀ ≤ δ` and `κ + 2 ε₀ < W − gapHalfWidth e`.

**`relevelLiteralConsumerTarget`.** ONE base tuple, then ONE step at depth `0`, read with literal original objects.
It is frozen before the proof, as root requires.

Not claimed:
- the recursive construction of `θ_j` / `b_j` / `ε_j`, the summed budget, and the uniform limit;
- diameter decay, and the shared-prefix spatial identification;
- the hairs, relative Lemma 8.1 and Step 3;
- Casson standardness, DET and Poincaré.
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

/-- **The induction invariant at depth `j`** (root `d69830390`, verbatim). -/
def StageInv (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (j : ℕ) (θ : ℝ × ℝ → ℝ)
    (b : Bool × Desc T D w j → ℝ) (ε : ℝ) : Prop :=
  Continuous θ ∧
  (∀ (i : Bool × Desc T D w j), ∀ p ∈ descPiece T D w (gapCentre e) j i, θ p = b i) ∧
  (∀ i, b i ∈ cantorExitLevels) ∧
  0 < ε ∧
  (∀ i i', i ≠ i' → 8 * ε ≤ |b i - b i'|) ∧
  (∀ (i : Bool × Desc T D w j) (y : ℝ), |y - b i| < 4 * ε →
    ∀ v : List Bool, v.length < e.length + j + 3 → y ∉ closedGap v)

/-- **The exact arbitrary-finite-depth relevel step on the ORIGINAL descendant pieces.** -/
def relevelStepTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (j : ℕ) (θ : ℝ × ℝ → ℝ)
    (b : Bool × Desc T D w j → ℝ) (ε : ℝ), StageInv T D w e j θ b ε →
    ∃ (θ' : ℝ × ℝ → ℝ) (b' : Bool × Desc T D w (j + 1) → ℝ) (ε' r : ℝ),
      StageInv T D w e (j + 1) θ' b' ε' ∧ 0 < r ∧ ε' ≤ ε / 2 ∧
      (∀ i : Bool × Desc T D w (j + 1), |b' i - b (i.1, par T D w j i.2)| < ε) ∧
      (∀ i : Bool × Desc T D w (j + 1), (descPiece T D w (gapCentre e) (j + 1) i).Nonempty →
        thickening r (descPiece T D w (gapCentre e) (j + 1) i) ⊆
          interior (descPiece T D w (gapCentre e) j (i.1, par T D w j i.2))) ∧
      (∀ p, (∀ i : Bool × Desc T D w j, p ∉ interior (descPiece T D w (gapCentre e) j i)) → θ' p = θ p) ∧
      (∀ p, (∀ i : Bool × Desc T D w (j + 1), (descPiece T D w (gapCentre e) (j + 1) i).Nonempty →
        p ∉ thickening r (descPiece T D w (gapCentre e) (j + 1) i)) → θ' p = θ p) ∧
      (∀ p, |θ' p - θ p| ≤ ε)

/-- **The original base consumer**: ONE first-height margin tuple, retained whole, with the depth-zero invariant and
its budget. -/
def relevelBaseTarget : Prop :=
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
        ∃ ε₀ : ℝ, StageInv T D w e 0 θ₁ (fun i => a (i.1, eqDesc0 T D w i.2)) ε₀ ∧
          4 * ε₀ ≤ δ ∧ κ + 2 * ε₀ < W - gapHalfWidth e

/-- **The literal original consumer** (frozen before proof): ONE base tuple, then ONE step at depth `0`, read with
the literal ORIGINAL hatches, the literal tubes `toPair '' range (stdPath …)` and the literal `ancestor`. The
depth-two heights `θ₂` are Cantor exits within `ε₀` of the SAME first-height values at the literal parent. `θ₂` is
`ε₀`-close to the SAME `θ₁`, and equal to it off both hatch interiors. -/
def relevelLiteralConsumerTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (ε : ℝ), 0 < ε →
    ∃ (W κ ε₀ : ℝ) (θ₁ θ₂ : ℝ × ℝ → ℝ) (a : Bool × Succ T D w → ℝ) (b : Bool × Desc T D w 1 → ℝ),
      gapHalfWidth e < W ∧ 0 < κ ∧ 0 < ε₀ ∧ κ + 2 * ε₀ < W - gapHalfWidth e ∧
      Continuous θ₁ ∧ Continuous θ₂ ∧
      (∀ (h : Bool) (v : Succ T D w) (p : ℝ × ℝ), p ∈ (if h then spanHatchHigh 2 else spanHatchLow 2) →
        sourceRead T D w (gapCentre e) p ∈ toPair '' Set.range (stdPath T (D + 1 + 1) v.val) → θ₁ p = a (h, v)) ∧
      (∀ (h : Bool) (v : Vertex T (D + 1 + (1 + 1)))
          (hv : Poincare4D.ActualDepthDesign.ancestor T (D + 1) (1 + 1) v = w) (p : ℝ × ℝ),
        p ∈ (if h then spanHatchHigh 2 else spanHatchLow 2) →
        sourceRead T D w (gapCentre e) p ∈ toPair '' Set.range (stdPath T (D + 1 + (1 + 1)) v) →
          θ₂ p = b (h, ⟨v, hv⟩)) ∧
      (∀ i, b i ∈ cantorExitLevels) ∧ Function.Injective b ∧
      (∀ (h : Bool) (v : Desc T D w 1), |b (h, v) - a (h, eqDesc0 T D w (par T D w 0 v))| < ε₀) ∧
      (∀ p, |θ₂ p - θ₁ p| ≤ ε₀) ∧
      (∀ p, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) → θ₂ p = θ₁ p)

end Poincare4D.ActualTypeIIRelevelStep
