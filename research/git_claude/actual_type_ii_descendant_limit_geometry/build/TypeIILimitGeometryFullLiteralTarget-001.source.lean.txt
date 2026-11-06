import TypeIIRelevelLimitFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-LIMIT-GEOMETRY: frozen complete literal contract

**`limitGeometryFullLiteralTarget`** is the accepted `relevelLimitFullLiteralTarget`, copied verbatim. Every
predecessor field, every `StageInv` and every transition clause is already inlined there. It is followed by the same
nine outputs about the SAME `θInf`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIILimitGeometry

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
open Poincare4D.ActualTypeIIRelevelStep (StageInv)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The complete literal contract** of the limit geometry. -/
def limitGeometryFullLiteralTarget : Prop :=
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
            (∀ (i : Bool × Desc T D w 0), ∀ p ∈ descPiece T D w (gapCentre e) 0 i, θ₁ p = a (i.1, eqDesc0 T D w i.2)) ∧
            (∀ i : Bool × Desc T D w 0, a (i.1, eqDesc0 T D w i.2) ∈ cantorExitLevels) ∧
            0 < ε₀ ∧
            (∀ i i' : Bool × Desc T D w 0, i ≠ i' → 8 * ε₀ ≤ |a (i.1, eqDesc0 T D w i.2) - a (i'.1, eqDesc0 T D w i'.2)|) ∧
            (∀ (i : Bool × Desc T D w 0) (y : ℝ), |y - a (i.1, eqDesc0 T D w i.2)| < 4 * ε₀ →
              ∀ v : List Bool, v.length < e.length + 0 + 3 → y ∉ closedGap v)) ∧
          4 * ε₀ ≤ δ ∧ κ + 2 * ε₀ < W - gapHalfWidth e ∧
          ∃ (θ : ℕ → ℝ × ℝ → ℝ) (b : (j : ℕ) → Bool × Desc T D w j → ℝ) (ε r : ℕ → ℝ) (θInf : ℝ × ℝ → ℝ),
            θ 0 = θ₁ ∧ b 0 = (fun i : Bool × Desc T D w 0 => a (i.1, eqDesc0 T D w i.2)) ∧ ε 0 = ε₀ ∧
            (∀ j : ℕ, (Continuous (θ j) ∧
                (∀ (i : Bool × Desc T D w j), ∀ p ∈ descPiece T D w (gapCentre e) j i, (θ j) p = b j i) ∧
                (∀ i : Bool × Desc T D w j, b j i ∈ cantorExitLevels) ∧
                0 < (ε j) ∧
                (∀ i i' : Bool × Desc T D w j, i ≠ i' → 8 * (ε j) ≤ |b j i - b j i'|) ∧
                (∀ (i : Bool × Desc T D w j) (y : ℝ), |y - b j i| < 4 * (ε j) →
                  ∀ v : List Bool, v.length < e.length + j + 3 → y ∉ closedGap v))) ∧
            (∀ j : ℕ, 0 < r j ∧ ε (j + 1) ≤ ε j / 2 ∧
              (∀ i : Bool × Desc T D w (j + 1), |b (j + 1) i - b j (i.1, par T D w j i.2)| < ε j) ∧
              (∀ i : Bool × Desc T D w (j + 1), (descPiece T D w (gapCentre e) (j + 1) i).Nonempty →
                thickening (r j) (descPiece T D w (gapCentre e) (j + 1) i) ⊆
                  interior (descPiece T D w (gapCentre e) j (i.1, par T D w j i.2))) ∧
              (∀ p, (∀ i : Bool × Desc T D w j, p ∉ interior (descPiece T D w (gapCentre e) j i)) →
                θ (j + 1) p = θ j p) ∧
              (∀ p, (∀ i : Bool × Desc T D w (j + 1), (descPiece T D w (gapCentre e) (j + 1) i).Nonempty →
                p ∉ thickening (r j) (descPiece T D w (gapCentre e) (j + 1) i)) → θ (j + 1) p = θ j p) ∧
              (∀ p, |θ (j + 1) p - θ j p| ≤ ε j)) ∧
            Summable ε ∧ (∀ j : ℕ, ∑' n : ℕ, ε (n + j) ≤ 2 * ε j) ∧
            Continuous θInf ∧ TendstoUniformly θ θInf Filter.atTop ∧
            (∀ (j : ℕ) (p : ℝ × ℝ), |θInf p - θ j p| ≤ 2 * ε j) ∧
            (∀ p : ℝ × ℝ, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) → θInf p = θ₁ p) ∧
            (∀ (j : ℕ) (i : Bool × Desc T D w j), ∀ p ∈ descPiece T D w (gapCentre e) j i,
              ∀ v : List Bool, v.length < e.length + j + 3 → θInf p ∉ closedGap v) ∧
            (∀ p : ℝ × ℝ, |θInf p - (gapCentre e + boxHeight W p)| ≤ κ + 2 * ε₀) ∧
            (∀ p : ℝ × ℝ, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) →
              θInf p = gapCentre e + boxHeight W p) ∧
            (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θInf (r, 0) ≠ θInf (r + 2 * Real.pi, 0)) ∧
            (∀ p ∈ truncEdge 2, θInf p = gapCentre e) ∧
            (∀ p ∈ truncDisk 2, (spanMap p ∈ spanClosedTube 2 ∧ θInf p ∈ closedGap e) ↔ p ∈ truncEdge 2) ∧
            heightLift θInf '' spanDomain ⊆ E.source ∧
            (∀ u : Real.Angle, stagePlacement T D w (heightLift θInf (innerCircleMap 2 u)) =
              ((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ))) ∧
            Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift θInf '' truncDisk 2)) ∧
            stagePlacement T D w '' (heightLift θInf '' truncDisk 2) ∩ stageBox T D w (gapCentre e) (gapHalfWidth e) =
              range (fun u : Real.Angle => (((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)) : Ambient))

end Poincare4D.ActualTypeIILimitGeometry
