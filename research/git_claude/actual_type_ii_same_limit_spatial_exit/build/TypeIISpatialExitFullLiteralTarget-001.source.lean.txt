import TypeIILimitGeometryFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT: frozen complete full literal (root 2d35fecdf)

This is the accepted `limitGeometryFullLiteralTarget` (every predecessor field, `StageInv` and transition clause
inlined), with the same input renaming. The ten new outputs are appended with every `let` abbreviation of the raw
target expanded by hand.

Codex root dispatched this successor (`integration 2d35fecdf`, `CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT/TASK.md`).
It concerns the physical descendant trace and the Cantor EXIT of the SAME limit disk.

The ENTIRE accepted limit-geometry body is copied verbatim by `dev/gen_targets.py`. No field is deleted or weakened.
The one change is root's required renaming of the outer input tolerance from `ε` to `η`, which occurs only in
`W < gapHalfWidth e + η`, so that it is distinct from the inner sequence `ε`. At the end of the SAME innermost
existential (`θ, b, ε, r, θInf`), ten outputs about that SAME `θInf` are appended:
1. the physical point read: height `θInf p`, spatial part `sourceRead`, and `θInf p ∈ (0, 1)`;
2. the all-depth spatial trace biconditional;
3. avoidance of every deep stage box with gap word length `< e.length + j + 3`;
4. compactness of the persistent set `Γ = ⋂ j, ⋃ i, descPiece j i`, and `Γ ⊆ truncDisk 2`;
5. exact persistence: `p ∈ Γ` iff the point lies in some descendant tube at every depth;
6. Cantor EXIT of `θInf` on `Γ`;
7. a unique coherent label sequence for every point of `Γ`;
8. the separation `4 ε j ≤ |θInf p − θInf p'|` for different depth-`j` labels;
9. the exact height-fiber law on `Γ`.

Not claimed:
- the radial-design shared-prefix identification;
- source-branch singleton or diameter control;
- the hairs, the mapping cylinder and Lemma 8.1;
- Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISameLimitSpatialExit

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

/-- **The complete literal contract** of the same-limit spatial trace and EXIT. -/
def originalSameLimitSpatialTraceFullLiteralTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (η : ℝ), 0 < η →
    -- (1) the exact finite trace
    (∀ i, IsCompact (successorPiece T D w (gapCentre e) i) ∧
      successorPiece T D w (gapCentre e) i ⊆ interior (hatch i.1)) ∧
    (∀ i j, i ≠ j → Disjoint (successorPiece T D w (gapCentre e) i) (successorPiece T D w (gapCentre e) j)) ∧
    (∀ (v : Succ T D w) (p : ℝ × ℝ), p ∈ truncDisk 2 →
      (sourceRead T D w (gapCentre e) p ∈ tubeOf T (D + 1 + 1) v.val ↔
        ∃ h : Bool, p ∈ successorPiece T D w (gapCentre e) (h, v))) ∧
    -- (2) the produced first height, and (3) boundary, gap, marks, room and flatness
    ∃ (W κ : ℝ) (θ₁ : ℝ × ℝ → ℝ) (a : Bool × Succ T D w → ℝ) (δ : ℝ),
      gapHalfWidth e < W ∧ W < gapHalfWidth e + η ∧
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
              range (fun u : Real.Angle => (((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)) : Ambient)) ∧
            (∀ p ∈ truncDisk 2, (stagePlacement T D w (heightLift θInf p)).2.1 = θInf p ∧
              ((stagePlacement T D w (heightLift θInf p)).1, (stagePlacement T D w (heightLift θInf p)).2.2) = sourceRead T D w (gapCentre e) p ∧ θInf p ∈ Ioo (0 : ℝ) 1) ∧
            (∀ (j : ℕ) (v : Desc T D w j) (p : ℝ × ℝ), p ∈ truncDisk 2 →
              (((stagePlacement T D w (heightLift θInf p)).1, (stagePlacement T D w (heightLift θInf p)).2.2) ∈ tubeOf T (D + 1 + (j + 1)) v.val ↔ ∃ h : Bool, p ∈ descPiece T D w (gapCentre e) j (h, v))) ∧
            (∀ (j : ℕ) (v : Desc T D w j) (e' : List Bool), e'.length < e.length + j + 3 →
              Disjoint (stagePlacement T D w '' (heightLift θInf '' truncDisk 2))
                (stageBox T (D + 1 + j) v.val (gapCentre e') (gapHalfWidth e'))) ∧
            IsCompact (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i) ∧ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i) ⊆ truncDisk 2 ∧
            (∀ p ∈ truncDisk 2, (p ∈ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i) ↔
              ∀ j : ℕ, ∃ v : Desc T D w j, ((stagePlacement T D w (heightLift θInf p)).1, (stagePlacement T D w (heightLift θInf p)).2.2) ∈ tubeOf T (D + 1 + (j + 1)) v.val)) ∧
            (∀ p ∈ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i), θInf p ∈ cantorExitLevels) ∧
            (∀ p ∈ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i), ∃! i : (j : ℕ) → Bool × Desc T D w j,
              (∀ j, p ∈ descPiece T D w (gapCentre e) j (i j)) ∧ (∀ j, i j = ((i (j + 1)).1, par T D w j (i (j + 1)).2))) ∧
            (∀ (j : ℕ) (i i' : Bool × Desc T D w j) (p p' : ℝ × ℝ),
              p ∈ descPiece T D w (gapCentre e) j i → p' ∈ descPiece T D w (gapCentre e) j i' → i ≠ i' → 4 * ε j ≤ |θInf p - θInf p'|) ∧
            (∀ p ∈ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i), ∀ p' ∈ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i), θInf p = θInf p' ↔
              ∀ j : ℕ, ∃ i : Bool × Desc T D w j, p ∈ descPiece T D w (gapCentre e) j i ∧ p' ∈ descPiece T D w (gapCentre e) j i)

end Poincare4D.ActualTypeIISameLimitSpatialExit
