import TypeIIRelevelStepTarget
import TypeIIRamifiedHatchTarget

/-!
# CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL: frozen complete full literal (root cbee9e54a)

The base portion is copied verbatim from the accepted `relevelFullLiteralTarget`, with `StageInv` expanded into its
six fields. The refined tail expands every owned helper as a literal local `let`: `eligible` with `phaseBudget`,
`Refined`, `firstDisk`, `refinedK`, `refinedU`, and the predecessors' `hatchMap`, `diskUinv`, `parentSign`,
`hatchAngle` and `conjIf`.

Codex root dispatched this successor (`integration cbee9e54a`, `CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL/TASK.md`).
The ENTIRE accepted `relevelBaseTarget` is kept verbatim: every input and output, ONE first-height tuple
`W, κ, θ₁, a, δ, J, Fdisk, E, ε₀`. Inside the SAME `∃ ε₀`, after its margin clauses, the refined depth-one branch is
appended.
- **Labels.** `Refined` is the coarse label `(h, u)` with a branch tag. The tag `true` is allowed only for an
  eligible first port: `phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9`, EXACTLY the existing premise. Every other
  port is an unsplit label carrying its whole original piece.
- **Geometry.** The actual pieces `K(q)` and open rooms `U(q)` satisfy:
  - every `K(q)` is compact, and distinct labels have disjoint pieces;
  - every `U(q)` is open, `K ⊆ U`, and `U` lies in the interior of the old parent piece;
  - each coarse original depth-one piece is exactly the union of its refined pieces.
- **The actual continuous second height `θ₂`.** It has:
  - injective Cantor exits `b₂`, each within `ε₀` of the parent value of the SAME `a`;
  - `θ₂ = b₂` on each piece, the `8 ε₂` separation and the gap margin at depth `e.length + 4`;
  - support in thickenings of the nonempty pieces, which lie inside the rooms;
  - `θ₂ = θ₁` off those thickenings and off the old depth-zero interiors, and `|θ₂ − θ₁| ≤ ε₀`.

Not claimed:
- any flatness of `θ₂`, all-depth indexing, a limit, survival, contraction or singletons;
- hairs, the mapping cylinder, Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedRelevel

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair angleH childA childC)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece)
open Poincare4D.ActualTypeIIRelevelStep (StageInv)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The complete literal** of the refined depth-one relevel. -/
def originalRefinedDepthOneRelevelFullLiteralTarget : Prop :=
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
          (let s : Bool := T.sign D (T.children D w).1 (T.children D w).2
           let C : Bool → ℂ → ℂ := fun b z => if b then (starRingEnd ℂ) z else z
           let qh : Bool → ℂ → ℝ × ℝ := fun h =>
             if h then fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))
             else fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)
           let Uinv : Bool → ℂ → ℂ := fun h Z =>
             ((angleH ((if h then cB else cA : ℝ) : Real.Angle) : Circle) : ℂ) ^ 2 * C s Z
           let B : Desc T D w 0 → ℝ := fun v₀ =>
             ∑ ℓ : Fin (T.kinkCount (D + 1) (T.children (D + 1) v₀.val).1),
               if ℓ = (T.children (D + 1) v₀.val).2 then 0 else
                 238 / (2048 * |((T.children (D + 1) v₀.val).2.val : ℝ) - (ℓ.val : ℝ)| - 119)
           let Refined : Type := {j : (Bool × Desc T D w 1) × Bool //
             j.2 = false ∨ (B (par T D w 0 j.1.2) < 1 ∨ T.kinkCount (D + 1) w ≤ 9)}
           let FD : Bool → Desc T D w 0 → Bool → Set (ℝ × ℝ) := fun h v₀ b =>
             range (fun ξ : closedBall (0 : ℂ) 2 =>
               qh h (Uinv h (childA (T.children (D + 1) v₀.val).2 +
                 childC (n := T.kinkCount (D + 1) (T.children (D + 1) v₀.val).1) •
                   C (T.sign (D + 1) (T.children (D + 1) v₀.val).1 (T.children (D + 1) v₀.val).2 ^^ true)
                     ((if b then -lq else lq) + (wtr : ℂ) * ξ))))
           let K : Refined → Set (ℝ × ℝ) := fun q =>
             if (B (par T D w 0 q.1.1.2) < 1 ∨ T.kinkCount (D + 1) w ≤ 9) then
               descPiece T D w (gapCentre e) 1 q.1.1 ∩ FD q.1.1.1 (par T D w 0 q.1.1.2) q.1.2
             else descPiece T D w (gapCentre e) 1 q.1.1
           let U : Refined → Set (ℝ × ℝ) := fun q =>
             if (B (par T D w 0 q.1.1.2) < 1 ∨ T.kinkCount (D + 1) w ≤ 9) then interior (FD q.1.1.1 (par T D w 0 q.1.1.2) q.1.2)
             else interior (descPiece T D w (gapCentre e) 0 (q.1.1.1, par T D w 0 q.1.1.2))
           (∀ q : Refined, IsCompact (K q)) ∧
           (∀ q q' : Refined, q ≠ q' → Disjoint (K q) (K q')) ∧
           (∀ q : Refined, IsOpen (U q)) ∧
           (∀ q : Refined, K q ⊆ U q) ∧
           (∀ q : Refined, U q ⊆ interior (descPiece T D w (gapCentre e) 0 (q.1.1.1, par T D w 0 q.1.1.2))) ∧
           (∀ i : Bool × Desc T D w 1, descPiece T D w (gapCentre e) 1 i = ⋃ q : Refined, ⋃ (_ : q.1.1 = i), K q) ∧
           ∃ (θ₂ : ℝ × ℝ → ℝ) (b₂ : Refined → ℝ) (ε₂ r : ℝ),
             Continuous θ₂ ∧ Function.Injective b₂ ∧
             (∀ q, b₂ q ∈ cantorExitLevels) ∧
             (∀ q : Refined, |b₂ q - a (q.1.1.1, eqDesc0 T D w (par T D w 0 q.1.1.2))| < ε₀) ∧
             (∀ q, ∀ x ∈ K q, θ₂ x = b₂ q) ∧
             0 < ε₂ ∧ ε₂ ≤ ε₀ / 2 ∧ 0 < r ∧
             (∀ q q', q ≠ q' → 8 * ε₂ ≤ |b₂ q - b₂ q'|) ∧
             (∀ q y, |y - b₂ q| < 4 * ε₂ → ∀ v : List Bool, v.length < e.length + 4 → y ∉ closedGap v) ∧
             (∀ q, (K q).Nonempty → thickening r (K q) ⊆ U q) ∧
             (∀ x, (∀ q, (K q).Nonempty → x ∉ thickening r (K q)) → θ₂ x = θ₁ x) ∧
             (∀ x, (∀ i₀ : Bool × Desc T D w 0, x ∉ interior (descPiece T D w (gapCentre e) 0 i₀)) → θ₂ x = θ₁ x) ∧
             (∀ x, |θ₂ x - θ₁ x| ≤ ε₀))

end Poincare4D.ActualTypeIIRefinedRelevel
