import TypeIIRelevelStepTarget
import TypeIIRamifiedHatchTarget

/-!
# CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL: frozen raw target (root cbee9e54a)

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

/-- `eligible(v₀)`: the EXACT existing first-port split premise. -/
abbrev eligible {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (v₀ : Desc T D w 0) : Prop :=
  Poincare4D.ActualTypeIIRamifiedHatch.phaseBudget (T.children (D + 1) v₀.val).2 < 1 ∨ T.kinkCount (D + 1) w ≤ 9

/-- The refined depth-one labels: coarse label and branch tag, with `true` only for an eligible first port. -/
def Refined (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) : Type :=
  {j : (Bool × Desc T D w 1) × Bool // j.2 = false ∨ eligible (par T D w 0 j.1.2)}

/-- The exact first disk `G_b(B₂)` of the first port `v₀` in the hatch `h`. -/
def firstDisk {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (h : Bool) (v₀ : Desc T D w 0) (b : Bool) :
    Set (ℝ × ℝ) :=
  Set.range (fun ξ : Metric.closedBall (0 : ℂ) 2 =>
    Poincare4D.ActualTypeIIHatchMeridian.hatchMap h (Poincare4D.ActualTypeIIHatchMeridian.diskUinv
      (Poincare4D.ActualTypeIIHatchMeridian.parentSign T D w) (Poincare4D.ActualTypeIIHatchMeridian.hatchAngle h)
      (Poincare4D.ActualDesignOpenCharts.childA (T.children (D + 1) v₀.val).2 +
        Poincare4D.ActualDesignOpenCharts.childC (n := T.kinkCount (D + 1) (T.children (D + 1) v₀.val).1) •
          Poincare4D.ActualTypeIIHatchMeridian.conjIf
            (T.sign (D + 1) (T.children (D + 1) v₀.val).1 (T.children (D + 1) v₀.val).2 ^^ true)
            ((if b then -Poincare4D.BingShrinking.Whitehead.lq else Poincare4D.BingShrinking.Whitehead.lq) +
              (Poincare4D.BingShrinking.Whitehead.wtr : ℂ) * ξ))))

/-- `K(q)`: the refined piece, or the whole original depth-one piece for an unsplit port. -/
def refinedK {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (L : ℝ) (q : Refined T D w) : Set (ℝ × ℝ) :=
  if eligible (par T D w 0 q.1.1.2) then descPiece T D w L 1 q.1.1 ∩ firstDisk q.1.1.1 (par T D w 0 q.1.1.2) q.1.2
  else descPiece T D w L 1 q.1.1

/-- `U(q)`: its open support room. -/
def refinedU {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (L : ℝ) (q : Refined T D w) : Set (ℝ × ℝ) :=
  if eligible (par T D w 0 q.1.1.2) then interior (firstDisk q.1.1.1 (par T D w 0 q.1.1.2) q.1.2)
  else interior (descPiece T D w L 0 (q.1.1.1, par T D w 0 q.1.1.2))

open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair angleH childA childC)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece)
open Poincare4D.ActualTypeIIRelevelStep (StageInv)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The SAME base tuple with the refined depth-one labels and the actual scalar relevel.** -/
def originalRefinedDepthOneRelevelTarget : Prop :=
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
          4 * ε₀ ≤ δ ∧ κ + 2 * ε₀ < W - gapHalfWidth e ∧
          -- the refined depth-one labels, their original pieces and open rooms
          (∀ q : Refined T D w, IsCompact (refinedK (gapCentre e) q)) ∧
          (∀ q q' : Refined T D w, q ≠ q' → Disjoint (refinedK (gapCentre e) q) (refinedK (gapCentre e) q')) ∧
          (∀ q : Refined T D w, IsOpen (refinedU (gapCentre e) q)) ∧
          (∀ q : Refined T D w, refinedK (gapCentre e) q ⊆ refinedU (gapCentre e) q) ∧
          (∀ q : Refined T D w, refinedU (gapCentre e) q ⊆
            interior (descPiece T D w (gapCentre e) 0 (q.1.1.1, par T D w 0 q.1.1.2))) ∧
          (∀ i : Bool × Desc T D w 1, descPiece T D w (gapCentre e) 1 i =
            ⋃ q : Refined T D w, ⋃ (_ : q.1.1 = i), refinedK (gapCentre e) q) ∧
          -- the actual scalar relevel in the SAME base tuple
          ∃ (θ₂ : ℝ × ℝ → ℝ) (b₂ : Refined T D w → ℝ) (ε₂ r : ℝ),
            Continuous θ₂ ∧ Function.Injective b₂ ∧
            (∀ q : Refined T D w, b₂ q ∈ cantorExitLevels) ∧
            (∀ q : Refined T D w, |b₂ q - a (q.1.1.1, eqDesc0 T D w (par T D w 0 q.1.1.2))| < ε₀) ∧
            (∀ q : Refined T D w, ∀ x ∈ refinedK (gapCentre e) q, θ₂ x = b₂ q) ∧
            0 < ε₂ ∧ ε₂ ≤ ε₀ / 2 ∧ 0 < r ∧
            (∀ q q' : Refined T D w, q ≠ q' → 8 * ε₂ ≤ |b₂ q - b₂ q'|) ∧
            (∀ (q : Refined T D w) (y : ℝ), |y - b₂ q| < 4 * ε₂ → ∀ v : List Bool, v.length < e.length + 4 → y ∉ closedGap v) ∧
            (∀ q : Refined T D w, (refinedK (gapCentre e) q).Nonempty → thickening r (refinedK (gapCentre e) q) ⊆ refinedU (gapCentre e) q) ∧
            (∀ x, (∀ q : Refined T D w, (refinedK (gapCentre e) q).Nonempty → x ∉ thickening r (refinedK (gapCentre e) q)) → θ₂ x = θ₁ x) ∧
            (∀ x, (∀ i₀ : Bool × Desc T D w 0, x ∉ interior (descPiece T D w (gapCentre e) 0 i₀)) → θ₂ x = θ₁ x) ∧
            (∀ x, |θ₂ x - θ₁ x| ≤ ε₀)

end Poincare4D.ActualTypeIIRefinedRelevel
