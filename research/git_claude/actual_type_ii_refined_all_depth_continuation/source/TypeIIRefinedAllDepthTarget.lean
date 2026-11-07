import TypeIIRefinedDepthOneRelevelTarget
import TypeIIComponentDescendantTarget

/-!
# CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION: frozen raw target (root f70bac77a)

Codex root dispatched this successor (`integration f70bac77a`,
`CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION/TASK.md`). The ENTIRE accepted
`originalRefinedDepthOneRelevelTarget` is kept verbatim: every input and output, the ONE base tuple, the SAME `θ₂`,
`b₂`, `ε₂`, and the first radius `r`. Inside its `∃ θ₂ b₂ ε₂ r`, after `∀ x, |θ₂ x − θ₁ x| ≤ ε₀`, two blocks are
appended.

**The fixed-first refined all-depth geometry.**
- The exact routing `ancestor T (D + 2) j (liftVertex u) = (firstAncestor j u).val`, for every `j`.
- For every stage `n`, the actual pieces `pieceAt n` are compact and pairwise disjoint, and they exactly cover each
  coarse original piece at depth `n + 1`.
- Strict nesting in the ambient `ℝ × ℝ`: `pieceAt (n + 1) q ⊆ interior (pieceAt n (parentAt n q))`.

The first-component tag is fixed, with the same eligibility, and the unsplit fallback is kept. Empty pieces and labels
are supported.

**The actual recursive scalar continuation.** `Θ 0 = θ₂`, `b 0 = b₂` and `η 0 = ε₂`. At every stage:
- Cantor-exit plateaus with `8 η n` separation and the gap margin at depth `e.length + n + 4`;
- transitions with `η (n + 1) ≤ η n / 2`, exits within `η n` of the parent, support in the parent interiors, and
  `|Θ (n + 1) − Θ n| ≤ η n`.

Overall: dyadic decay, finite telescoping `|Θ (n + m) − Θ n| ≤ 2 η n − 2 η (n + m)`, `Θ n = θ₂` off the initial refined
interiors, and `|Θ n − θ₁| ≤ 2 ε₀`.

Not claimed:
- a limit, spatial diameter decay, survival or singletons;
- new per-port splitting, ambient flatness or isotopy;
- hairs, the mapping cylinder, Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedAllDepth

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open Poincare4D.ActualTypeIIRefinedRelevel (eligible Refined firstDisk refinedK refinedU)

/-- The first original ancestor (depth zero) of a descendant at depth `j`, through the literal `par`:
`firstAncestor 0 u = u` and `firstAncestor (j + 1) u = firstAncestor j (par j u)`. It is spelled as the explicit
dependent `Nat.rec`, so that both equations hold by `rfl` and the full literal is definitionally equal. -/
noncomputable def firstAncestor (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) :
    (j : ℕ) → Desc T D w j → Desc T D w 0 := fun j =>
  Nat.rec (motive := fun j => Desc T D w j → Desc T D w 0) (fun u => u) (fun j ih u => ih (par T D w j u)) j

/-- The refined labels at stage `n` (original depth `n + 1`): coarse label and the FIXED first-component tag. -/
def RefinedAt (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (n : ℕ) : Type :=
  {q : (Bool × Desc T D w (n + 1)) × Bool // q.2 = false ∨ eligible (firstAncestor T D w (n + 1) q.1.2)}

/-- The refined parent: the literal `par` with the SAME tag. -/
noncomputable def parentAt (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (n : ℕ)
    (q : RefinedAt T D w (n + 1)) : RefinedAt T D w n :=
  ⟨((q.1.1.1, par T D w (n + 1) q.1.1.2), q.1.2), q.2⟩

/-- The actual refined source piece at stage `n`. -/
noncomputable def pieceAt (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (n : ℕ) (q : RefinedAt T D w n) :
    Set (ℝ × ℝ) :=
  if eligible (firstAncestor T D w (n + 1) q.1.1.2) then
    descPiece T D w L (n + 1) q.1.1 ∩ firstDisk q.1.1.1 (firstAncestor T D w (n + 1) q.1.1.2) q.1.2
  else descPiece T D w L (n + 1) q.1.1

open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair angleH childA childC)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece)
open Poincare4D.ActualTypeIIRelevelStep (StageInv)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The SAME refined depth-one tuple with the all-depth geometry and the recursive continuation.** -/
def originalRefinedAllDepthContinuationTarget : Prop :=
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
            (∀ x, |θ₂ x - θ₁ x| ≤ ε₀) ∧
            -- the fixed-first refined all-depth geometry, with the exact routing
            (∀ (j : ℕ) (u : Desc T D w j),
              ancestor T (D + 1 + 1) j (Poincare4D.ActualTypeIIComponentDescendant.liftVertex u) = (firstAncestor T D w j u).val) ∧
            (∀ (n : ℕ) (q : RefinedAt T D w (n)), IsCompact (pieceAt T D w (gapCentre e) (n) q)) ∧
            (∀ (n : ℕ) (q q' : RefinedAt T D w (n)), q ≠ q' → Disjoint (pieceAt T D w (gapCentre e) (n) q) (pieceAt T D w (gapCentre e) (n) q')) ∧
            (∀ (n : ℕ) (i : Bool × Desc T D w (n + 1)), descPiece T D w (gapCentre e) (n + 1) i =
              ⋃ q : RefinedAt T D w (n), ⋃ (_ : q.1.1 = i), pieceAt T D w (gapCentre e) (n) q) ∧
            (∀ (n : ℕ) (q : RefinedAt T D w (n + 1)), pieceAt T D w (gapCentre e) (n + 1) q ⊆
              interior (pieceAt T D w (gapCentre e) (n) (parentAt T D w (n) q))) ∧
            -- the actual recursive scalar continuation from the SAME θ₂
            ∃ (Θ : ℕ → ℝ × ℝ → ℝ) (b : (n : ℕ) → RefinedAt T D w (n) → ℝ) (η rseq : ℕ → ℝ),
              Θ 0 = θ₂ ∧ b 0 = b₂ ∧ η 0 = ε₂ ∧
              (∀ n : ℕ, Continuous (Θ n) ∧ Function.Injective (b n) ∧
                (∀ q : RefinedAt T D w (n), b n q ∈ cantorExitLevels) ∧
                (∀ q : RefinedAt T D w (n), ∀ x ∈ pieceAt T D w (gapCentre e) (n) q, Θ n x = b n q) ∧
                0 < η n ∧
                (∀ q q' : RefinedAt T D w (n), q ≠ q' → 8 * η n ≤ |b n q - b n q'|) ∧
                (∀ (q : RefinedAt T D w (n)) (y : ℝ), |y - b n q| < 4 * η n →
                  ∀ v : List Bool, v.length < e.length + n + 4 → y ∉ closedGap v)) ∧
              (∀ n : ℕ, 0 < rseq n ∧ η (n + 1) ≤ η n / 2 ∧
                (∀ q : RefinedAt T D w (n + 1), |b (n + 1) q - b n (parentAt T D w (n) q)| < η n) ∧
                (∀ q : RefinedAt T D w (n + 1), (pieceAt T D w (gapCentre e) (n + 1) q).Nonempty →
                  thickening (rseq n) (pieceAt T D w (gapCentre e) (n + 1) q) ⊆ interior (pieceAt T D w (gapCentre e) (n) (parentAt T D w (n) q))) ∧
                (∀ x, (∀ q : RefinedAt T D w (n), x ∉ interior (pieceAt T D w (gapCentre e) (n) q)) → Θ (n + 1) x = Θ n x) ∧
                (∀ x, (∀ q : RefinedAt T D w (n + 1), (pieceAt T D w (gapCentre e) (n + 1) q).Nonempty →
                  x ∉ thickening (rseq n) (pieceAt T D w (gapCentre e) (n + 1) q)) → Θ (n + 1) x = Θ n x) ∧
                (∀ x, |Θ (n + 1) x - Θ n x| ≤ η n)) ∧
              (∀ n m : ℕ, η (n + m) ≤ η n * (1 / 2 : ℝ) ^ m) ∧
              (∀ (n m : ℕ) (x : ℝ × ℝ), |Θ (n + m) x - Θ n x| ≤ 2 * η n - 2 * η (n + m)) ∧
              (∀ (n : ℕ) (x : ℝ × ℝ), (∀ q : RefinedAt T D w (0), x ∉ interior (pieceAt T D w (gapCentre e) (0) q)) → Θ n x = θ₂ x) ∧
              (∀ (n : ℕ) (x : ℝ × ℝ), |Θ n x - θ₁ x| ≤ 2 * ε₀)

end Poincare4D.ActualTypeIIRefinedAllDepth
