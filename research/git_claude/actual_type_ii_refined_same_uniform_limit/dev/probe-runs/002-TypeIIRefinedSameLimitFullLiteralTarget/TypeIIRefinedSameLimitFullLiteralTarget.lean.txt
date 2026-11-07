import TypeIIRefinedAllDepthTarget

/-!
# CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT: frozen complete full literal (root 61ccae657)

This is the ENTIRE accepted `originalRefinedAllDepthContinuationFullLiteralTarget`, verbatim. It keeps all six
expanded `StageInv` fields, the expanded refined depth-one block, and the all-depth `fA / RA / PA / KA` lets. The
limit block is inserted inside its inner `let` block, with `L`, `R`, `K`, `P`, `Γ`, `point`, `spatial` and
`DiskInf` written out.

Codex root dispatched this successor (`integration 61ccae657`, `CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT/TASK.md`).
The ENTIRE accepted `originalRefinedAllDepthContinuationTarget` is kept verbatim. That includes every input and
output, the ONE base tuple, the SAME `θ₂, b₂, ε₂, r`, the routing and geometry, and the SAME chosen `Θ, b, η, rseq`.

Inside its `∃ Θ b η rseq`, after `∀ n x, |Θ n x − θ₁ x| ≤ 2 ε₀`, a single limit block is appended. Its limit `Θinf`
has the following properties.
- **The analytic limit.** `Summable η`, the tails `∑' η (j + n) ≤ 2 η n`, uniform convergence of the SAME `Θ`, and
  `|Θinf − Θ n| ≤ 2 η n`.
- **Fixed rooms.** `Θinf = Θ n` off the stage-`n` interiors, and `Θinf = θ₁` off the old depth-zero interiors. Also
  `|Θinf − θ₁| ≤ 2 ε₀`.
- **Gaps.** The finite gaps are avoided on every stage piece.
- **Marked geometry.** The nine actual marked outputs of `nine_outputs` hold for `Θinf`, with the SAME `E` and `Fdisk`,
  and `Θinf ∈ (0, 1)`.
- **The physical read** of the SAME refined persistent source set, and the deep `stageBox` avoidance.
- **Addresses.** The persistent set `Γ` is compact, takes Cantor EXIT values, and has unique coherent refined
  addresses. Separation is `4 η n`, with the exact height-fibre law.

Internally, the proof picks the width `εuse = min ε (min (leftEndpoint e) (1 − rightEndpoint e) / 4)` before the ONE
predecessor call. Only the outer bound `W < gapHalfWidth e + ε` is weakened back to the caller's `ε`.

Not claimed:
- physical diameter decay, nonemptiness of every branch, singleton fibres or shrinking;
- ambient isotopy, new deeper-port splits, hairs and the mapping cylinder;
- Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedSameLimit

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open Poincare4D.ActualTypeIIRefinedRelevel (eligible Refined firstDisk refinedK refinedU)
open Poincare4D.ActualTypeIIRefinedAllDepth (firstAncestor RefinedAt parentAt pieceAt)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair angleH childA childC)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece)
open Poincare4D.ActualTypeIIRelevelStep (StageInv)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The complete literal** of the same refined uniform limit. -/
def originalRefinedSameUniformLimitFullLiteralTarget : Prop :=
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
             (∀ x, |θ₂ x - θ₁ x| ≤ ε₀) ∧
             (let fA : (j : ℕ) → Desc T D w j → Desc T D w 0 := fun j =>
                Nat.rec (motive := fun j => Desc T D w j → Desc T D w 0) (fun u => u)
                  (fun j ih u => ih (par T D w j u)) j
              let RA : ℕ → Type := fun n => {q : (Bool × Desc T D w (n + 1)) × Bool //
                q.2 = false ∨ (B (fA (n + 1) q.1.2) < 1 ∨ T.kinkCount (D + 1) w ≤ 9)}
              let PA : (n : ℕ) → RA (n + 1) → RA n := fun n q =>
                ⟨((q.1.1.1, par T D w (n + 1) q.1.1.2), q.1.2), q.2⟩
              let KA : (n : ℕ) → RA n → Set (ℝ × ℝ) := fun n q =>
                if B (fA (n + 1) q.1.1.2) < 1 ∨ T.kinkCount (D + 1) w ≤ 9 then
                  descPiece T D w (gapCentre e) (n + 1) q.1.1 ∩ FD q.1.1.1 (fA (n + 1) q.1.1.2) q.1.2
                else descPiece T D w (gapCentre e) (n + 1) q.1.1
              -- the fixed-first refined all-depth geometry, with the exact routing
              (∀ (j : ℕ) (u : Desc T D w j),
                ancestor T (D + 1 + 1) j (Poincare4D.ActualTypeIIComponentDescendant.liftVertex u) = (fA j u).val) ∧
              (∀ (n : ℕ) (q : RA (n)), IsCompact (KA (n) q)) ∧
              (∀ (n : ℕ) (q q' : RA (n)), q ≠ q' → Disjoint (KA (n) q) (KA (n) q')) ∧
              (∀ (n : ℕ) (i : Bool × Desc T D w (n + 1)), descPiece T D w (gapCentre e) (n + 1) i =
                ⋃ q : RA (n), ⋃ (_ : q.1.1 = i), KA (n) q) ∧
              (∀ (n : ℕ) (q : RA (n + 1)), KA (n + 1) q ⊆
                interior (KA (n) (PA (n) q))) ∧
              -- the actual recursive scalar continuation from the SAME θ₂
              ∃ (Θ : ℕ → ℝ × ℝ → ℝ) (b : (n : ℕ) → RA (n) → ℝ) (η rseq : ℕ → ℝ),
                Θ 0 = θ₂ ∧ b 0 = b₂ ∧ η 0 = ε₂ ∧
                (∀ n : ℕ, Continuous (Θ n) ∧ Function.Injective (b n) ∧
                  (∀ q : RA (n), b n q ∈ cantorExitLevels) ∧
                  (∀ q : RA (n), ∀ x ∈ KA (n) q, Θ n x = b n q) ∧
                  0 < η n ∧
                  (∀ q q' : RA (n), q ≠ q' → 8 * η n ≤ |b n q - b n q'|) ∧
                  (∀ (q : RA (n)) (y : ℝ), |y - b n q| < 4 * η n →
                    ∀ v : List Bool, v.length < e.length + n + 4 → y ∉ closedGap v)) ∧
                (∀ n : ℕ, 0 < rseq n ∧ η (n + 1) ≤ η n / 2 ∧
                  (∀ q : RA (n + 1), |b (n + 1) q - b n (PA (n) q)| < η n) ∧
                  (∀ q : RA (n + 1), (KA (n + 1) q).Nonempty →
                    thickening (rseq n) (KA (n + 1) q) ⊆ interior (KA (n) (PA (n) q))) ∧
                  (∀ x, (∀ q : RA (n), x ∉ interior (KA (n) q)) → Θ (n + 1) x = Θ n x) ∧
                  (∀ x, (∀ q : RA (n + 1), (KA (n + 1) q).Nonempty →
                    x ∉ thickening (rseq n) (KA (n + 1) q)) → Θ (n + 1) x = Θ n x) ∧
                  (∀ x, |Θ (n + 1) x - Θ n x| ≤ η n)) ∧
                (∀ n m : ℕ, η (n + m) ≤ η n * (1 / 2 : ℝ) ^ m) ∧
                (∀ (n m : ℕ) (x : ℝ × ℝ), |Θ (n + m) x - Θ n x| ≤ 2 * η n - 2 * η (n + m)) ∧
                (∀ (n : ℕ) (x : ℝ × ℝ), (∀ q : RA (0), x ∉ interior (KA (0) q)) → Θ n x = θ₂ x) ∧
                (∀ (n : ℕ) (x : ℝ × ℝ), |Θ n x - θ₁ x| ≤ 2 * ε₀) ∧
                ∃ Θinf : ℝ × ℝ → ℝ,
                  -- the analytic limit of the SAME sequence
                  Summable η ∧ (∀ n : ℕ, ∑' j : ℕ, η (j + n) ≤ 2 * η n) ∧
                  Continuous Θinf ∧ TendstoUniformly Θ Θinf Filter.atTop ∧
                  (∀ (n : ℕ) (x : ℝ × ℝ), |Θinf x - Θ n x| ≤ 2 * η n) ∧
                  (∀ (n : ℕ) (x : ℝ × ℝ), (∀ q : RA (n), x ∉ interior (KA (n) q)) → Θinf x = Θ n x) ∧
                  (∀ x : ℝ × ℝ, (∀ i : Bool × Desc T D w 0, x ∉ interior (descPiece T D w (gapCentre e) 0 i)) →
                    Θinf x = θ₁ x) ∧
                  (∀ x : ℝ × ℝ, |Θinf x - θ₁ x| ≤ 2 * ε₀) ∧
                  (∀ (n : ℕ) (q : RA (n)) (x : ℝ × ℝ), x ∈ KA (n) q →
                    ∀ u : List Bool, u.length < e.length + n + 4 → Θinf x ∉ closedGap u) ∧
                  -- the nine actual marked geometry outputs of the SAME limit (`nine_outputs`)
                  (∀ p : ℝ × ℝ, |Θinf p - (gapCentre e + boxHeight W p)| ≤ κ + 2 * ε₀) ∧
                  (∀ p : ℝ × ℝ, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) →
                    Θinf p = gapCentre e + boxHeight W p) ∧
                  (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), Θinf (r, 0) ≠ Θinf (r + 2 * Real.pi, 0)) ∧
                  (∀ p ∈ truncEdge 2, Θinf p = gapCentre e) ∧
                  (∀ p ∈ truncDisk 2, (spanMap p ∈ spanClosedTube 2 ∧ Θinf p ∈ closedGap e) ↔ p ∈ truncEdge 2) ∧
                  heightLift Θinf '' spanDomain ⊆ E.source ∧
                  (∀ u : Real.Angle, stagePlacement T D w (heightLift Θinf (innerCircleMap 2 u)) =
                    ((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ))) ∧
                  Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift Θinf '' truncDisk 2)) ∧
                  stagePlacement T D w '' (heightLift Θinf '' truncDisk 2) ∩ stageBox T D w (gapCentre e) (gapHalfWidth e) =
                    range (fun u : Real.Angle => (((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)) : Ambient)) ∧
                  (∀ x : ℝ × ℝ, Θinf x ∈ Ioo (0 : ℝ) 1) ∧
                  -- the physical spatial read of the SAME refined persistent source set
                  (∀ x ∈ truncDisk 2, (stagePlacement T D w (heightLift Θinf x)).2.1 = Θinf x ∧ ((stagePlacement T D w (heightLift Θinf x)).1, (stagePlacement T D w (heightLift Θinf x)).2.2) = sourceRead T D w (gapCentre e) x) ∧
                  (∀ x ∈ truncDisk 2, x ∈ (⋂ n : ℕ, ⋃ q : RA n, KA n q) ↔ ∀ n : ℕ, ∃ v : Desc T D w (n + 1),
                    ((stagePlacement T D w (heightLift Θinf x)).1, (stagePlacement T D w (heightLift Θinf x)).2.2) ∈ tubeOf T (D + 1 + ((n + 1) + 1)) v.val) ∧
                  (∀ (n : ℕ) (v : Desc T D w (n + 1)) (u : List Bool), u.length < e.length + n + 4 →
                    Disjoint (stagePlacement T D w '' (heightLift Θinf '' truncDisk 2)) (stageBox T (D + 1 + (n + 1)) v.val (gapCentre u) (gapHalfWidth u))) ∧
                  -- the refined address classes and the exact fibre law
                  IsCompact (⋂ n : ℕ, ⋃ q : RA n, KA n q) ∧ (⋂ n : ℕ, ⋃ q : RA n, KA n q) ⊆ truncDisk 2 ∧
                  (∀ x ∈ (⋂ n : ℕ, ⋃ q : RA n, KA n q), Θinf x ∈ cantorExitLevels) ∧
                  (∀ x ∈ (⋂ n : ℕ, ⋃ q : RA n, KA n q), ∃! i : (n : ℕ) → RA (n),
                    (∀ n : ℕ, x ∈ KA (n) (i n)) ∧ (∀ n : ℕ, i n = PA (n) (i (n + 1)))) ∧
                  (∀ (n : ℕ) (q q' : RA (n)) (x y : ℝ × ℝ), x ∈ KA (n) q → y ∈ KA (n) q' →
                    q ≠ q' → 4 * η n ≤ |Θinf x - Θinf y|) ∧
                  (∀ x ∈ (⋂ n : ℕ, ⋃ q : RA n, KA n q), ∀ y ∈ (⋂ n : ℕ, ⋃ q : RA n, KA n q), Θinf x = Θinf y ↔
                    ∀ n : ℕ, ∃ q : RA (n), x ∈ KA (n) q ∧ y ∈ KA (n) q)))

end Poincare4D.ActualTypeIIRefinedSameLimit
