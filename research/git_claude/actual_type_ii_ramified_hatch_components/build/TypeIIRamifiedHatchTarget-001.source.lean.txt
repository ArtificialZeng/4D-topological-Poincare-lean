import TypeIIHatchMeridianTarget
import TubeCharts

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS: frozen raw targets (root 9df36aadf)

Codex root dispatched this successor (`integration 9df36aadf`, `CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS/TASK.md`).
It continues the accepted hatch meridian (`d351853d4`, integrated as `b1c6638ee`). Three exact raw contracts are frozen
here before any proof.

**(1) `originalRamifiedPhaseTarget`: the full actual phase, for every `n`.**
- Each other-port factor `4 (k − ℓ) + (7/8) v` has norm `≥ 9/4`, and `d_ℓ(v) = 1 + (7 / (32 (k − ℓ))) v` has real part
  `≥ 9/16`, on `‖v‖ ≤ 2`.
- The ORIGINAL `childPhase sign k v` is the full product of the normalized `d_ℓ` raised to the EXISTING exponents
  `phaseExponent (sign ℓ)`.
- The real lift `φ_k = Σ_{ℓ ≠ k} e_ℓ arctan (Im d_ℓ / Re d_ℓ)` is continuous on `B₂`, satisfies `φ_k 0 = 0`, and
  `angleH φ_k = childPhase`.
- For `‖v‖ ≤ 17/64`: `|φ_k v| ≤ Budget_k = Σ_{ℓ ≠ k} 238 / (2048 |k − ℓ| − 119)`. Each summand is at most
  `238/1929`, and `n ≤ 9` gives `Budget_k ≤ 8 · 238/1929 < 1`.

**(2) `originalRamifiedHatchComponentTarget`: two complete components of the SAME original first piece.** Assume
`Budget_k < 1`, or the actual specialization `T.kinkCount (D + 1) w ≤ 9` with no budget premise. Then:
- `descPiece T D w L 0 (h, v₀) = range G_false ∪ range G_true`, where
  `G_b ξ = q_h (U_h⁻¹ (A_k + c_n · C_m ((±lq) + wtr ξ)))`;
- both images are nonempty, compact and connected, and they are disjoint;
- both maps are `IsClosedEmbedding` on `B₂`;
- each image is the connected component in the piece of each of its points.

The true variable phase is used in both directions.

**(3) `originalRamifiedChildParameterTarget`: the unique native child parameter.** Fix a component point. Let
`α = α_h − φ_k (v)` (the variable angle), `σ_b` the arc parameter of `α`, and `ζ_b` the arc's `frameInv` of `ξ`. Then
the SAME `hatchParam` at the source point `z` equals the SAME `stdPattern sign k` of the child parameter
`(−σ_b, C_s (e(σ_b)⁻² ζ_b))`, and that child parameter is unique in `Parameters`.

Not claimed:
- an automatic two-component count for any valence;
- indefinite component survival;
- contraction, diameter or singletons across depths;
- radial-tree identification, hairs, the mapping cylinder, Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedHatch

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (phaseExponent)
open Poincare4D.ActualDepthDesign (stdPattern)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT wtr lq AI AIII frameInv)
open Poincare4D.ActualDesignOpenCharts (angleH childPhase childA childC)
open Poincare4D.ActualTypeIIDescendantTrace (Desc descPiece)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf hatchMap hatchAngle parentSign diskUinv hatchParam)

/-- `d_ℓ(v) = 1 + (7 / (32 (k − ℓ))) v`. -/
def dFac {n : ℕ} (k ℓ : Fin n) (v : ℂ) : ℂ :=
  1 + (((7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ)))) : ℝ) : ℂ) * v

/-- The real phase lift `φ_k(v) = Σ_{ℓ ≠ k} e_ℓ · arctan (Im d_ℓ / Re d_ℓ)`. -/
def phaseLift {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (v : ℂ) : ℝ :=
  ∑ ℓ : Fin n, if ℓ = k then 0 else
    ((phaseExponent (sign ℓ) : ℤ) : ℝ) * Real.arctan ((dFac k ℓ v).im / (dFac k ℓ v).re)

/-- `Budget_k = Σ_{ℓ ≠ k} 238 / (2048 |k − ℓ| − 119)`. -/
def phaseBudget {n : ℕ} (k : Fin n) : ℝ :=
  ∑ ℓ : Fin n, if ℓ = k then 0 else 238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119)

/-- The actual parent hatch angle `α_h` (`angle_θ₀`). -/
def hatchAlpha (h : Bool) : ℝ := if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16

/-- **(1) The full actual phase, its real lift and its budget, for every `n`.** -/
def originalRamifiedPhaseTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    (∀ ℓ : Fin n, ℓ ≠ k → ∀ v : ℂ, ‖v‖ ≤ 2 →
      9 / 4 ≤ ‖((4 * ((k.val : ℝ) - (ℓ.val : ℝ)) : ℝ) : ℂ) + (7 / 8 : ℝ) • v‖ ∧ 9 / 16 ≤ (dFac k ℓ v).re) ∧
    (∀ v : ℂ, ‖v‖ ≤ 2 →
      ((childPhase sign k v : Circle) : ℂ) =
        ∏ ℓ : Fin n, if ℓ = k then (1 : ℂ) else
          ((‖dFac k ℓ v‖⁻¹ : ℝ) • dFac k ℓ v) ^ phaseExponent (sign ℓ)) ∧
    ContinuousOn (phaseLift sign k) (closedBall (0 : ℂ) 2) ∧
    phaseLift sign k 0 = 0 ∧
    (∀ v : ℂ, ‖v‖ ≤ 2 → angleH ((phaseLift sign k v : ℝ) : Real.Angle) = childPhase sign k v) ∧
    (∀ ℓ : Fin n, ℓ ≠ k →
      0 < 2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119 ∧
      238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119) ≤ 238 / 1929) ∧
    (∀ v : ℂ, ‖v‖ ≤ 17 / 64 → |phaseLift sign k v| ≤ phaseBudget k) ∧
    (n ≤ 9 → phaseBudget k ≤ 8 * (238 / 1929) ∧ phaseBudget k < 1)

/-- **(2) The SAME original first source piece is exactly two complete source components.** -/
def originalRamifiedHatchComponentTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0),
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let m := T.sign (D + 1) a k ^^ true
    let G := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      hatchMap h (diskUinv (parentSign T D w) (hatchAngle h)
        (childA k + childC (n := T.kinkCount (D + 1) a) • conjIf m ((if b then -lq else lq) + (wtr : ℂ) * ξ)))
    let K := descPiece T D w L 0 (h, v₀)
    phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9 →
    K = range (G false) ∪ range (G true) ∧
    (range (G false)).Nonempty ∧ (range (G true)).Nonempty ∧
    IsCompact (range (G false)) ∧ IsCompact (range (G true)) ∧
    IsConnected (range (G false)) ∧ IsConnected (range (G true)) ∧
    Disjoint (range (G false)) (range (G true)) ∧
    IsClosedEmbedding (G false) ∧ IsClosedEmbedding (G true) ∧
    (∀ p ∈ range (G false), connectedComponentIn K p = range (G false)) ∧
    (∀ p ∈ range (G true), connectedComponentIn K p = range (G true))

/-- **(3) The unique native child parameter of each component point.** -/
def originalRamifiedChildParameterTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0),
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let sign := T.sign (D + 1) a
    let m := sign k ^^ true
    phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9 →
    ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
      let v := conjIf m ((if b then -lq else lq) + (wtr : ℂ) * ξ)
      let z := diskUinv (parentSign T D w) (hatchAngle h) (childA k + childC (n := T.kinkCount (D + 1) a) • v)
      let α : ℝ := hatchAlpha h - phaseLift sign k v
      let σ : ℝ := if b then (9 * Real.pi - 3 / 4 - α) / 4 else (α + 3 * Real.pi - 3 / 4) / 4
      let ζ : ℂ := if b then frameInv (AIII α) true ξ else frameInv (AI α) false ξ
      let c : ℂ := conjIf (sign k) ((((angleH (σ : Real.Angle) ^ 2)⁻¹ : Circle) : ℂ) * ζ)
      ‖z‖ ≤ 2 ∧ ‖c‖ ≤ 2 ∧
      hatchMap h z ∈ descPiece T D w L 0 (h, v₀) ∧
      tubeChart ((σ : Real.Angle), ζ) = ((α : Real.Angle), conjIf m v) ∧
      ∃ (zB : closedBall (0 : ℂ) 2) (p : Parameters),
        (zB : ℂ) = z ∧ p.1 = -(σ : Real.Angle) ∧ (p.2 : ℂ) = c ∧
        hatchParam T D w h zB = stdPattern sign k p ∧
        ∀ p' : Parameters, stdPattern sign k p' = hatchParam T D w h zB → p' = p

end Poincare4D.ActualTypeIIRamifiedHatch
