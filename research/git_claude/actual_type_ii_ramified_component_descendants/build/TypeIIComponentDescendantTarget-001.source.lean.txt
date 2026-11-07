import TypeIIRamifiedHatchTarget
import DepthTubes

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-COMPONENT-DESCENDANTS: frozen raw target (root 587b88312)

Codex root dispatched this successor (`integration 587b88312`,
`CL-ACTUAL-TYPE-II-RAMIFIED-COMPONENT-DESCENDANTS/TASK.md`). It consumes the accepted ramified components
(`91cf11647`, integrated as `d1f1e2be4`) and the hatch meridian (`d351853d4`, integrated as `b1c6638ee`).

**`originalRamifiedComponentDescendantTraceTarget`** applies to the actual `T, D, w, L, h, v₀`. The only premise on
the first port is `phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9`. Under it there is ONE native child-parameter family
`P : Bool → B₂ → Parameters` with the following properties.

1. **The family.**
   - `P b ξ = (−σ_b ξ, c_b ξ)`, at every point including the boundary of the closed disk.
   - The original lift `zB` has `hatchParam zB = stdPattern sign k (P b ξ)`, and the child parameter is unique.
   - The full original read is `sourceRead T D w L (G_b ξ) = toPair (stdPath T (D + 2) v₀.val (P b ξ))`.
2. **Fixed-first-ancestor descent at every finite depth `j`.** Take `u : Desc T D w j` and transport `u.val` to
   `u′ : Vertex T (D + 2 + j)`. Assume the routing `ancestor T (D + 2) j u′ = v₀.val`.
   - **Exact formula:** `descPiece j (h, u) ∩ range G_b = G_b '' {ξ | P b ξ ∈ range (relStd T (D + 2) j u′)}`, with
     its pointwise iff.
   - Both refined pieces are compact and disjoint, and their union is exactly `descPiece j (h, u)`.
   - **Strict nesting** in the ambient `ℝ × ℝ`: `E_b (j+1, u) ⊆ interior (E_b (j, par u))`. The routing of both
     displayed vertices is explicit.
3. **The depth-one consumer.** For `u : Desc T D w 1` routed through `v₀` (`a′ = v₀.val`):
   - `G_b ξ` lies in the depth-one piece iff the guard holds for the second signed phase `childPhase sign′ k′`;
   - under the guard, `‖c′‖ ≤ 2`, and there is a unique `p′ = (−x′.1, c′)` with `stdPattern sign′ k′ p′ = P b ξ`.

Not claimed:
- canonical all-port refined indexing, and the relevel on it;
- contraction, singletons or survival of both branches;
- radial identification, hairs, the mapping cylinder, Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIComponentDescendant

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart wtr lq AI AIII frameInv)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf hatchMap hatchAngle parentSign diskUinv hatchParam)
open Poincare4D.ActualTypeIIRamifiedHatch (phaseLift phaseBudget hatchAlpha)

/-- The transported descendant vertex `u′ : Vertex T (D + 1 + 1 + j)` of `u.val : Vertex T (D + 1 + (j + 1))`. -/
def liftVertex {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} {j : ℕ} (u : Desc T D w j) :
    Vertex T (D + 1 + 1 + j) :=
  Fin.cast (congrArg T.width (Nat.add_right_comm (D + 1) j 1)) u.val

/-- `W_b(ξ)`. -/
def compW (b : Bool) (ξ : ℂ) : ℂ := (if b then -lq else lq) + (wtr : ℂ) * ξ

/-- **The fixed-first-component descendant trace and native next inverse.** -/
def originalRamifiedComponentDescendantTraceTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0),
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let sign := T.sign (D + 1) a
    let m := sign k ^^ true
    let v := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) => conjIf m (compW b ξ)
    let z := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      diskUinv (parentSign T D w) (hatchAngle h) (childA k + childC (n := T.kinkCount (D + 1) a) • v b ξ)
    let G := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) => hatchMap h (z b ξ)
    let α := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) => hatchAlpha h - phaseLift sign k (v b ξ)
    let σ := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      if b then (9 * Real.pi - 3 / 4 - α b ξ) / 4 else (α b ξ + 3 * Real.pi - 3 / 4) / 4
    let ζ := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      if b then frameInv (AIII (α b ξ)) true ξ else frameInv (AI (α b ξ)) false ξ
    let c := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      conjIf (sign k) ((((angleH ((σ b ξ : ℝ) : Real.Angle) ^ 2)⁻¹ : Circle) : ℂ) * ζ b ξ)
    phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9 →
    ∃ P : Bool → closedBall (0 : ℂ) 2 → Parameters,
      -- (1) the family, its original lift and the full original read
      (∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
        (P b ξ).1 = -((σ b ξ : ℝ) : Real.Angle) ∧ ((P b ξ).2 : ℂ) = c b ξ) ∧
      (∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
        ∃ zB : closedBall (0 : ℂ) 2, (zB : ℂ) = z b ξ ∧ hatchParam T D w h zB = stdPattern sign k (P b ξ) ∧
          ∀ p' : Parameters, stdPattern sign k p' = hatchParam T D w h zB → p' = P b ξ) ∧
      (∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
        sourceRead T D w L (G b ξ) = toPair (stdPath T (D + 1 + 1) v₀.val (P b ξ))) ∧
      -- (2) fixed-first-ancestor descent at every finite depth
      (∀ (j : ℕ) (u : Desc T D w j), ancestor T (D + 1 + 1) j (liftVertex u) = v₀.val →
        (∀ b : Bool,
          descPiece T D w L j (h, u) ∩ range (G b) =
            G b '' {ξ : closedBall (0 : ℂ) 2 | P b ξ ∈ range (relStd T (D + 1 + 1) j (liftVertex u))}) ∧
        (∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
          G b ξ ∈ descPiece T D w L j (h, u) ↔ P b ξ ∈ range (relStd T (D + 1 + 1) j (liftVertex u))) ∧
        IsCompact (descPiece T D w L j (h, u) ∩ range (G false)) ∧
        IsCompact (descPiece T D w L j (h, u) ∩ range (G true)) ∧
        Disjoint (descPiece T D w L j (h, u) ∩ range (G false)) (descPiece T D w L j (h, u) ∩ range (G true)) ∧
        descPiece T D w L j (h, u) =
          (descPiece T D w L j (h, u) ∩ range (G false)) ∪ (descPiece T D w L j (h, u) ∩ range (G true))) ∧
      (∀ (j : ℕ) (u : Desc T D w (j + 1)), ancestor T (D + 1 + 1) (j + 1) (liftVertex u) = v₀.val →
        ancestor T (D + 1 + 1) j (liftVertex (par T D w j u)) = v₀.val →
        ∀ b : Bool, descPiece T D w L (j + 1) (h, u) ∩ range (G b) ⊆
          interior (descPiece T D w L j (h, par T D w j u) ∩ range (G b))) ∧
      -- (3) the depth-one consumer with the original second-port inverse
      (∀ u : Desc T D w 1,
        let a' := (T.children (D + 1 + 1) (liftVertex u)).1
        let k' := (T.children (D + 1 + 1) (liftVertex u)).2
        let sign' := T.sign (D + 1 + 1) a'
        let m' := sign' k' ^^ true
        a' = v₀.val →
        ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
          let θ := (toPair (P b ξ)).1
          let Z := (toPair (P b ξ)).2
          let v' := (childC (n := T.kinkCount (D + 1 + 1) a'))⁻¹ • (Z - childA k')
          let y' : Real.Angle × ℂ := (angleH.symm ((childPhase sign' k' v')⁻¹ * angleH θ), conjIf m' v')
          let x' := tubeChart.symm y'
          let c' := conjIf (sign' k') ((((angleH x'.1 ^ 2)⁻¹ : Circle) : ℂ) * x'.2)
          (G b ξ ∈ descPiece T D w L 1 (h, u) ↔ y' ∈ tubeChart.target ∧ ‖x'.2‖ ≤ 2) ∧
          (y' ∈ tubeChart.target → ‖x'.2‖ ≤ 2 →
            ‖c'‖ ≤ 2 ∧
            ∃ p' : Parameters, p'.1 = -x'.1 ∧ (p'.2 : ℂ) = c' ∧ stdPattern sign' k' p' = P b ξ ∧
              ∀ p'' : Parameters, stdPattern sign' k' p'' = P b ξ → p'' = p'))

end Poincare4D.ActualTypeIIComponentDescendant
