import TypeIIComponentDescendantTarget
import TypeIIRamifiedComponents
import TypeIISecondPortTarget

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE: frozen raw target (root 65f300267)

Codex root dispatched this successor (`integration 65f300267`,
`CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE/TASK.md`).

**`originalRamifiedFirstNormalInverseTarget`** is the ENTIRE accepted `originalRamifiedComponentDescendantTraceTarget`
(`dd6d2668b`), copied verbatim from its frozen source. It keeps the SAME inputs, the same `let`s
(`a k sign m v z G α σ ζ c`), the SAME first-port eligibility `phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9`, the
same `∃ P` and every old conjunction. It assumes no unary first port and no success.

Inside the same `∃ P`, after the final old depth-one clause, root's block is appended verbatim:
- **(4) The phase.** `|phaseLift sign k (v b ξ)| ≤ phaseBudget k / 30`, `1 < α b ξ`, and `α b` is `1/32`-Lipschitz on
  the whole first ball.
- **(5) The native normal read.** `N : Bool → (B ≃ₜ B)`, a homeomorphism of the WHOLE closed radius-2 ball, with
  `N b ξ = c b ξ = (P b ξ).2` and norm preserved. `N` is bi-Lipschitz with constants `31/32` and `33/32`, and its
  inverse is `32/31`-Lipschitz.
- **(6) The inverse.** The exact inverse identity `ξ = J_{α(ξ)} Z` at the SAME `ξ`, the real angle lift
  `toPair (P b ξ) = (θ, Z)` with `|θ − θ₀| ≤ phaseBudget k / 120`, the original read, and a `1/124`-Lipschitz `θ`.
- **(7) The second guard.** The original second-port guard, written in the native normal coordinate `Z`.

`B` abbreviates the closed-ball subtype `↥(closedBall (0 : ℂ) 2)`.

Not claimed:
- variable-angle second components, hook or connector classification;
- all-depth shrinking, survival, singletons, Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedFirstNormal

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart wtr lq AI AIII frameInv frameMap)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf hatchMap hatchAngle parentSign diskUinv hatchParam)
open Poincare4D.ActualTypeIIRamifiedHatch (phaseLift phaseBudget hatchAlpha sigmaOf)
open Poincare4D.ActualTypeIIComponentDescendant (liftVertex compW)
open Poincare4D.ActualTypeIISecondPort (secondInputAngle)

/-- The closed radius-2 ball `B = ↥(closedBall (0 : ℂ) 2)`. -/
abbrev B : Type := closedBall (0 : ℂ) 2

/-- **The SAME fixed-first-component descendant tuple with the whole-ball ramified first normal inverse.** -/
def originalRamifiedFirstNormalInverseTarget : Prop :=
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
              ∀ p'' : Parameters, stdPattern sign' k' p'' = P b ξ → p'' = p')) ∧
      -- (4) the actual phase bound, `1 < α`, and the Lipschitz angle on the whole first ball
      (∀ (b : Bool) (ξ : B), |phaseLift sign k (v b ξ)| ≤
        (phaseBudget k) / 30 ∧ 1 < α b ξ) ∧
      (∀ (b : Bool) (ξ ξ' : B),
        |α b ξ - α b ξ'| ≤ (1 / 32 : ℝ) * dist ξ ξ') ∧
      -- (5) the native normal read of the SAME `P` is a bi-Lipschitz homeomorphism of the whole ball
      ∃ N : Bool → (B ≃ₜ B),
        (∀ (b : Bool) (ξ : B),
          (N b ξ : ℂ) = c b ξ ∧ (N b ξ : ℂ) = ((P b ξ).2 : ℂ) ∧
          ‖(N b ξ : ℂ)‖ = ‖(ξ : ℂ)‖) ∧
        (∀ (b : Bool) (ξ ξ' : B),
          (31 / 32 : ℝ) * dist ξ ξ' ≤ dist (N b ξ) (N b ξ') ∧
          dist (N b ξ) (N b ξ') ≤ (33 / 32 : ℝ) * dist ξ ξ') ∧
        (∀ (b : Bool) (Z Z' : B), dist ((N b).symm Z) ((N b).symm Z') ≤
          (32 / 31 : ℝ) * dist Z Z') ∧
        -- (6) the exact inverse identity, the real angle lift and the original read
        (∀ (b : Bool) (Z : B),
          let ξ := (N b).symm Z
          let θ := secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ξ
          let JZ := frameMap (if b then AIII (α b ξ) else AI (α b ξ)) b
            (((angleH ((σ b ξ : ℝ) : Real.Angle) ^ 2 : Circle) : ℂ) *
              conjIf (sign k) (Z : ℂ))
          (ξ : ℂ) = JZ ∧ ‖(ξ : ℂ)‖ = ‖(Z : ℂ)‖ ∧
          toPair (P b ξ) = ((θ : Real.Angle), (Z : ℂ)) ∧
          |θ - secondInputAngle h b| ≤ (phaseBudget k) / 120 ∧
          sourceRead T D w L (G b ξ) =
            toPair (stdPath T (D+1+1) v₀.val (P b ξ))) ∧
        (∀ (b : Bool) (Z Z' : B),
          let θ := secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z)
          let θ' := secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z')
          |θ - θ'| ≤ (1 / 124 : ℝ) * dist Z Z') ∧
        -- (7) the original second-port guard in the native normal coordinate
        (∀ u : Desc T D w 1,
          let a' := (T.children (D+1+1) (liftVertex u)).1
          let k' := (T.children (D+1+1) (liftVertex u)).2
          let sign' := T.sign (D+1+1) a'
          a' = v₀.val →
          ∀ (b : Bool) (Z : B),
            let ξ := (N b).symm Z
            let θ := secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ξ
            let v' := (childC (n := T.kinkCount (D+1+1) a'))⁻¹ • ((Z : ℂ) - childA k')
            let y' : Real.Angle × ℂ :=
              (angleH.symm ((childPhase sign' k' v')⁻¹ * angleH (θ : Real.Angle)),
                conjIf (sign' k' ^^ true) v')
            G b ξ ∈ descPiece T D w L 1 (h,u) ↔
              y' ∈ tubeChart.target ∧ ‖(tubeChart.symm y').2‖ ≤ 2)

end Poincare4D.ActualTypeIIRamifiedFirstNormal
