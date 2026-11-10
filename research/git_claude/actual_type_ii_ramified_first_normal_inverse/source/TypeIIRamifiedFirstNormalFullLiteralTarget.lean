import TypeIIRamifiedHatchTarget
import DepthTubes

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE: frozen complete full literal (root 65f300267)

This is `originalRamifiedFirstNormalInverseTarget`, independently written out. Its old part is the ENTIRE accepted
`originalRamifiedComponentDescendantTraceFullLiteralTarget` body (`dd6d2668b`), copied verbatim from its frozen
source. The new block is appended inside the same `∃ P`.

It uses NO owned global helper:
- the ball abbreviation `B` is written out as `closedBall (0 : ℂ) 2`;
- `phaseLift`, `phaseBudget`, `conjIf` and `liftVertex` are replaced by the old literal's own `let`s (`φ`, `B`, `C`,
  `lift`);
- `secondInputAngle`, `sigmaOf` and `hatchAlpha` are expanded inline.

Upstream original symbols (`descPiece`, `sourceRead`, `stdPath`, `stdPattern`, `relStd`, `ancestor`, `toPair`,
`angleH`, `childA`, `childC`, `childPhase`, `phaseExponent`, `tubeChart`, `frameMap`, `frameInv`, `AI`, `AIII`) are
kept.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedFirstNormal

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (phaseExponent)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart wtr wtε lq AI AIII frameInv frameMap cA cB)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)

/-- **The complete literal** of the whole-ball ramified first normal inverse. -/
def originalRamifiedFirstNormalInverseFullLiteralTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0),
    let s : Bool := T.sign D (T.children D w).1 (T.children D w).2
    let uh : Real.Angle := ((if h then cB else cA : ℝ) : Real.Angle)
    let q : ℂ → ℝ × ℝ :=
      if h then fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))
      else fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)
    let C : Bool → ℂ → ℂ := fun b z => if b then (starRingEnd ℂ) z else z
    let U : ℂ → ℂ := fun z : ℂ =>
      if s then (starRingEnd ℂ) ((starRingEnd ℂ) (((angleH uh : Circle) : ℂ) ^ 2) * z)
      else (starRingEnd ℂ) (((angleH uh : Circle) : ℂ) ^ 2) * z
    let Uinv : ℂ → ℂ := fun Z : ℂ => ((angleH uh : Circle) : ℂ) ^ 2 * C s Z
    let P0 : closedBall (0 : ℂ) 2 → Parameters := fun z => (-uh, ⟨U z, by
      rw [mem_closedBall_zero_iff]
      have hz := mem_closedBall_zero_iff.1 z.2
      simp only [U]
      split_ifs <;>
        simp only [Complex.norm_conj, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul] <;> exact hz⟩)
    let lift : (j : ℕ) → Desc T D w j → Vertex T (D + 1 + 1 + j) := fun j u =>
      Fin.cast (congrArg T.width (Nat.add_right_comm (D + 1) j 1)) u.val
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let sign := T.sign (D + 1) a
    let m := sign k ^^ true
    let dF : Fin (T.kinkCount (D + 1) a) → ℂ → ℂ := fun ℓ x =>
      1 + (((7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ)))) : ℝ) : ℂ) * x
    let φ : ℂ → ℝ := fun x => ∑ ℓ : Fin (T.kinkCount (D + 1) a), if ℓ = k then 0 else
      ((phaseExponent (sign ℓ) : ℤ) : ℝ) * Real.arctan ((dF ℓ x).im / (dF ℓ x).re)
    let B : ℝ := ∑ ℓ : Fin (T.kinkCount (D + 1) a), if ℓ = k then 0 else
      238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119)
    let v := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) => C m ((if b then -lq else lq) + (wtr : ℂ) * ξ)
    let z := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      Uinv (childA k + childC (n := T.kinkCount (D + 1) a) • v b ξ)
    let G := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) => q (z b ξ)
    let α := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) => (if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16) - φ (v b ξ)
    let σ := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      if b then (9 * Real.pi - 3 / 4 - α b ξ) / 4 else (α b ξ + 3 * Real.pi - 3 / 4) / 4
    let ζ := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      if b then frameInv (AIII (α b ξ)) true ξ else frameInv (AI (α b ξ)) false ξ
    let c := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      C (sign k) ((((angleH ((σ b ξ : ℝ) : Real.Angle) ^ 2)⁻¹ : Circle) : ℂ) * ζ b ξ)
    B < 1 ∨ T.kinkCount (D + 1) w ≤ 9 →
    ∃ P : Bool → closedBall (0 : ℂ) 2 → Parameters,
      -- (1) the family, its original lift and the full original read
      (∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
        (P b ξ).1 = -((σ b ξ : ℝ) : Real.Angle) ∧ ((P b ξ).2 : ℂ) = c b ξ) ∧
      (∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
        ∃ zB : closedBall (0 : ℂ) 2, (zB : ℂ) = z b ξ ∧ P0 zB = stdPattern sign k (P b ξ) ∧
          ∀ p' : Parameters, stdPattern sign k p' = P0 zB → p' = P b ξ) ∧
      (∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
        sourceRead T D w L (G b ξ) = toPair (stdPath T (D + 1 + 1) v₀.val (P b ξ))) ∧
      -- (2) fixed-first-ancestor descent at every finite depth
      (∀ (j : ℕ) (u : Desc T D w j), ancestor T (D + 1 + 1) j (lift j u) = v₀.val →
        (∀ b : Bool,
          descPiece T D w L j (h, u) ∩ range (G b) =
            G b '' {ξ : closedBall (0 : ℂ) 2 | P b ξ ∈ range (relStd T (D + 1 + 1) j (lift j u))}) ∧
        (∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
          G b ξ ∈ descPiece T D w L j (h, u) ↔ P b ξ ∈ range (relStd T (D + 1 + 1) j (lift j u))) ∧
        IsCompact (descPiece T D w L j (h, u) ∩ range (G false)) ∧
        IsCompact (descPiece T D w L j (h, u) ∩ range (G true)) ∧
        Disjoint (descPiece T D w L j (h, u) ∩ range (G false)) (descPiece T D w L j (h, u) ∩ range (G true)) ∧
        descPiece T D w L j (h, u) =
          (descPiece T D w L j (h, u) ∩ range (G false)) ∪ (descPiece T D w L j (h, u) ∩ range (G true))) ∧
      (∀ (j : ℕ) (u : Desc T D w (j + 1)), ancestor T (D + 1 + 1) (j + 1) (lift (j + 1) u) = v₀.val →
        ancestor T (D + 1 + 1) j (lift j (par T D w j u)) = v₀.val →
        ∀ b : Bool, descPiece T D w L (j + 1) (h, u) ∩ range (G b) ⊆
          interior (descPiece T D w L j (h, par T D w j u) ∩ range (G b))) ∧
      -- (3) the depth-one consumer with the original second-port inverse
      (∀ u : Desc T D w 1,
        let a' := (T.children (D + 1 + 1) (lift 1 u)).1
        let k' := (T.children (D + 1 + 1) (lift 1 u)).2
        let sign' := T.sign (D + 1 + 1) a'
        let m' := sign' k' ^^ true
        a' = v₀.val →
        ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
          let θ := (toPair (P b ξ)).1
          let Z := (toPair (P b ξ)).2
          let v' := (childC (n := T.kinkCount (D + 1 + 1) a'))⁻¹ • (Z - childA k')
          let y' : Real.Angle × ℂ := (angleH.symm ((childPhase sign' k' v')⁻¹ * angleH θ), C m' v')
          let x' := tubeChart.symm y'
          let c' := C (sign' k') ((((angleH x'.1 ^ 2)⁻¹ : Circle) : ℂ) * x'.2)
          (G b ξ ∈ descPiece T D w L 1 (h, u) ↔ y' ∈ tubeChart.target ∧ ‖x'.2‖ ≤ 2) ∧
          (y' ∈ tubeChart.target → ‖x'.2‖ ≤ 2 →
            ‖c'‖ ≤ 2 ∧
            ∃ p' : Parameters, p'.1 = -x'.1 ∧ (p'.2 : ℂ) = c' ∧ stdPattern sign' k' p' = P b ξ ∧
              ∀ p'' : Parameters, stdPattern sign' k' p'' = P b ξ → p'' = p')) ∧
      -- (4) the actual phase bound, `1 < α`, and the Lipschitz angle on the whole first ball
      (∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2), |φ (v b ξ)| ≤
        B / 30 ∧ 1 < α b ξ) ∧
      (∀ (b : Bool) (ξ ξ' : closedBall (0 : ℂ) 2),
        |α b ξ - α b ξ'| ≤ (1 / 32 : ℝ) * dist ξ ξ') ∧
      -- (5) the native normal read of the SAME `P` is a bi-Lipschitz homeomorphism of the whole ball
      ∃ N : Bool → (closedBall (0 : ℂ) 2 ≃ₜ closedBall (0 : ℂ) 2),
        (∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
          (N b ξ : ℂ) = c b ξ ∧ (N b ξ : ℂ) = ((P b ξ).2 : ℂ) ∧
          ‖(N b ξ : ℂ)‖ = ‖(ξ : ℂ)‖) ∧
        (∀ (b : Bool) (ξ ξ' : closedBall (0 : ℂ) 2),
          (31 / 32 : ℝ) * dist ξ ξ' ≤ dist (N b ξ) (N b ξ') ∧
          dist (N b ξ) (N b ξ') ≤ (33 / 32 : ℝ) * dist ξ ξ') ∧
        (∀ (b : Bool) (Z Z' : closedBall (0 : ℂ) 2), dist ((N b).symm Z) ((N b).symm Z') ≤
          (32 / 31 : ℝ) * dist Z Z') ∧
        -- (6) the exact inverse identity, the real angle lift and the original read
        (∀ (b : Bool) (Z : closedBall (0 : ℂ) 2),
          let ξ := (N b).symm Z
          let θ := (if b then (if h then Real.pi / 8 + 15 / 64 else 15 * Real.pi / 8 + 15 / 64)
            else (if h then 7 * Real.pi / 8 + 9 / 64 else 9 * Real.pi / 8 + 9 / 64)) + (if b then (9 * Real.pi - 3 / 4 - (if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16)) / 4
            else ((if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16) + 3 * Real.pi - 3 / 4) / 4) - σ b ξ
          let JZ := frameMap (if b then AIII (α b ξ) else AI (α b ξ)) b
            (((angleH ((σ b ξ : ℝ) : Real.Angle) ^ 2 : Circle) : ℂ) *
              C (sign k) (Z : ℂ))
          (ξ : ℂ) = JZ ∧ ‖(ξ : ℂ)‖ = ‖(Z : ℂ)‖ ∧
          toPair (P b ξ) = ((θ : Real.Angle), (Z : ℂ)) ∧
          |θ - (if b then (if h then Real.pi / 8 + 15 / 64 else 15 * Real.pi / 8 + 15 / 64)
            else (if h then 7 * Real.pi / 8 + 9 / 64 else 9 * Real.pi / 8 + 9 / 64))| ≤ B / 120 ∧
          sourceRead T D w L (G b ξ) =
            toPair (stdPath T (D+1+1) v₀.val (P b ξ))) ∧
        (∀ (b : Bool) (Z Z' : closedBall (0 : ℂ) 2),
          let θ := (if b then (if h then Real.pi / 8 + 15 / 64 else 15 * Real.pi / 8 + 15 / 64)
            else (if h then 7 * Real.pi / 8 + 9 / 64 else 9 * Real.pi / 8 + 9 / 64)) + (if b then (9 * Real.pi - 3 / 4 - (if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16)) / 4
            else ((if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16) + 3 * Real.pi - 3 / 4) / 4) - σ b ((N b).symm Z)
          let θ' := (if b then (if h then Real.pi / 8 + 15 / 64 else 15 * Real.pi / 8 + 15 / 64)
            else (if h then 7 * Real.pi / 8 + 9 / 64 else 9 * Real.pi / 8 + 9 / 64)) + (if b then (9 * Real.pi - 3 / 4 - (if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16)) / 4
            else ((if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16) + 3 * Real.pi - 3 / 4) / 4) - σ b ((N b).symm Z')
          |θ - θ'| ≤ (1 / 124 : ℝ) * dist Z Z') ∧
        -- (7) the original second-port guard in the native normal coordinate
        (∀ u : Desc T D w 1,
          let a' := (T.children (D+1+1) (lift 1 u)).1
          let k' := (T.children (D+1+1) (lift 1 u)).2
          let sign' := T.sign (D+1+1) a'
          a' = v₀.val →
          ∀ (b : Bool) (Z : closedBall (0 : ℂ) 2),
            let ξ := (N b).symm Z
            let θ := (if b then (if h then Real.pi / 8 + 15 / 64 else 15 * Real.pi / 8 + 15 / 64)
            else (if h then 7 * Real.pi / 8 + 9 / 64 else 9 * Real.pi / 8 + 9 / 64)) + (if b then (9 * Real.pi - 3 / 4 - (if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16)) / 4
            else ((if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16) + 3 * Real.pi - 3 / 4) / 4) - σ b ξ
            let v' := (childC (n := T.kinkCount (D+1+1) a'))⁻¹ • ((Z : ℂ) - childA k')
            let y' : Real.Angle × ℂ :=
              (angleH.symm ((childPhase sign' k' v')⁻¹ * angleH (θ : Real.Angle)),
                C (sign' k' ^^ true) v')
            G b ξ ∈ descPiece T D w L 1 (h,u) ↔
              y' ∈ tubeChart.target ∧ ‖(tubeChart.symm y').2‖ ≤ 2)

end Poincare4D.ActualTypeIIRamifiedFirstNormal
