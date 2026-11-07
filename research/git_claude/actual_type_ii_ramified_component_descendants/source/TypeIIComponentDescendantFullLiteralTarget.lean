import TypeIIRamifiedHatchTarget
import DepthTubes

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-COMPONENT-DESCENDANTS: frozen complete full literal (root 587b88312)

This is `originalRamifiedComponentDescendantTraceTarget`, independently written out. It uses NO owned global helper:
- this task's `liftVertex` (the explicit `Fin.cast` along `Nat.add_right_comm`) and `compW` are expanded;
- the predecessors' `conjIf`, `hatchMap`, `hatchAngle`, `parentSign`, `diskUinv`, `hatchParam`, `phaseLift`,
  `phaseBudget` and `hatchAlpha` are expanded too.

Each becomes a local `let` carrying its literal value. Upstream original symbols (`descPiece`, `stdPath`, `relStd`,
`ancestor`, `childPhase`, `phaseExponent`, `tubeChart`, `frameInv`, `AI`, `AIII`) are kept.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIComponentDescendant

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (phaseExponent)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart wtr wtε lq AI AIII frameInv cA cB)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)

/-- **The complete literal** of the fixed-first-component descendant trace and native next inverse. -/
def originalRamifiedComponentDescendantTraceFullLiteralTarget : Prop :=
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
              ∀ p'' : Parameters, stdPattern sign' k' p'' = P b ξ → p'' = p'))


end Poincare4D.ActualTypeIIComponentDescendant
