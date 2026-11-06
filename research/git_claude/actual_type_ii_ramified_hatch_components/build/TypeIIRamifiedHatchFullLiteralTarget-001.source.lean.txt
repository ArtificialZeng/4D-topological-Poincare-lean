import TypeIIHatchMeridianTarget
import TubeCharts

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS: frozen complete full literals (root 9df36aadf)

These are the three contracts of `TypeIIRamifiedHatchTarget`, independently written out. They use NO owned global
helper, neither this task's nor the predecessor's:
- this task's `dFac`, `phaseLift`, `phaseBudget` and `hatchAlpha` are expanded;
- the predecessor's `conjIf`, `hatchMap`, `hatchAngle`, `parentSign`, `diskUinv` and `hatchParam` are expanded too.

Each is replaced by a local `let` carrying its literal value (`d, φ, B, s, u, q, C, U, Uinv, P`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedHatch

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (phaseExponent)
open Poincare4D.ActualDepthDesign (stdPattern)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT wtr wtε lq AI AIII frameInv cA cB)
open Poincare4D.ActualDesignOpenCharts (angleH childPhase childA childC)
open Poincare4D.ActualTypeIIDescendantTrace (Desc descPiece)

/-- **The complete literal** of `originalRamifiedPhaseTarget`. -/
def originalRamifiedPhaseFullLiteralTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    let d : Fin n → ℂ → ℂ := fun ℓ v => 1 + (((7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ)))) : ℝ) : ℂ) * v
    let φ : ℂ → ℝ := fun v => ∑ ℓ : Fin n, if ℓ = k then 0 else
      ((phaseExponent (sign ℓ) : ℤ) : ℝ) * Real.arctan ((d ℓ v).im / (d ℓ v).re)
    let B : ℝ := ∑ ℓ : Fin n, if ℓ = k then 0 else 238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119)
    (∀ ℓ : Fin n, ℓ ≠ k → ∀ v : ℂ, ‖v‖ ≤ 2 →
      9 / 4 ≤ ‖((4 * ((k.val : ℝ) - (ℓ.val : ℝ)) : ℝ) : ℂ) + (7 / 8 : ℝ) • v‖ ∧ 9 / 16 ≤ (d ℓ v).re) ∧
    (∀ v : ℂ, ‖v‖ ≤ 2 →
      ((childPhase sign k v : Circle) : ℂ) =
        ∏ ℓ : Fin n, if ℓ = k then (1 : ℂ) else ((‖d ℓ v‖⁻¹ : ℝ) • d ℓ v) ^ phaseExponent (sign ℓ)) ∧
    ContinuousOn φ (closedBall (0 : ℂ) 2) ∧
    φ 0 = 0 ∧
    (∀ v : ℂ, ‖v‖ ≤ 2 → angleH ((φ v : ℝ) : Real.Angle) = childPhase sign k v) ∧
    (∀ ℓ : Fin n, ℓ ≠ k →
      0 < 2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119 ∧
      238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119) ≤ 238 / 1929) ∧
    (∀ v : ℂ, ‖v‖ ≤ 17 / 64 → |φ v| ≤ B) ∧
    (n ≤ 9 → B ≤ 8 * (238 / 1929) ∧ B < 1)

/-- **The complete literal** of `originalRamifiedHatchComponentTarget`. -/
def originalRamifiedHatchComponentFullLiteralTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0),
    let s : Bool := T.sign D (T.children D w).1 (T.children D w).2
    let u : Real.Angle := ((if h then cB else cA : ℝ) : Real.Angle)
    let q : ℂ → ℝ × ℝ :=
      if h then fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))
      else fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)
    let C : Bool → ℂ → ℂ := fun b z => if b then (starRingEnd ℂ) z else z
    let Uinv : ℂ → ℂ := fun Z : ℂ => ((angleH u : Circle) : ℂ) ^ 2 * C s Z
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let m := T.sign (D + 1) a k ^^ true
    let B : ℝ := ∑ ℓ : Fin (T.kinkCount (D + 1) a), if ℓ = k then 0 else
      238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119)
    let G := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      q (Uinv (childA k + childC (n := T.kinkCount (D + 1) a) • C m ((if b then -lq else lq) + (wtr : ℂ) * ξ)))
    let K := descPiece T D w L 0 (h, v₀)
    B < 1 ∨ T.kinkCount (D + 1) w ≤ 9 →
    K = range (G false) ∪ range (G true) ∧
    (range (G false)).Nonempty ∧ (range (G true)).Nonempty ∧
    IsCompact (range (G false)) ∧ IsCompact (range (G true)) ∧
    IsConnected (range (G false)) ∧ IsConnected (range (G true)) ∧
    Disjoint (range (G false)) (range (G true)) ∧
    IsClosedEmbedding (G false) ∧ IsClosedEmbedding (G true) ∧
    (∀ p ∈ range (G false), connectedComponentIn K p = range (G false)) ∧
    (∀ p ∈ range (G true), connectedComponentIn K p = range (G true))

/-- **The complete literal** of `originalRamifiedChildParameterTarget`. -/
def originalRamifiedChildParameterFullLiteralTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0),
    let s : Bool := T.sign D (T.children D w).1 (T.children D w).2
    let u : Real.Angle := ((if h then cB else cA : ℝ) : Real.Angle)
    let q : ℂ → ℝ × ℝ :=
      if h then fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))
      else fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)
    let C : Bool → ℂ → ℂ := fun b z => if b then (starRingEnd ℂ) z else z
    let U : ℂ → ℂ := fun z : ℂ =>
      if s then (starRingEnd ℂ) ((starRingEnd ℂ) (((angleH u : Circle) : ℂ) ^ 2) * z)
      else (starRingEnd ℂ) (((angleH u : Circle) : ℂ) ^ 2) * z
    let Uinv : ℂ → ℂ := fun Z : ℂ => ((angleH u : Circle) : ℂ) ^ 2 * C s Z
    let P : closedBall (0 : ℂ) 2 → Parameters := fun z => (-u, ⟨U z, by
      rw [mem_closedBall_zero_iff]
      have hz := mem_closedBall_zero_iff.1 z.2
      simp only [U]
      split_ifs <;>
        simp only [Complex.norm_conj, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul] <;> exact hz⟩)
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let sign := T.sign (D + 1) a
    let m := sign k ^^ true
    let d : Fin (T.kinkCount (D + 1) a) → ℂ → ℂ := fun ℓ v =>
      1 + (((7 / (32 * ((k.val : ℝ) - (ℓ.val : ℝ)))) : ℝ) : ℂ) * v
    let φ : ℂ → ℝ := fun v => ∑ ℓ : Fin (T.kinkCount (D + 1) a), if ℓ = k then 0 else
      ((phaseExponent (sign ℓ) : ℤ) : ℝ) * Real.arctan ((d ℓ v).im / (d ℓ v).re)
    let B : ℝ := ∑ ℓ : Fin (T.kinkCount (D + 1) a), if ℓ = k then 0 else
      238 / (2048 * |(k.val : ℝ) - (ℓ.val : ℝ)| - 119)
    B < 1 ∨ T.kinkCount (D + 1) w ≤ 9 →
    ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
      let v := C m ((if b then -lq else lq) + (wtr : ℂ) * ξ)
      let z := Uinv (childA k + childC (n := T.kinkCount (D + 1) a) • v)
      let α : ℝ := (if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16) - φ v
      let σ : ℝ := if b then (9 * Real.pi - 3 / 4 - α) / 4 else (α + 3 * Real.pi - 3 / 4) / 4
      let ζ : ℂ := if b then frameInv (AIII α) true ξ else frameInv (AI α) false ξ
      let c : ℂ := C (sign k) ((((angleH (σ : Real.Angle) ^ 2)⁻¹ : Circle) : ℂ) * ζ)
      ‖z‖ ≤ 2 ∧ ‖c‖ ≤ 2 ∧
      q z ∈ descPiece T D w L 0 (h, v₀) ∧
      tubeChart ((σ : Real.Angle), ζ) = ((α : Real.Angle), C m v) ∧
      ∃ (zB : closedBall (0 : ℂ) 2) (p : Parameters),
        (zB : ℂ) = z ∧ p.1 = -(σ : Real.Angle) ∧ (p.2 : ℂ) = c ∧
        P zB = stdPattern sign k p ∧
        ∀ p' : Parameters, stdPattern sign k p' = P zB → p' = p

end Poincare4D.ActualTypeIIRamifiedHatch
