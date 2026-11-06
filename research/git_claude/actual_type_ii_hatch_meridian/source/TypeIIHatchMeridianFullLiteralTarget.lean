import TypeIIDescendantTraceTarget
import DesignOpenCharts
import DesignDatum
import DepthTubes
import WhiteheadSpanningDiskSlice

/-!
# CL-ACTUAL-TYPE-II-HATCH-MERIDIAN: frozen complete full literals (root 9ec36e9ef)

These are the two primary contracts of `TypeIIHatchMeridianTarget`, independently written out (revision 2 adds
`Isometry U`, root raw review `19b7fe031`). They use NO owned
global definition: `conjIf`, `lowMap`, `highMap`, `hatchMap`, `hatchAngle`, `parentSign`, `diskU`, `diskUinv` and
`hatchParam` are all expanded inline. Only the specification's own local names (`s_w`, `u_h`, `q_h`, `U_h`, `U_h⁻¹`,
`P_h` and the one-step `x, v, y, ξ`) are kept as local `let`s, each with its literal value.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIHatchMeridian

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge cofaceParam)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (innerPhaseExtension)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT cA cB wtε wtr)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (tubeOf hatch sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)

/-- **The complete literal** of `originalHatchMeridianTarget`. -/
def originalHatchMeridianFullLiteralTarget : Prop :=
  -- (1) the entire actual source trace
  (∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool),
    let s : Bool := T.sign D (T.children D w).1 (T.children D w).2
    let u : Real.Angle := ((if h then cB else cA : ℝ) : Real.Angle)
    let q : ℂ → ℝ × ℝ :=
      if h then fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))
      else fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)
    let U : ℂ → ℂ := fun z : ℂ =>
      if s then (starRingEnd ℂ) ((starRingEnd ℂ) (((angleH u : Circle) : ℂ) ^ 2) * z)
      else (starRingEnd ℂ) (((angleH u : Circle) : ℂ) ^ 2) * z
    let Uinv : ℂ → ℂ := fun Z : ℂ => ((angleH u : Circle) : ℂ) ^ 2 * (if s then (starRingEnd ℂ) Z else Z)
    let P : closedBall (0 : ℂ) 2 → Parameters := fun z => (-u, ⟨U z, by
      rw [mem_closedBall_zero_iff]
      have hz := mem_closedBall_zero_iff.1 z.2
      simp only [U]
      split_ifs <;>
        simp only [Complex.norm_conj, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul] <;> exact hz⟩)
    hatch h = q '' closedBall (0 : ℂ) 2 ∧
    Isometry U ∧
    (∀ z : ℂ, Uinv (U z) = z ∧ U (Uinv z) = z ∧ ‖U z‖ = ‖z‖) ∧
    (∀ z : closedBall (0 : ℂ) 2, sourceRead T D w L (q z) = toPair (stdPath T (D + 1) w (P z))) ∧
    (∀ (j : ℕ) (v : Desc T D w j),
      descPiece T D w L j (h, v) =
        (fun z : closedBall (0 : ℂ) 2 => q z) ''
          {z : closedBall (0 : ℂ) 2 | P z ∈ range (relStd T (D + 1) (j + 1) v.val)})) ∧
  -- (2) the actual signed, ramified one-step equations, unclamped phase and guarded inverse
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    childA k = (((2 * (k.val : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) ∧
    childC (n := n) = 7 / (16 * ((n : ℝ) + 1)) ∧
    (∀ b : Parameters,
      let x := tubeChart (-b.1, ((angleH (-b.1) ^ 2 : Circle) : ℂ) *
        (if sign k then (starRingEnd ℂ) (b.2 : ℂ) else (b.2 : ℂ)))
      let v := if sign k ^^ true then (starRingEnd ℂ) x.2 else x.2
      ‖v‖ ≤ 2 ∧
      (toPair (stdPattern sign k b)).2 = childA k + childC (n := n) • v ∧
      angleH (stdPattern sign k b).1 = childPhase sign k v * angleH x.1 ∧
      ((cofaceParam n (stdPattern sign k b)).1 : ℂ) =
        Poincare4D.FiniteKinkGeneratorTubes.blockCenter k + (7 / 8 : ℝ) • v ∧
      ((cofaceParam n (stdPattern sign k b)).2 : ℂ) =
        Poincare4D.GlobalSelfPlumbing.normalRadius • (((childPhase sign k v * angleH x.1 : Circle)) : ℂ)) ∧
    (∀ (v : ℂ) (u : closedBall (0 : ℂ) (Poincare4D.FiniteKinkPorts.outerRadius 1)),
      (u : ℂ) = (4 : ℝ) • v → childPhase sign k v = innerPhaseExtension sign k u) ∧
    (∀ (θ : Real.Angle) (Z : ℂ),
      let v := (childC (n := n))⁻¹ • (Z - childA k)
      let y : Real.Angle × ℂ := (angleH.symm ((childPhase sign k v)⁻¹ * angleH θ),
        if sign k ^^ true then (starRingEnd ℂ) v else v)
      let x := tubeChart.symm y
      let ξ := ((((angleH x.1 ^ 2)⁻¹ : Circle) : ℂ) * x.2)
      ((θ, Z) ∈ toPair '' range (stdPattern sign k) ↔ y ∈ tubeChart.target ∧ ‖x.2‖ ≤ 2) ∧
      (y ∈ tubeChart.target → ‖x.2‖ ≤ 2 →
        ‖v‖ ≤ 2 ∧ ‖(if sign k then (starRingEnd ℂ) ξ else ξ)‖ = ‖x.2‖ ∧
        ∃ b : Parameters, b.1 = -x.1 ∧ (b.2 : ℂ) = (if sign k then (starRingEnd ℂ) ξ else ξ) ∧
          toPair (stdPattern sign k b) = (θ, Z) ∧
          ∀ b' : Parameters, toPair (stdPattern sign k b') = (θ, Z) → b' = b))) ∧
  -- (3) the actual successor consumer at depth zero
  (∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0)
      (z : closedBall (0 : ℂ) 2),
    let s : Bool := T.sign D (T.children D w).1 (T.children D w).2
    let u : Real.Angle := ((if h then cB else cA : ℝ) : Real.Angle)
    let q : ℂ → ℝ × ℝ :=
      if h then fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))
      else fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let sign := T.sign (D + 1) a
    let θ := -u
    let Z := if s then (starRingEnd ℂ) ((starRingEnd ℂ) (((angleH u : Circle) : ℂ) ^ 2) * (z : ℂ))
      else (starRingEnd ℂ) (((angleH u : Circle) : ℂ) ^ 2) * (z : ℂ)
    let v := (childC (n := T.kinkCount (D + 1) a))⁻¹ • (Z - childA k)
    let y : Real.Angle × ℂ := (angleH.symm ((childPhase sign k v)⁻¹ * angleH θ),
      if sign k ^^ true then (starRingEnd ℂ) v else v)
    a = w ∧
    (q z ∈ descPiece T D w L 0 (h, v₀) ↔ y ∈ tubeChart.target ∧ ‖(tubeChart.symm y).2‖ ≤ 2))

/-- **The complete literal** of `originalUnaryHatchComponentTarget`. -/
def originalUnaryHatchComponentFullLiteralTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0),
    T.kinkCount (D + 1) w = 1 →
    let s : Bool := T.sign D (T.children D w).1 (T.children D w).2
    let u : Real.Angle := ((if h then cB else cA : ℝ) : Real.Angle)
    let q : ℂ → ℝ × ℝ :=
      if h then fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))
      else fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let m := T.sign (D + 1) a k ^^ true
    let θ₀ : ℝ := if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16
    let σI : ℝ := (θ₀ + 3 * Real.pi - 3 / 4) / 4
    let σIII : ℝ := (9 * Real.pi - 3 / 4 - θ₀) / 4
    let G := fun (σ : ℝ) (z : closedBall (0 : ℂ) 2) =>
      q (((angleH u : Circle) : ℂ) ^ 2 *
        (if s then (starRingEnd ℂ) ((7 / 32 : ℝ) •
            (if m then (starRingEnd ℂ) (tubeChart ((σ : Real.Angle), (z : ℂ))).2
              else (tubeChart ((σ : Real.Angle), (z : ℂ))).2))
          else (7 / 32 : ℝ) •
            (if m then (starRingEnd ℂ) (tubeChart ((σ : Real.Angle), (z : ℂ))).2
              else (tubeChart ((σ : Real.Angle), (z : ℂ))).2)))
    let K := descPiece T D w L 0 (h, v₀)
    (-u : Real.Angle) = (θ₀ : Real.Angle) ∧
    15 / 128 + 33 / 4096 < θ₀ ∧ θ₀ < 2 * Real.pi - 15 / 128 - 33 / 4096 ∧
    K = range (G σI) ∪ range (G σIII) ∧
    (range (G σI)).Nonempty ∧ (range (G σIII)).Nonempty ∧
    IsCompact (range (G σI)) ∧ IsCompact (range (G σIII)) ∧
    IsConnected (range (G σI)) ∧ IsConnected (range (G σIII)) ∧
    Disjoint (range (G σI)) (range (G σIII)) ∧
    IsClosedEmbedding (G σI) ∧ IsClosedEmbedding (G σIII) ∧
    (∀ p ∈ range (G σI), connectedComponentIn K p = range (G σI)) ∧
    (∀ p ∈ range (G σIII), connectedComponentIn K p = range (G σIII))

end Poincare4D.ActualTypeIIHatchMeridian
