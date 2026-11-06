import TypeIIDescendantTraceTarget
import DesignOpenCharts
import DesignDatum
import DepthTubes
import WhiteheadSpanningDiskSlice

/-!
# CL-ACTUAL-TYPE-II-HATCH-MERIDIAN: frozen raw targets (root 9ec36e9ef)

Codex root dispatched this task (`integration 9ec36e9ef`, `CL-ACTUAL-TYPE-II-HATCH-MERIDIAN/TASK.md`, spec sha256
`b910b2aa…`). Both primary raw contracts are frozen here, before any proof.

**`originalHatchMeridianTarget`.**
1. The ENTIRE original hatch-to-meridian source trace on the actual parent port of `w`, with sign `s_w` of `w`'s own
   parent port:
   - `hatch h = q_h '' B₂`;
   - `U_h` is an `Isometry` (root raw review `19b7fe031`, revision 2), with inverse `U_h⁻¹` and the norm law;
   - the exact physical read `sourceRead T D w L (q_h z) = toPair (stdPath T (D + 1) w (P_h z))`;
   - for every depth `j` and every actual `v : Desc T D w j`, the equality of WHOLE source subsets
     `descPiece … j (h, v) = q_h '' {z | P_h z ∈ range (relStd T (D + 1) (j + 1) v.val)}`.
2. The actual signed, ramified one-step equations of `stdPattern sign k`, for every `n`, `sign` and `k`:
   - the constants `childA k = 2k / (n + 1)` and `childC = 7 / (16 (n + 1))`;
   - the physical and normalized forward fields, keeping the full nonconstant phase `childPhase sign k v`;
   - the unclamped phase `childPhase sign k v = innerPhaseExtension sign k (4 v)`;
   - the guarded inverse criterion and its unique preimage.
3. The actual successor consumer: `q_h z ∈ descPiece … 0 (h, v₀)` iff the guard holds at `(−u_h, U_h z)`, for the
   literal parent `(T.children (D + 1) v₀.val).1` (which is `w`), its sign and its ordered port.

**`originalUnaryHatchComponentTarget`.** In the subcase `T.kinkCount (D + 1) w = 1`, the depth-zero source piece of
ONE label `(h, v₀)` is EXACTLY the union of two literal disk images `range G_σI ∪ range G_σIII`. Both are nonempty,
compact and connected, they are disjoint, both maps are closed embeddings of `B₂`, and each is the connected
component in the piece of each of its points.

**Deferred.** The explicit phase product over all ports and the `9/4` denominator bound are deferred to a subsequent
module of this task (root's TASK allows this). Both primary contracts are complete without them.

Not claimed:
- that both components survive all depths;
- that a general ramified step has exactly two components;
- source diameter, hairs, the mapping cylinder, Casson standardness, DET and Poincaré.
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

/-- `C_b`: complex conjugation when `b`. -/
def conjIf (b : Bool) (z : ℂ) : ℂ := if b then (starRingEnd ℂ) z else z

/-- The literal affine map of the lower hatch (the map of `spanHatchLow`). -/
def lowMap (z : ℂ) : ℝ × ℝ := ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)

/-- The literal affine map of the upper hatch (the map of `spanHatchHigh`). -/
def highMap (z : ℂ) : ℝ × ℝ := (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))

/-- `q_h`. -/
def hatchMap (h : Bool) : ℂ → ℝ × ℝ := if h then highMap else lowMap

/-- `u_h`: the tube angle of the hatch. -/
def hatchAngle (h : Bool) : Real.Angle := ((if h then cB else cA : ℝ) : Real.Angle)

/-- `s_w`: the literal sign of `w`'s OWN parent port. -/
def parentSign (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) : Bool :=
  T.sign D (T.children D w).1 (T.children D w).2

/-- `U_h z = C_{s_w} (conj (e(u_h)²) · z)`. -/
def diskU (s : Bool) (u : Real.Angle) (z : ℂ) : ℂ :=
  conjIf s ((starRingEnd ℂ) (((angleH u : Circle) : ℂ) ^ 2) * z)

/-- `U_h⁻¹ Z = e(u_h)² · C_{s_w} Z`. -/
def diskUinv (s : Bool) (u : Real.Angle) (Z : ℂ) : ℂ := ((angleH u : Circle) : ℂ) ^ 2 * conjIf s Z

/-- `P_h z = (−u_h, U_h z)`. -/
def hatchParam (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (h : Bool) (z : closedBall (0 : ℂ) 2) : Parameters :=
  (-hatchAngle h, ⟨diskU (parentSign T D w) (hatchAngle h) z, by
    rw [mem_closedBall_zero_iff]
    unfold diskU conjIf
    have hz := mem_closedBall_zero_iff.1 z.2
    split_ifs <;>
      simp only [Complex.norm_conj, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul] <;> exact hz⟩)

/-- **The actual hatch meridian trace, one-step equations and guarded inverse.** -/
def originalHatchMeridianTarget : Prop :=
  -- (1) the entire actual source trace
  (∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool),
    hatch h = hatchMap h '' closedBall (0 : ℂ) 2 ∧
    Isometry (diskU (parentSign T D w) (hatchAngle h)) ∧
    (∀ z : ℂ, diskUinv (parentSign T D w) (hatchAngle h) (diskU (parentSign T D w) (hatchAngle h) z) = z ∧
      diskU (parentSign T D w) (hatchAngle h) (diskUinv (parentSign T D w) (hatchAngle h) z) = z ∧
      ‖diskU (parentSign T D w) (hatchAngle h) z‖ = ‖z‖) ∧
    (∀ z : closedBall (0 : ℂ) 2,
      sourceRead T D w L (hatchMap h z) = toPair (stdPath T (D + 1) w (hatchParam T D w h z))) ∧
    (∀ (j : ℕ) (v : Desc T D w j),
      descPiece T D w L j (h, v) =
        (fun z : closedBall (0 : ℂ) 2 => hatchMap h z) ''
          {z : closedBall (0 : ℂ) 2 | hatchParam T D w h z ∈ range (relStd T (D + 1) (j + 1) v.val)})) ∧
  -- (2) the actual signed, ramified one-step equations, unclamped phase and guarded inverse
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    childA k = (((2 * (k.val : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) ∧
    childC (n := n) = 7 / (16 * ((n : ℝ) + 1)) ∧
    (∀ b : Parameters,
      let x := tubeChart (-b.1, ((angleH (-b.1) ^ 2 : Circle) : ℂ) * conjIf (sign k) (b.2 : ℂ))
      let v := conjIf (sign k ^^ true) x.2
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
      let y : Real.Angle × ℂ := (angleH.symm ((childPhase sign k v)⁻¹ * angleH θ), conjIf (sign k ^^ true) v)
      let x := tubeChart.symm y
      let ξ := ((((angleH x.1 ^ 2)⁻¹ : Circle) : ℂ) * x.2)
      ((θ, Z) ∈ toPair '' range (stdPattern sign k) ↔ y ∈ tubeChart.target ∧ ‖x.2‖ ≤ 2) ∧
      (y ∈ tubeChart.target → ‖x.2‖ ≤ 2 →
        ‖v‖ ≤ 2 ∧ ‖conjIf (sign k) ξ‖ = ‖x.2‖ ∧
        ∃ b : Parameters, b.1 = -x.1 ∧ (b.2 : ℂ) = conjIf (sign k) ξ ∧ toPair (stdPattern sign k b) = (θ, Z) ∧
          ∀ b' : Parameters, toPair (stdPattern sign k b') = (θ, Z) → b' = b))) ∧
  -- (3) the actual successor consumer at depth zero
  (∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0)
      (z : closedBall (0 : ℂ) 2),
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let sign := T.sign (D + 1) a
    let θ := -hatchAngle h
    let Z := diskU (parentSign T D w) (hatchAngle h) z
    let v := (childC (n := T.kinkCount (D + 1) a))⁻¹ • (Z - childA k)
    let y : Real.Angle × ℂ := (angleH.symm ((childPhase sign k v)⁻¹ * angleH θ), conjIf (sign k ^^ true) v)
    a = w ∧
    (hatchMap h z ∈ descPiece T D w L 0 (h, v₀) ↔ y ∈ tubeChart.target ∧ ‖(tubeChart.symm y).2‖ ≤ 2))

/-- **The actual unary first step: two compact connected source disk components of ONE label.** -/
def originalUnaryHatchComponentTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0),
    T.kinkCount (D + 1) w = 1 →
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let m := T.sign (D + 1) a k ^^ true
    let θ₀ : ℝ := if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16
    let σI : ℝ := (θ₀ + 3 * Real.pi - 3 / 4) / 4
    let σIII : ℝ := (9 * Real.pi - 3 / 4 - θ₀) / 4
    let G := fun (σ : ℝ) (z : closedBall (0 : ℂ) 2) =>
      hatchMap h (diskUinv (parentSign T D w) (hatchAngle h)
        ((7 / 32 : ℝ) • conjIf m (tubeChart ((σ : Real.Angle), (z : ℂ))).2))
    let K := descPiece T D w L 0 (h, v₀)
    (-hatchAngle h : Real.Angle) = (θ₀ : Real.Angle) ∧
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
