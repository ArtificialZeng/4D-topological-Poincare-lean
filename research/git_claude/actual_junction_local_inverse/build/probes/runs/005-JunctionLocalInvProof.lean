import JunctionLocalInvFreeze

/-! # CL-RESUME-JUNCTION-LOCAL-INVERSE: the proof

The chart is `φ = lChartDiffeo (ieFamily T v) (junctionIndex T w j)`, with source `jSW` and value `jChart`. The literal
track value is `Y (t, τ) = truncC3Map (Sum.inr ⟨(t, circleCoordinate.symm τ), ht⟩)`.

1. **Containment and ε-control (topology).** `Y (0, jTau j) = φ (endpointCoord j 0)` (Codex-2's committed
   `endpoint_readout`). `(t, τ) ↦ Y` is continuous (through a time clamp), `φ.target` is open and `φ.symm` is continuous
   on it. So a small square around `(0, jTau j)` maps into `φ.target ∩ φ.symm ⁻¹' ball (endpointCoord j 0) ε`, and
   `q = φ.symm Y` lies in `jSW` with `φ q = Y`.
2. **The track as a parent patch point.** My `fullLocalArcTarget_holds` gives `Y = blockIn T 1 v (localInclusion k p)` with
   `closedRealization p = (A e^{iθ₁}, B e^{iθ₂})`. On the local half near the junction (`δ ≤ 1/100`) the angles are the
   end-piece constants and the large radius exceeds `normalRadius` (`arc_left`/`arc_right`).
3. **`q.1.im ≤ 0`.**
   - For `t > 0` the small radius `(1-t)/8 < normalRadius`, so `localInclusion p` is a parent INTERIOR point
     (`localInclusion_interior_iff`), and `jChart_eq_parent_interior` gives `q.1.im < 0`.
   - For `t = 0` the track is the ORIGINAL attach value `localInclusion (arcPatch)`, which equals `jChart (τ, 0)` by
     `jChart_parent` + `eam_jPoint`. Chart injectivity gives `q = (τ, 0)`.
4. **Exact phase.** `jChart_parent`, `blockIn` injectivity and `cdisk_injective` give `jDisk c (jPolarC q) = diskPoint p`;
   `jDiskInv_jDisk` (`jPolarC_OK`) gives `jPolarC q = jDiskInv c (diskPoint p)`. Its angles are exactly `(π/2, 0)` by
   `argAt_polar` (`port_polar`, `jDiskInv_angles`): the left port is the identity, and the right port is `signedSwap`,
   with conjugation for the negative sign. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualJunctionLocalInverse
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ActualTruncatedThirdCoreIncidence (truncC3Map truncC3Map_inr t₁)
open ActualJunctionTrackPieceCover (junctionIndex endpointCoord junctionReadout junctionLocalInverseTarget)
open ActualFullLocalArcFormula (arcLongitudinal arcCoordinates arcLongitudinal_eq)
open BoundaryPeriodicLocal (epsilon phaseConstant)

/-! ### Angles -/

theorem exp_half : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
  rw [Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem exp_three_half : ((Circle.exp (3 * Real.pi / 2) : Circle) : ℂ) = -Complex.I := by
  rw [Circle.coe_exp]
  have h : ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I + Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

/-- The end-piece angle at the right junction. -/
def rightAngle (s : Bool) : ℝ := if s then 3 * Real.pi / 2 else Real.pi / 2

/-- The plane twist turns the right-end angle into `π/2`. -/
theorem twist_right (s : Bool) (r : ℝ) :
    KinkyPlumbing.planeTwist s (r • ((Circle.exp (rightAngle s) : Circle) : ℂ)) =
      r • ((Circle.exp (Real.pi / 2) : Circle) : ℂ) := by
  cases s
  · simp [KinkyPlumbing.planeTwist, rightAngle]
  · simp only [KinkyPlumbing.planeTwist, rightAngle, ↓reduceIte, exp_three_half, exp_half]
    change (starRingEnd ℂ) (r • -Complex.I) = r • Complex.I
    rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg]

/-- **Exact junction polar angles** of a port-disk point on the `π/2` rays. -/
theorem jDiskInv_angles (s : Bool) (c : ℂ) (x : Ambient) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (h1 : x.1 - c = R • ((Circle.exp (Real.pi / 2) : Circle) : ℂ))
    (h2 : x.2 = r • ((Circle.exp (Real.pi / 2) : Circle) : ℂ)) :
    (jDiskInv s c x).2 = (Real.pi / 2 : ℂ) := by
  have hπ := Real.pi_pos
  have ha : argAt (Real.pi / 2) (x.1 - c) = Real.pi / 2 := by
    rw [h1]; exact argAt_polar hR (by rw [sub_self, abs_zero]; exact hπ)
  have hb : argAt (Real.pi / 2) x.2 = Real.pi / 2 := by
    rw [h2]; exact argAt_polar hr (by rw [sub_self, abs_zero]; exact hπ)
  change (⟨argAt (Real.pi / 2) (x.1 - c),
    argAt (Real.pi / 2) x.2 + epsilon s * argAt (Real.pi / 2) (x.1 - c) - phaseConstant s⟩ : ℂ) = _
  rw [ha, hb]
  apply Complex.ext
  · simp
  · cases s <;> simp [epsilon, phaseConstant] <;> ring

/-! ### The arc near each junction -/

/-- Left end (`0 ≤ τ ≤ 1/100`): both angles `π/2` and `σ ∈ [1/8 - 9τ, 1/8]`. -/
theorem arc_left (s : Bool) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1/100) :
    (arcCoordinates s τ).2.1 = Real.pi / 2 ∧ (arcCoordinates s τ).2.2 = Real.pi / 2 ∧
      1/8 - 9 * τ ≤ (arcCoordinates s τ).1 ∧ (arcCoordinates s τ).1 ≤ 1/8 := by
  have hL := arcLongitudinal_eq s τ
  have hπ := Real.pi_le_four
  have hπ' := Real.pi_pos
  cases s
  · rw [ActualFullLocalArcFormula.left_false, ActualFullLocalArcFormula.right_false] at hL
    simp only [arcCoordinates, ActualFullLocalArcFormula.localCoordinates_false_axis]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> nlinarith
  · rw [ActualFullLocalArcFormula.left_true, ActualFullLocalArcFormula.right_true] at hL
    have hle : arcLongitudinal true τ ≤ Real.pi / 2 := by rw [hL]; nlinarith
    simp only [arcCoordinates]
    rw [ActualFullLocalArcFormula.localCoordinates_true_left hle]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> nlinarith

/-- Right end (`1/2 - 1/100 ≤ τ ≤ 1/2`): both angles `rightAngle s` and `-σ ∈ [1/8 - 9(1/2 - τ), 1/8]`. -/
theorem arc_right (s : Bool) {τ : ℝ} (h0 : 1/2 - 1/100 ≤ τ) (h1 : τ ≤ 1/2) :
    (arcCoordinates s τ).2.1 = rightAngle s ∧ (arcCoordinates s τ).2.2 = rightAngle s ∧
      1/8 - 9 * (1/2 - τ) ≤ -(arcCoordinates s τ).1 ∧ -(arcCoordinates s τ).1 ≤ 1/8 := by
  have hL := arcLongitudinal_eq s τ
  have hπ := Real.pi_le_four
  have hπ' := Real.pi_pos
  cases s
  · rw [ActualFullLocalArcFormula.left_false, ActualFullLocalArcFormula.right_false] at hL
    simp only [arcCoordinates, ActualFullLocalArcFormula.localCoordinates_false_axis, rightAngle,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> nlinarith
  · rw [ActualFullLocalArcFormula.left_true, ActualFullLocalArcFormula.right_true] at hL
    have hge : 3 * Real.pi / 2 ≤ arcLongitudinal true τ := by rw [hL]; nlinarith
    simp only [arcCoordinates, rightAngle, ↓reduceIte]
    rw [ActualFullLocalArcFormula.localCoordinates_true_right hge]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> nlinarith

end Poincare4D.ActualJunctionLocalInverse
-- shape check of the frozen readout
open Poincare4D Poincare4D.ActualJunctionTrackPieceCover ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming in
example (T : FiniteBranchingPlumbingTower.LevelTree) (w : FiniteBranchingPlumbingTower.Vertex T 2) (j : Bool)
    (t : unitInterval) (τ : ℝ) (ht : (t : ℝ) ≤ ActualTruncatedThirdCoreIncidence.t₁) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    junctionReadout T w j t τ ht = (lChartDiffeo (ieFamily T (T.children 1 w).1) (junctionIndex T w j)).toPartialEquiv.symm
      (ActualTruncatedThirdCoreIncidence.truncC3Map T w (Sum.inr ⟨(t,
        (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : DifferentialGeometry.Topology.loopCircle)), ht⟩)) := rfl
