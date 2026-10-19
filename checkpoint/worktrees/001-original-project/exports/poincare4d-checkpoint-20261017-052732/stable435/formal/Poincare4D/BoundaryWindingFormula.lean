import Poincare4D.CircleDegreeWinding
import Poincare4D.BoundaryWindingCount

/-! The complete integer formula for the actual single-kink intersection
count in the bounded, whole-hole-constant normal-graph class. The original
boundary value may have arbitrary phase; zero count is an iff, not merely
a sufficient prescribed-winding condition. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.BoundaryWindingFormula
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingPushOff RegularNormalPushOff
open FramingInvariant BoundaryWindingCount

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

theorem normalAngle_boundaryMap (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0) :
    (normalAngle normalRadius).comp (boundaryMap f hf hb hn) =
      ComplexBoundaryDegree.boundaryAngle (by norm_num) hf hn := by
  apply ContinuousMap.ext
  intro θ
  rw [ComplexBoundaryDegree.boundaryAngle_apply]
  change FiniteOuterTorusTwist.phaseCoordinate.symm
    (phase (f (BoundaryTubeMarking.circleCoordinate.symm θ))
      (hn _ (BoundaryTubeMarking.circleCoordinate.symm θ).property)) = _
  apply congrArg FiniteOuterTorusTwist.phaseCoordinate.symm
  apply Subtype.ext
  simp only [phase_coe, BoundaryTubeMarking.circleCoordinate_symm_coe]
  rfl

theorem boundaryWinding_eq_actual_normalWinding (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0) :
    ComplexBoundaryDegree.boundaryWinding (by norm_num) hf hn =
      normalWinding (baseCircleLoop.map (boundaryMap f hf hb hn).continuous) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp : (baseCircleLoop.map (boundaryMap f hf hb hn).continuous).map
      (normalAngle normalRadius).continuous =
        baseCircleLoop.map ((normalAngle normalRadius).comp (boundaryMap f hf hb hn)).continuous := by
    ext t
    rfl
  unfold normalWinding
  rw [hp]
  have h := congrArg (fun ρ : C(loopCircle, loopCircle) =>
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦baseCircleLoop.map ρ.continuous⟧))
      (normalAngle_boundaryMap f hf hb hn)
  exact h.symm

theorem signedCount_eq_boundaryWinding (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hfinite : (zeroSet f).Finite)
    (hd : ∀ z ∈ zeroSet f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet f, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    RegularPushOffCount.signedCount negative f w =
      ComplexBoundaryDegree.boundaryWinding (by norm_num) hf hn +
        (if negative then -2 else 2) := by
  rw [RegularPushOffInvariance.signedCount_eq_normalIndex negative f hf hb w hw hh hfinite,
    CircleDegreeWinding.normalIndex_eq_boundaryWinding (by norm_num) hf hfinite hn hd hdet]

theorem signedCount_eq_actual_normalWinding (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hfinite : (zeroSet f).Finite)
    (hd : ∀ z ∈ zeroSet f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet f, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    RegularPushOffCount.signedCount negative f w =
      normalWinding (baseCircleLoop.map (boundaryMap f hf hb hn).continuous) +
        (if negative then -2 else 2) := by
  rw [signedCount_eq_boundaryWinding negative f hf hb hn w hw hh hfinite hd hdet,
    boundaryWinding_eq_actual_normalWinding f hf hb hn]

theorem signedCount_zero_iff_winding (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hfinite : (zeroSet f).Finite)
    (hd : ∀ z ∈ zeroSet f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet f, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    RegularPushOffCount.signedCount negative f w = 0 ↔
      normalWinding (baseCircleLoop.map (boundaryMap f hf hb hn).continuous) =
        CorrectedBoundaryTwist.exponent negative := by
  rw [signedCount_eq_actual_normalWinding negative f hf hb hn w hw hh hfinite hd hdet]
  cases negative <;> simp only [Bool.false_eq_true, ↓reduceIte, CorrectedBoundaryTwist.exponent] <;>
    omega

end Poincare4D.BoundaryWindingFormula
