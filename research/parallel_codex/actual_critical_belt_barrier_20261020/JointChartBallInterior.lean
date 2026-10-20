import OriginalChartBallBarrier

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCriticalBeltBarrier
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ProperCobordism ProperJointHandles
open NativeComparisonTransport OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {a b : ℝ} {N : Set (CappedCylinder (U : Set P))}

/-- Every point of the compact barrier ball is in the native interior of the
original capped cylinder, by the target containment of the supplied joint chart. -/
theorem joint_closedChartBall_native_interior
    (J : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U : Set P) | g x ∈ Icc a b ∧
      IsCriticalPointAt nativeModel g x})
    (hq : J.interior.k q = 2) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius (indexTwoChart (J.interior.D q) hq)) :
    closedChartBall (indexTwoChart (J.interior.D q) hq)
        (barrierRadius (indexTwoChart (J.interior.D q) hq) ρ) ⊆
      nativeModel.interior (CappedCylinder (U : Set P)) := by
  intro x hx
  apply J.interior.interior q x
  rw [← indexTwoChart_target_eq (J.interior.D q) hq]
  exact closedChartBall_subset_target (indexTwoChart (J.interior.D q) hq)
    (barrierRadius_lt_chart_radii (indexTwoChart (J.interior.D q) hq) hρ hρr).1.le hx

/-- The whole closed barrier ball misses both literal physical ends. -/
theorem joint_closedChartBall_disjoint_ends
    (J : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U : Set P) | g x ∈ Icc a b ∧
      IsCriticalPointAt nativeModel g x})
    (hq : J.interior.k q = 2) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius (indexTwoChart (J.interior.D q) hq)) :
    Disjoint
      (closedChartBall (indexTwoChart (J.interior.D q) hq)
        (barrierRadius (indexTwoChart (J.interior.D q) hq) ρ))
      (range (bottom (U : Set P)) ∪ range (top (U : Set P))) := by
  apply disjoint_left.mpr
  intro x hx he
  have hi := joint_closedChartBall_native_interior J q hq hρ hρr hx
  rw [← CappedBoundary.boundary_eq_ends (E := Euclidean4) U] at he
  exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi he

theorem joint_closedChartBall_disjoint_bottom
    (J : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U : Set P) | g x ∈ Icc a b ∧
      IsCriticalPointAt nativeModel g x})
    (hq : J.interior.k q = 2) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius (indexTwoChart (J.interior.D q) hq)) :
    Disjoint
      (closedChartBall (indexTwoChart (J.interior.D q) hq)
        (barrierRadius (indexTwoChart (J.interior.D q) hq) ρ))
      (range (bottom (U : Set P))) :=
  (joint_closedChartBall_disjoint_ends J q hq hρ hρr).mono_right subset_union_left

theorem joint_closedChartBall_disjoint_top
    (J : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U : Set P) | g x ∈ Icc a b ∧
      IsCriticalPointAt nativeModel g x})
    (hq : J.interior.k q = 2) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius (indexTwoChart (J.interior.D q) hq)) :
    Disjoint
      (closedChartBall (indexTwoChart (J.interior.D q) hq)
        (barrierRadius (indexTwoChart (J.interior.D q) hq) ρ))
      (range (top (U : Set P))) :=
  (joint_closedChartBall_disjoint_ends J q hq hρ hρr).mono_right subset_union_right

end Poincare4D.ActualCriticalBeltBarrier
