import UnitCurvedTorusAlgebra
import PolarRoomCore
import UnitPolarCoordinates

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapCurvedTorusIncidence
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitPolarTwistPatch

theorem scaled_normal_one (epsilon : ℝ) (p : ActualUnitPolarTwistPatch.Four) :
    centeredScale epsilon p 1=epsilon*p 1 := by
  simp [centeredScale,ActualNativeTwistRoom.center,smul_eq_mul,Matrix.vecHead,Matrix.vecTail]

theorem scaled_normal_two (epsilon : ℝ) (p : ActualUnitPolarTwistPatch.Four) :
    centeredScale epsilon p 2=epsilon*p 2 := by
  simp [centeredScale,ActualNativeTwistRoom.center,smul_eq_mul,Matrix.vecHead,Matrix.vecTail]

theorem scaled_normal_three (epsilon : ℝ) (p : ActualUnitPolarTwistPatch.Four) :
    centeredScale epsilon p 3=epsilon*p 3 := by
  simp [centeredScale,ActualNativeTwistRoom.center,smul_eq_mul,Matrix.vecHead,Matrix.vecTail]

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}

/-- Both partial-chart inputs are in the real source. The first unit-circle
condition uses the actual polar source clock, so the other radial root is
excluded by proved geometry, not an assumed incidence equivalence. -/
theorem chart_torus_iff (E : PolarRoom cap c theta0 beta a U)
    (p : ActualUnitPolarTwistPatch.Four) (hp : p∈E.chart.source) :
    E.chart p∈chartUnitTorus c ↔
      p 2=0 ∧ ‖(polarParam theta0 beta p).2‖=1 := by
  have hs := E.source_coordinates p hp
  have hv : |p 2|<1/2 :=
    lt_of_lt_of_le (E.source_clock p hp) (min_le_right _ _)
  have hn : ‖(polarParam theta0 beta p).1‖=1-p 2 :=
    baseline_norm theta0 (p 0) (p 2) hv
  rw [E.formula]
  constructor
  · rintro ⟨z,hz,hzval⟩
    have he : z=polarParam theta0 beta p := c.toOpenPartialHomeomorph.injOn hz.1 hs hzval
    rw [he] at hz
    refine ⟨?_,hz.2.2⟩
    have hf : ‖(polarParam theta0 beta p).1‖=1 := hz.2.1
    rw [hn] at hf
    linarith
  · rintro ⟨hzero,hsecond⟩
    refine ⟨polarParam theta0 beta p,⟨hs,?_,hsecond⟩,rfl⟩
    rw [hn,hzero,sub_zero]

end Poincare4D.ActualUnitCapCurvedTorusIncidence
#print axioms Poincare4D.ActualUnitCapCurvedTorusIncidence.chart_torus_iff
