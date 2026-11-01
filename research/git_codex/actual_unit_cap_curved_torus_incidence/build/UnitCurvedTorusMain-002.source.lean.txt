import UnitCurvedTorusAdded
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapCurvedTorusIncidence
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualIntegerFrequencyTwistPatch
theorem actual_unit_cap_curved_torus_incidence : unitCapCurvedTorusIncidenceTarget := unitCapCurvedTorusIncidenceTarget_holds

theorem actual_unit_cap_curved_torus_incidence_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),‖beta‖=1 →
    ∀ q∈ClosedBoundaryTwistPatch.rectangle,
      L.capNew (unitSource theta0 L.P.epsilon q)∈chartUnitTorus c ↔
        curvedTorusEquation beta L.P.epsilon m q := actual_unit_cap_curved_torus_incidence

theorem actual_unit_cap_flat_added_not_torus : unitCapFlatAddedNotTorusTarget := unitCapFlatAddedNotTorusTarget_holds

theorem actual_unit_cap_flat_added_not_torus_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),‖beta‖=1 → beta.re=0 →
    ∀ q∈addedSource m,L.capNew (unitSource theta0 L.P.epsilon q)∉chartUnitTorus c := actual_unit_cap_flat_added_not_torus

end Poincare4D.ActualUnitCapCurvedTorusIncidence
#print axioms Poincare4D.ActualUnitCapCurvedTorusIncidence.actual_unit_cap_curved_torus_incidence
#print axioms Poincare4D.ActualUnitCapCurvedTorusIncidence.actual_unit_cap_flat_added_not_torus
