import CurvedPhaseAlgebra

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedTorusPhaseReduction
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitPolarTwistPatch ActualIntegerFrequencyTwistPatch ActualUnitCapCurvedTorusIncidence

/-- Only this intermediate takes the exact physical supplier. Final Main
must supply the real current original-chart incidence producer. -/
theorem curvedPhasePhysical_of_incidence (hPhysical : unitCapCurvedTorusIncidenceTarget) :
    curvedPhasePhysicalTarget := by
  intro X _ _ _ _ cap c theta0 beta a U E m caller L hbeta q hq
  exact (hPhysical X cap c theta0 beta a U E m caller L hbeta q hq).trans
    (curved_equation_phase beta L.P.epsilon m q)
end Poincare4D.ActualCurvedTorusPhaseReduction
#print axioms Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhasePhysical_of_incidence
