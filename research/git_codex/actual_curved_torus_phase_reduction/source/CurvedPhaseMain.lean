import CurvedPhasePhysical
import CurvedPhaseJet
import UnitCurvedTorusMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedTorusPhaseReduction
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitPolarTwistPatch ActualIntegerFrequencyTwistPatch ActualUnitCapCurvedTorusIncidence

/-- Actual root physical supplier is supplied internally; no hPhysical
success input remains in this final theorem. -/
theorem actual_curved_phase_physical : curvedPhasePhysicalTarget :=
  curvedPhasePhysical_of_incidence actual_unit_cap_curved_torus_incidence
theorem actual_curved_phase_unique_zero : curvedPhaseUniqueZeroTarget :=
  curvedPhaseUniqueZeroTarget_holds
theorem actual_curved_phase_jet : curvedPhaseJetTarget := curvedPhaseJetTarget_holds

theorem actual_curved_phase_physical_literal :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
      (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
      (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
      (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
      (L : UnitCapIntegerInsertionData E m caller),‖beta‖=1 →
      ∀ q∈ClosedBoundaryTwistPatch.rectangle,
        L.capNew (unitSource theta0 L.P.epsilon q)∈chartUnitTorus c ↔
          q.2=0 ∨ phaseReduced beta L.P.epsilon (Circle.exp (angle_m m q.1)) q.2=(0,0) :=
  actual_curved_phase_physical
end Poincare4D.ActualCurvedTorusPhaseReduction
#print axioms Poincare4D.ActualCurvedTorusPhaseReduction.actual_curved_phase_physical
#print axioms Poincare4D.ActualCurvedTorusPhaseReduction.actual_curved_phase_unique_zero
#print axioms Poincare4D.ActualCurvedTorusPhaseReduction.actual_curved_phase_jet
