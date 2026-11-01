import CurvedGlobalCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseGlobalRoot
open Set Function Filter Metric Topology
open scoped ContDiff
open ActualCurvedTorusPhaseReduction ActualCurvedPhaseLocalImplicit

theorem actual_curved_phase_global_for_local : curvedPhaseGlobalForLocalTarget :=
  curvedPhaseGlobalForLocalTarget_holds
theorem actual_curved_phase_global_root : curvedPhaseGlobalPrimitiveTarget :=
  curvedPhaseGlobalPrimitiveTarget_holds

theorem actual_curved_phase_global_root_literal :
    ∀ beta : ℂ,‖beta‖=1 → beta.re=0 →
      ∃ L : PhaseLocalRootData beta,∃ delta : ℝ,
        0<delta ∧ delta<L.delta ∧
        ∀ epsilon : ℝ,|epsilon|<delta →
          (L.branch epsilon).1∈Ioo (Real.pi/4) (3*Real.pi/4) ∧
          (L.branch epsilon).2∈Ioo (1/4 : ℝ) (3/4) ∧
          ContDiffAt ℝ 1 L.branch epsilon ∧
          (fderiv ℝ (phaseLift beta epsilon) (L.branch epsilon)).IsInvertible ∧
          ∀ (z : Circle) (v : ℝ),v∈Icc (0 : ℝ) 2 →
            (phaseReduced beta epsilon z v=(0,0) ↔
              z=Circle.exp (L.branch epsilon).1 ∧ v=(L.branch epsilon).2) :=
  actual_curved_phase_global_root
end Poincare4D.ActualCurvedPhaseGlobalRoot
#print axioms Poincare4D.ActualCurvedPhaseGlobalRoot.actual_curved_phase_global_for_local
#print axioms Poincare4D.ActualCurvedPhaseGlobalRoot.actual_curved_phase_global_root
