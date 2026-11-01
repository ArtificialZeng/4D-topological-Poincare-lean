import CurvedLocalCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseLocalImplicit
open ActualCurvedTorusPhaseReduction

theorem actual_curved_phase_local_implicit : curvedPhaseLocalImplicitTarget :=
  curvedPhaseLocalImplicitTarget_holds

theorem actual_curved_phase_local_implicit_literal :
    ∀ beta : ℂ, ‖beta‖ = 1 → beta.re = 0 → Nonempty (PhaseLocalRootData beta) :=
  actual_curved_phase_local_implicit
end Poincare4D.ActualCurvedPhaseLocalImplicit
#print axioms Poincare4D.ActualCurvedPhaseLocalImplicit.actual_curved_phase_local_implicit
#print axioms Poincare4D.ActualCurvedPhaseLocalImplicit.actual_curved_phase_local_implicit_literal
