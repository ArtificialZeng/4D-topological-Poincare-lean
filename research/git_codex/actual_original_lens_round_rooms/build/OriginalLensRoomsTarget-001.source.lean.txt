import WholeBoundarySectionConsumers
import LensBoundaryFacts
import Poincare4D.FiniteKinkPorts
import RoundTransportTrace
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff Manifold unitInterval
namespace Poincare4D.ActualOriginalLensRoundRooms
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
  ActualWholeWhitneyBoundarySection

def originalLensRoundRoomsTarget : Prop :=
  ∀ (n : ℕ) (p : FiniteKinkPorts.Label n → ℂ),
    Function.Injective p → (∀ l, p l ∈ interior complexLens) →
    ∀ (amax : ℝ), 0 < amax →
    ∃ a : ℝ, 0 < a ∧ a < min amax GlobalSelfPlumbing.portRadius ∧
    ∃ hroom : ∀ l, Metric.closedBall (p l) a ⊆ interior complexLens,
    ∃ h : complexLens ≃ₜ ↥(Metric.closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n)),
      Pairwise (fun l k => Disjoint (Metric.closedBall (p l) a) (Metric.closedBall (p k) a)) ∧
      (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t true).val) ∧
      (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t false).val) ∧
      (∀ (l : FiniteKinkPorts.Label n) (u : ℂ) (hu : ‖u‖ ≤ a),
        (h ⟨p l + u, interior_subset (hroom l (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu))⟩).val =
          FiniteKinkPorts.center l + (GlobalSelfPlumbing.portRadius / a) • star u)
end Poincare4D.ActualOriginalLensRoundRooms
