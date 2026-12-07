import Poincare4DModern.Core.BKKPR15_16Stage3_SwarmPendingCancellation4D

/-! Acceptance module for Frontier #1 (`Poincare4DModern.Core.P1ACassonSequentialPendingHyp`). -/

set_option autoImplicit false
open scoped Manifold ContDiff

theorem Poincare4DModern.Accept.swarm_p1a_casson_closed :
    Poincare4DModern.Core.P1ACassonSequentialPendingHyp :=
  Poincare4DModern.Core.swarm_p1a_casson_sequential_pending

theorem Poincare4DModern.Accept.swarm_p1a_casson_geometric_fine
    (η : Poincare4DModern.Core.ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Poincare4DModern.Core.Euc4 M]
    [IsManifold (𝓘(ℝ, Poincare4DModern.Core.Euc4)) ∞ M]
    {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type}
    (P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r
      (Poincare4DModern.Core.p1aPreparedGeometricRadius η) K ι) :
    Nonempty (Poincare4DModern.Core.Stage3CassonGeometricData P
      (Poincare4DModern.Core.p1aPreparedCassonRadius η)) :=
  Poincare4DModern.Core.p1a_casson_geometric_fine_of_sequential_pending
    Poincare4DModern.Accept.swarm_p1a_casson_closed η P

theorem Poincare4DModern.Accept.swarm_p1a_reduction_v3_two_residuals
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece)
    (hTorus : Poincare4DModern.Core.P1AStage4TorusAttachments_piece) :
    Poincare4DModern.Core.hP1A_v3 :=
  Poincare4DModern.Core.p1a_reduction_v3_sequential_pending
    Poincare4DModern.Accept.swarm_p1a_casson_closed hWhitney hTorus

#print axioms Poincare4DModern.Accept.swarm_p1a_casson_closed
#print axioms Poincare4DModern.Accept.swarm_p1a_casson_geometric_fine
#print axioms Poincare4DModern.Accept.swarm_p1a_reduction_v3_two_residuals
