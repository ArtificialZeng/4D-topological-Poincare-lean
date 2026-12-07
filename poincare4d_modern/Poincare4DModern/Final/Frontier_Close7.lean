import Poincare4DModern.Final.Frontier_FR
import Poincare4DModern.Accept.Swarm_P1A_Casson
import Poincare4DModern.Accept.S3_Closed

/-!
# Conditional frontier theorem (Close7, 5 open residuals)

Composes the frozen gated 7-residual frontier theorem
`Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR` with:
- Frontier #1 (`Poincare4DModern.Accept.swarm_p1a_casson_closed : P1ACassonSequentialPendingHyp`),
  independently machine-gated via `gate.sh`;
- Frontier #7 (`Poincare4DModern.Accept.s3_selected_a7_closed : Step3SelectedA7RawNeckProducerResidual5D`),
  unconditionally discharging Step 3 (`BKKPR20Step3Obligation5D_preparedSmoothNecks`) via the Close7
  pipeline (`Accept/S3_Closed.lean`, with non-vacuity witness `s3_preparedSmoothNeckWitness_nonvacuous`).

Top-level obligations unconditionally closed: **3 of 5** (Final Wiring, Step 2, Step 3).
This theorem remains CONDITIONAL on the 5 explicitly listed open residual propositions; it is NOT
an unconditional proof of the 4D topological Poincaré conjecture.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open scoped ContinuousMap

/-- Machine-checked conditional reduction of the exact frozen `problem.md` 4D topological
Poincaré statement to the **5 remaining open residual propositions** after unconditionally
discharging Frontier #1 (`P1ACassonSequentialPendingHyp`) and Frontier #7 / Step 3
(`Step3SelectedA7RawNeckProducerResidual5D` / `BKKPR20Step3Obligation5D_preparedSmoothNecks`). -/
theorem poincare_4d_topological_of_open_residuals_Close7
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece)
    (hTorus : Poincare4DModern.Core.P1AStage4TorusAttachments_piece)
    (hSep : Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3)
    (hAssembly : Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3)
    (hTrade : Poincare4DModern.Outer.W2PreparedLeveledTrade5D)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  poincare_4d_topological_of_open_residuals_FR
    Poincare4DModern.Accept.swarm_p1a_casson_closed
    hWhitney
    hTorus
    hSep
    hAssembly
    hTrade
    Poincare4DModern.Accept.s3_selected_a7_closed
    h

end Poincare4DModern.Final

#print axioms Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_Close7
