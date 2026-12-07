import Poincare4DModern.Final.Frontier_FR
import Poincare4DModern.Accept.Swarm_P1A_Casson
import Poincare4DModern.Accept.Swarm_S1B
import Poincare4DModern.Accept.Swarm_S3

/-!
# Conditional frontier theorem (Swarm, 4 open residuals — Layer 3 100% CLOSED!)

Composes the frozen gated 7-residual frontier theorem
`Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR` with the three
unconditionally closed and gated Swarm closures:
- Frontier #1 (`Poincare4DModern.Accept.swarm_p1a_casson_closed : P1ACassonSequentialPendingHyp`)
- Frontier #6 (`Poincare4DModern.Accept.swarm_step1b_leveledTrade : W2PreparedLeveledTrade5D`,
  discharging Step 1B `BKKPR20Step1BObligation5D_v2` via `swarm_step1b_closed` — sealing ALL of
  Layer 3: Step 1B + Step 2 + Step 3!)
- Frontier #7 (`Poincare4DModern.Accept.swarm_step3_selectedA7RawNeckProducer :
  Step3SelectedA7RawNeckProducerResidual5D`, discharging Step 3
  `BKKPR20Step3Obligation5D_preparedSmoothNecks` with gated non-vacuity `swarm_step3_nonvacuous`).

Top-level obligations unconditionally closed: **4 of 5** (Final Wiring, Step 1B, Step 2, Step 3 —
100% of Layer 3 Proper 5D h-Cobordism!).
This theorem remains CONDITIONAL on the 4 explicitly listed Layer 2 (4D DET) open residual
propositions; it is not an unconditional proof of the 4D topological Poincaré theorem.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open scoped ContinuousMap

/-- Machine-checked conditional reduction of the exact frozen `problem.md` 4D topological
Poincaré statement to the **4 remaining Layer 2 (4D DET) open residual propositions** (Frontier #1
Casson sequential pending cancellation, Frontier #6 / Step 1B leveled trade, and Frontier #7 /
Step 3 prepared smooth necks unconditionally discharged and gated). -/
theorem poincare_4d_topological_of_open_residuals_Swarm
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece)
    (hTorus : Poincare4DModern.Core.P1AStage4TorusAttachments_piece)
    (hSep : Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3)
    (hAssembly : Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3)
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
    Poincare4DModern.Accept.swarm_step1b_leveledTrade
    Poincare4DModern.Accept.swarm_step3_selectedA7RawNeckProducer
    h

end Poincare4DModern.Final

#print axioms Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_Swarm
