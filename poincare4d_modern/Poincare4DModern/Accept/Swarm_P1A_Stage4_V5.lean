import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalF2Close_01_UncondP1AWhitneyV54D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Canon4D

/-!
# Swarm Pillar 1A Stage 4 Acceptance Target — Frontier #2 Unconditional Closure (`4 → 3`)

Proves `Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon` unconditionally (0 hypotheses,
0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`), reducing
the untouched frozen Pillar 1A target `Poincare4DModern.Core.hP1A_v3` solely to the single
remaining Pillar 1A residual `Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon`
(Frontier #3).
-/

set_option autoImplicit false

/-- Unconditional proof of Frontier #2 (`Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon`). -/
theorem Poincare4DModern.Accept.swarm_p1aWhitneyCompletionHyp_v5_canon :
    Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon :=
  Poincare4DModern.Core.swarmV5_p1aWhitneyCompletionHyp_v5_canon_uncond

/-- Reduction of untouched frozen `Poincare4DModern.Core.hP1A_v3` solely to Frontier #3
(`Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon`), with Frontier #1 (Casson
sequential pending) and Frontier #2 (`P1AWhitneyCompletionHyp_v5_canon`) both unconditionally
discharged. -/
theorem Poincare4DModern.Accept.swarm_p1a_reduction_v3_of_torus_v5
    (hTorus_v5 : Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon) :
    Poincare4DModern.Core.hP1A_v3 :=
  Poincare4DModern.Core.p1a_reduction_v3_of_v5_canon
    Poincare4DModern.Accept.swarm_p1aWhitneyCompletionHyp_v5_canon
    hTorus_v5

#print axioms Poincare4DModern.Accept.swarm_p1aWhitneyCompletionHyp_v5_canon
#print axioms Poincare4DModern.Accept.swarm_p1a_reduction_v3_of_torus_v5
