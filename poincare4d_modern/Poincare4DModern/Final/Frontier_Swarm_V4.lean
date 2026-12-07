import Poincare4DModern.Final.MasterReductionV2
import Poincare4DModern.Accept.S2
import Poincare4DModern.Accept.Swarm_S1B
import Poincare4DModern.Accept.Swarm_S3
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV4Canon4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Interface4D

/-!
# End-to-End Repaired-Target Frontier Bridge (`Frontier_Swarm_V4`, 4 active Layer 2 DET residuals)

Composes the **exact four repaired Layer 2 (4D DET) residual targets** currently under active
formalization directly into the **unchanged frozen** Pillar A (`hP1A_v3`), Pillar B (`hP1B_v3`),
`twoScaleGenuineSmoothCInfDETStatement_of_v3`, and `poincare_4d_topological_of_active_BKKPR20_pipeline_v2`,
together with the unconditionally closed and gated Layer 3 + Casson closures:
- Frontier #1 (`swarm_p1a_casson_sequential_pending`, consumed inside `p1a_reduction_v3_of_v4_canon`)
- Step 1B (`Poincare4DModern.Accept.swarm_step1b_closed`)
- Step 2 (`Poincare4DModern.Accept.step2_closed`)
- Step 3 (`Poincare4DModern.Accept.swarm_step3_closed`)

This theorem is CONDITIONAL on the 4 explicitly listed repaired Layer 2 (4D DET) propositions
(`P1AWhitneyCompletionHyp_v4_canon`, `P1AStage4TorusAttachments_v4_canon`,
`P1BHeight2CoreCapSeparationV3_v2`, `P1BSeparatedGeometricTowerAssemblyV3_v2`). It is NOT an
unconditional proof of the 4D topological Poincaré conjecture; rather, it kernel-certifies that
discharging these exact 4 repaired propositions closes the untouched frozen `problem.md` theorem
with zero hidden interface mismatch.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open scoped ContinuousMap

/-- Machine-checked end-to-end reduction of the exact untouched frozen `problem.md` 4D topological
Poincaré statement to the **4 active repaired Layer 2 (4D DET) residual propositions**, routing
through unchanged frozen `hP1A_v3`, `hP1B_v3`, `twoScaleGenuineSmoothCInfDETStatement_of_v3`, and
`poincare_4d_topological_of_active_BKKPR20_pipeline_v2`. -/
theorem poincare_4d_topological_of_repaired_DET_residuals_SwarmV4
    (hWhitney_v4 : Poincare4DModern.Core.P1AWhitneyCompletionHyp_v4_canon)
    (hTorus_v4 : Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon)
    (hSep_v2 : Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3_v2)
    (hAssembly_v2 : Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3_v2)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  poincare_4d_topological_of_active_BKKPR20_pipeline_v2
    (Poincare4DModern.Core.twoScaleGenuineSmoothCInfDETStatement_of_v3
      (Poincare4DModern.Core.p1a_reduction_v3_of_v4_canon hWhitney_v4 hTorus_v4)
      (Poincare4DModern.Core.hP1B_v3_of_separatedGeometricTowerAssembly_v2 hSep_v2 hAssembly_v2))
    Poincare4DModern.Accept.swarm_step1b_closed
    Poincare4DModern.Accept.step2_closed
    Poincare4DModern.Accept.swarm_step3_closed
    h

end Poincare4DModern.Final

#print axioms Poincare4DModern.Final.poincare_4d_topological_of_repaired_DET_residuals_SwarmV4
