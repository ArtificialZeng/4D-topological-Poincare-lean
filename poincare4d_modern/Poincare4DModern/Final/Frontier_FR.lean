import Poincare4DModern.Accept.S1B
import Poincare4DModern.Accept.S2
import Poincare4DModern.Accept.S3
import Poincare4DModern.Accept.DET
import Poincare4DModern.Final.MasterReductionV2

/-!
# Conditional frontier theorem (Wave 2, FR)

Composes the currently compiled lane acceptance reductions (`Accept/DET` = `Accept/P1A` +
`Accept/P1B` through `twoScaleGenuineSmoothCInfDETStatement_of_v3`, `Accept/S1B` on the
prepared leveled trade residual per LEAD Decision 17, unconditional `Accept/S2` per
LEAD Decision 12, and `Accept/S3`) with the frozen
master reduction `Poincare4DModern.Final.poincare_4d_topological_of_active_BKKPR20_pipeline_v2`.

This theorem is CONDITIONAL on the 7 explicitly listed open residual propositions; it is not an
unconditional proof of the 4D topological Poincaré conjecture.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open scoped ContinuousMap

/-- Machine-checked conditional reduction of the exact frozen `problem.md` 4D topological
Poincaré statement to the 7 currently open residual propositions across P1A, P1B, S1B, S3
(with Step 2 unconditionally closed by `Accept/S2.lean` / LEAD Decision 12). -/
theorem poincare_4d_topological_of_open_residuals_FR
    (hCasson : Poincare4DModern.Core.P1ACassonSequentialPendingHyp)
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece)
    (hTorus : Poincare4DModern.Core.P1AStage4TorusAttachments_piece)
    (hSep : Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3)
    (hAssembly : Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3)
    (hTrade : Poincare4DModern.Outer.W2PreparedLeveledTrade5D)
    (hStep3 : Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  poincare_4d_topological_of_active_BKKPR20_pipeline_v2
    (Poincare4DModern.Accept.det_closed hCasson hWhitney hTorus hSep hAssembly)
    (Poincare4DModern.Accept.step1B_closed hTrade)
    Poincare4DModern.Accept.step2_closed
    (Poincare4DModern.Accept.step3_closed hStep3)
    h

end Poincare4DModern.Final

#print axioms Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR
