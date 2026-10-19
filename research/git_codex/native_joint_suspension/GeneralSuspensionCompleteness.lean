import GeneralComparisonSuspension
import ProductCompleteness

/-! Reuse the already proved native compact-support completeness theorem.
This supplies real integral curves and a complete solution family on the
ORIGINAL W×R, without a boundaryless replacement atlas or assumed flow. -/

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeJointSuspension

open ProperCobordism NativeComparisonTransport NativeSuspensionFlow

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {H : CappedCylinder (U : Set P) × ℝ → ℝ} {ε : ℝ}

/-- The genuinely constructed compact, end-tangent suspension has an actual
complete solution family by the existing native ODE theorem. -/
theorem GeneralComparisonSuspension.hasProductCompleteSolutionFamily
    (S : GeneralComparisonSuspension U H ε) : HasProductCompleteSolutionFamily U S.Z :=
  exists_product_complete_solution_family U S.Z S.smooth S.tangent_ends S.compact_support

end Poincare4D.NativeJointSuspension

#print axioms Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.hasProductCompleteSolutionFamily
