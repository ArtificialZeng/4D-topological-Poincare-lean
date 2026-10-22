import ActualCylinderBandDiffeomorph

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRetainedCylinderGeometry
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualRoundedRetainedTorus ManifoldRelativeImmersion
open CanonicalSphereArcNormal ActualCompressionHemisphereRank
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Full unchanged native retained-cylinder target. The actual inverse,
smoothness, embedding, recovery and native rank are produced, not premises. -/
theorem nativeRetainedCylinderTarget_holds : nativeRetainedCylinderTarget := by
  intro a ha ha'
  dsimp only
  exact ⟨cylinderPoint_native_smooth a (by linarith),cylinderPoint_isEmbedding a ha',
    fun q => ⟨cylinderPoint_height a (by linarith) q,cylinderPoint_direction a ha' q⟩,
    cylinderPoint_native_rank a ha'⟩

end Poincare4D.ActualRetainedCylinderGeometry
#print axioms Poincare4D.ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds
