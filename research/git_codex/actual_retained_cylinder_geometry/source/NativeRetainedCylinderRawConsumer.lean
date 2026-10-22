import NativeRetainedCylinderMain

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

/-- Literal expanded frozen native cylinder target, with the SAME P,
actual Circle/sphere atlases and original recovery functions. -/
theorem exact_raw_native_retained_cylinder :
  ∀ (a:ℝ) (ha:0<a) (ha':a<1/2),
    let P:=cylinderPoint a (by linarith)
    ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel ∞ P ∧
    Topology.IsEmbedding P ∧
    (∀ q,CompressionSphere.sh (P q)=q.2.val ∧ CompressionSphere.cylDir (P q)=q.1) ∧
    (∀ q,Injective (mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel P q)) :=
  nativeRetainedCylinderTarget_holds

end Poincare4D.ActualRetainedCylinderGeometry
#print axioms Poincare4D.ActualRetainedCylinderGeometry.exact_raw_native_retained_cylinder
