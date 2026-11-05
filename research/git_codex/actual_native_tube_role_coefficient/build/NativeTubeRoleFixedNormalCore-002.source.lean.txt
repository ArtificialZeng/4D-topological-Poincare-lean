import NativeTubeRoleOrientationDictionary
import NativeTubeRoleSourceConnectedness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ManifoldRelativeImmersion ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison
open ActualNativeOrientationNextSpec ActualNativeEndpointOrientation
open TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The correction is constant over the COMPLETE source sphere for every
actual fixed normal value. Local constancy comes from two genuine smooth
orientations, and connectedness is only that of the actual source S². -/
theorem actual_native_fixed_normal_orientation : nativeTubeFixedNormalOrientationTarget := by
  intro X _ _ _ _ oX s _ Q S b
  let : PreconnectedSpace CleanSphereArcs.SphereTwo := actual_source_sphere_preconnected
  have hc := (actual_product_orientation_agreement_locallyConstant oX Q S).comp
    (fun p : Prop => if p then (1:ℤ) else -1)
  have hmap : Continuous (fun z : CleanSphereArcs.SphereTwo =>
      (b,cellSphereDiffeomorph.symm z)) :=
    continuous_const.prodMk cellSphereDiffeomorph.symm.continuous
  have hl := hc.comp_continuous hmap
  have hf : IsLocallyConstant (fun z : CleanSphereArcs.SphereTwo =>
      nativeTubeOutwardCorrection oX Q S b (cellSphereDiffeomorph.symm z)) := by
    convert hl using 1
    funext z
    exact actual_native_correction_orientation_dictionary oX Q S b (cellSphereDiffeomorph.symm z)
  refine ⟨nativeTubeOutwardCorrection oX Q S b
      (cellSphereDiffeomorph.symm actualSourceSpherePoint),
    nativeTubeOutwardCorrection_unit oX Q S b
      (cellSphereDiffeomorph.symm actualSourceSpherePoint),?_⟩
  intro v
  have h := hf.apply_eq_of_preconnectedSpace (sourceSphere v) actualSourceSpherePoint
  change nativeTubeOutwardCorrection oX Q S b
    (cellSphereDiffeomorph.symm (cellSphereDiffeomorph v)) = _ at h
  simpa only [cellSphereDiffeomorph.symm_apply_apply] using h

#print axioms actual_native_fixed_normal_orientation
end Poincare4D.ActualNativeTubeRoleCoefficient
