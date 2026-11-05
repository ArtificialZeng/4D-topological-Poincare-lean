import NativeTubeRoleOrientationDictionary
import NativeTubeRoleSourceConnectedness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeWholeOrientation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ManifoldRelativeImmersion ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison
open ActualNativeOrientationNextSpec ActualNativeEndpointOrientation
open TransverseSphereIntersections ActualNativeTubeRoleCoefficient
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The genuine normal open ball is preconnected by actual ball convexity.
No ambient-level connectedness hypothesis is used. -/
theorem actual_normal_ball_preconnected (s : ℝ) : PreconnectedSpace (NormalBall s) := by
  apply Subtype.preconnectedSpace
  change IsPreconnected {z : NativeTwo | ‖z‖ < s}
  have he : Metric.ball (0 : NativeTwo) s = {z : NativeTwo | ‖z‖ < s} := by
    ext z
    simp only [Metric.mem_ball,dist_zero_right,mem_ofPred_eq]
  rw [←he]
  exact Metric.isPreconnected_ball

/-- The literal WHOLE normal-product source is preconnected, by a true
continuous surjection from the genuine normal ball times the actual source S². -/
theorem actual_normal_sphere_product_preconnected (s : ℝ) :
    PreconnectedSpace (NormalSphereProduct s) := by
  let : PreconnectedSpace (NormalBall s) := actual_normal_ball_preconnected s
  let : PreconnectedSpace CleanSphereArcs.SphereTwo := actual_source_sphere_preconnected
  let f : NormalBall s × CleanSphereArcs.SphereTwo → NormalSphereProduct s :=
    fun w => (w.1,cellSphereDiffeomorph.symm w.2)
  have hc : Continuous f :=
    continuous_fst.prodMk (cellSphereDiffeomorph.symm.continuous.comp continuous_snd)
  have hs : Surjective f := by
    intro w
    refine ⟨(w.1,sourceSphere w.2),?_⟩
    apply Prod.ext
    · rfl
    · exact cellSphereDiffeomorph.symm_apply_apply w.2
  exact hs.denseRange.preconnectedSpace hc

/-- ONE correction unit on the WHOLE actual normal-product source. It uses
only genuine smooth-orientation agreement and the actual pointwise dictionary,
never separate continuity of preferred-chart sign factors. -/
theorem nativeTubeOutwardOrientationTarget_holds : nativeTubeOutwardOrientationTarget := by
  intro X _ _ _ _ oX s hs Q S
  let : PreconnectedSpace (NormalSphereProduct s) := actual_normal_sphere_product_preconnected s
  let b₀ : NormalBall s := ⟨0,by simpa only [norm_zero] using hs⟩
  let v₀ : CellBoundary 3 := cellSphereDiffeomorph.symm actualSourceSpherePoint
  have hc := (actual_product_orientation_agreement_locallyConstant oX Q S).comp
    (fun p : Prop => if p then (1:ℤ) else -1)
  have hf : IsLocallyConstant (fun w : NormalSphereProduct s =>
      nativeTubeOutwardCorrection oX Q S w.1 w.2) := by
    convert hc using 1
    funext w
    exact actual_native_correction_orientation_dictionary oX Q S w.1 w.2
  refine ⟨nativeTubeOutwardCorrection oX Q S b₀ v₀,
    nativeTubeOutwardCorrection_unit oX Q S b₀ v₀,?_⟩
  intro b v
  exact hf.apply_eq_of_preconnectedSpace (b,v) (b₀,v₀)

#print axioms actual_normal_ball_preconnected
#print axioms actual_normal_sphere_product_preconnected
#print axioms nativeTubeOutwardOrientationTarget_holds
end Poincare4D.ActualNativeTubeWholeOrientation
