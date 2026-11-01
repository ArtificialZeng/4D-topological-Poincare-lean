import ParallelCollapseCore
import OriginalBandParallelTarget
import OriginalSphereIdentificationConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalParallelCollapseHomotopy
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle WholeWhitneyCollar ActualMatchedWhitneyCollar
open OpenEqOnWhitneyCollar ActualEndpointIntersectionCoefficients
open ActualSphereCoorientationIndex CanonicalSphereArcNormal ActualEndpointWhitneyDeterminants
open ActualNativeOrientationNextSpec ActualOriginalSphereIdentification
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


open ActualWhitneyMeetingEndpointSignComparison ActualTransverseSphereCornerChart


open ActualOriginalNormalTubeCollapse


theorem originalBandParallelHomotopyTarget_holds : originalBandParallelHomotopyTarget := by
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold JFour ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
  let _T := bandBeltTube D₂ h₂ B t ht
  let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
  let S := bandAttachingTube D₃ h₃ B t ht
  let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
  let e := normalDiskOnePointSphere (handleRadius D₃) (beltNormalRadius_pos D₃)
  refine ⟨e,?_⟩
  intro v₀ v₁
  let f₀ := originalParallelBeltFamily D₂ h₂ B t ht v₀
  let f₁ := originalParallelBeltFamily D₂ h₂ B t ht v₁
  let k := originalAttachingFamily D₃ h₃ B t ht
  have hn : ∀ v : NormalBall (handleRadius D₂),
      nativeTubeSphere O _T v=originalParallelBeltFamily D₂ h₂ B t ht v := by
    intro v
    apply ContinuousMap.ext
    intro z
    rfl
  obtain ⟨_,_,H₀,hH₀,K₀,hK₀,hall⟩ := parallelCollapseHomotopyTarget_holds
    (FullLevel U g t) (handleRadius D₂) (handleRadius D₃) O _T Q S e v₀ v₁
  let H := H₀.cast (hn v₀) (hn v₁)
  let K := K₀.cast (congrArg (collapsedSphereMap Q S e) (hn v₀))
    (congrArg (collapsedSphereMap Q S e) (hn v₁))
  have hk : range k=range (bandAttachingSphere D₃ h₃ B t ht) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨cellBoundary3Sphere.symm z,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨cellBoundary3Sphere u,?_⟩
      change bandAttachingSphere D₃ h₃ B t ht (cellBoundary3Sphere.symm (cellBoundary3Sphere u))=_
      rw [cellBoundary3Sphere.symm_apply_apply]
  have hrange : range (sliceMap Q S z₃)=range k := by
    rw [metric_original_slice_range]
    have hz : normalSlice Q S z₃=bandAttachingSphere D₃ h₃ B t ht := by
      change tubeZeroSphere (beltNormalRadius_pos D₃) Q S=_
      exact bandAttachingTube_zero_section D₃ h₃ B t ht
    rw [hz]
    exact hk.symm
  refine ⟨H,?_,?_,K,?_,?_⟩
  · intro p
    change H₀ p=_
    rw [hH₀ p]
    exact congrArg (fun f : C(CleanSphereArcs.SphereTwo,FullLevel U g t)=>f p.2)
      (hn (normalInterpolate v₀ v₁ p.1))
  · intro p
    change H₀ p∈O
    rw [hH₀ p]
    exact (_T (normalInterpolate v₀ v₁ p.1,cellBoundary3Sphere.symm p.2)).property
  · intro p
    exact hK₀ p
  · intro u
    simpa only [hn (normalInterpolate v₀ v₁ u),hrange,K,ContinuousMap.Homotopy.cast_apply,k] using hall u z₃

end Poincare4D.ActualOriginalParallelCollapseHomotopy
#print axioms Poincare4D.ActualOriginalParallelCollapseHomotopy.originalBandParallelHomotopyTarget_holds
