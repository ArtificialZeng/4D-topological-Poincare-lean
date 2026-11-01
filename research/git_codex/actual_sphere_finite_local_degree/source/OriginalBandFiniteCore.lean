import OriginalTubeLocalMain
import OriginalBandFiniteTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalSphereIdentification
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open CleanSphereArcs ActualSphereCoorientationIndex CanonicalSphereArcNormal
open ActualEndpointIntersectionCoefficients ActualTransverseSphereCornerChart
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace



open ActualOriginalNormalTubeCollapse ActualWhitneyMeetingEndpointSignComparison
open ActualSphereFiniteLocalDegree ManifoldRelativeImmersion

/-- Internally derive the full metric-source hit set from the SAME finite native pairs.
All original witnesses, full maps, derivatives, markings and transversality fields are retained. -/
theorem originalSphereFiniteCountTarget_holds : originalSphereFiniteCountTarget := by
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
  let S := bandAttachingTube D₃ h₃ B t ht
  let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
  let e := normalDiskOnePointSphere (handleRadius D₃) (beltNormalRadius_pos D₃)
  obtain ⟨v,hv,hf,hk,hdf,hdk,hidx,htr,hfin⟩ :=
    originalSphereIdentificationTarget_holds P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  refine ⟨e,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,?_⟩
  let f := originalParallelBeltFamily D₂ h₂ B t ht v
  have hrange : range (sliceMap Q S z₃)=range (bandAttachingSphere D₃ h₃ B t ht) := by
    rw [metric_original_slice_range]
    exact congrArg Set.range (bandAttachingTube_zero_section D₃ h₃ B t ht)
  have hsrc : {z : CleanSphereArcs.SphereTwo | f z∈range (sliceMap Q S z₃)}.Finite := by
    apply (hfin.image (fun q : CellBoundary 3×CellBoundary 3=>cellBoundary3Sphere q.1)).subset
    intro z hz
    change f z∈range (sliceMap Q S z₃) at hz
    rw [hrange] at hz
    obtain ⟨w,hw⟩ := hz
    refine ⟨(cellBoundary3Sphere.symm z,w),?_,cellBoundary3Sphere.apply_symm_apply z⟩
    change actualBandParallelBeltSphere D₂ h₂ B t ht v (cellBoundary3Sphere.symm z)=
      bandAttachingSphere D₃ h₃ B t ht w
    exact hw.symm
  exact ⟨hsrc,(originalTubeFiniteLocalDegreeTarget_holds (FullLevel U g t)
    (handleRadius D₃) Q S e f z₃ hsrc).2⟩

/-- Explicit full forget map: none of the old original identification fields was weakened. -/
theorem originalSphereFiniteCount_forget (h : originalSphereFiniteCountTarget) :
    originalSphereIdentificationTarget := by
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  obtain ⟨e,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hcount⟩ :=
    h P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  exact ⟨v,hv,hf,hk,hdf,hdk,hidx,htr,hfin⟩

end Poincare4D.ActualOriginalSphereIdentification
#print axioms Poincare4D.ActualOriginalSphereIdentification.originalSphereFiniteCountTarget_holds
#print axioms Poincare4D.ActualOriginalSphereIdentification.originalSphereFiniteCount_forget
