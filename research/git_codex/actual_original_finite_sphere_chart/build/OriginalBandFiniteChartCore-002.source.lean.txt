import OriginalBandFiniteCore
import OriginalBandFiniteChartTarget
import OriginalFiniteTargetChartCore
import OriginalNormalTransverseRegular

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



open ActualOriginalFiniteSphereChart ActualSphereChartLocalIndex ActualSphereFiniteLocalDegree
open ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.LocalDegree
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Both canonical equal-set source identifications keep the SAME underlying vector. -/
theorem original_source_sphere_eq (u : CellBoundary 3) :
    sourceSphere u=cellBoundary3Sphere u := by
  apply Subtype.ext
  exact sourceSphere_val u

/-- Actual original hit regularity and the TRUE local-index formula, with all old fields retained. -/
theorem originalBandFiniteChartTarget_holds : originalBandFiniteChartTarget := by
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
  let T := bandBeltTube D₂ h₂ B t ht
  let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
  let S := bandAttachingTube D₃ h₃ B t ht
  let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
  obtain ⟨e,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount⟩ :=
    originalSphereFiniteCountTarget_holds P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  refine ⟨e,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount,?_⟩
  let f := originalParallelBeltFamily D₂ h₂ B t ht v
  have hfmetric : f=sliceMap O T v := by
    apply ContinuousMap.ext
    intro z
    let u := cellSphereDiffeomorph.symm z
    have hu : sourceSphere u=z := cellSphereDiffeomorph.apply_symm_apply z
    calc
      f z=normalSlice O T v (cellBoundary3Sphere.symm z) := hf z
      _=normalSlice O T v u := congrArg (normalSlice O T v)
        (by rw [←hu,original_source_sphere_eq,cellBoundary3Sphere.symm_apply_apply])
      _=sliceMap O T v z := (sliceMap_source O T v u).symm.trans
        (congrArg (fun x=>sliceMap O T v x) hu)
  have hfirst : actualBandParallelBeltSphere D₂ h₂ B t ht v=normalSlice O T v :=
    (original_selected_native_maps D₂ h₂ D₃ h₃ B t ht v).1
  have hsecond : normalSlice Q S z₃=bandAttachingSphere D₃ h₃ B t ht :=
    bandAttachingTube_zero_section D₃ h₃ B t ht
  intro p
  let c := chartAt ActualSphereChartLocalIndex.E p.val
  obtain ⟨hi,hdegree,hsign⟩ :=
    (originalFiniteTargetChart_canonical (FullLevel U g t) (handleRadius D₃) Q S e z₃).2.2.2
      f z₃ hsrc p c (mem_chart_source ActualSphereChartLocalIndex.E p.val)
  let u := cellSphereDiffeomorph.symm p.val
  have hu : sourceSphere u=p.val := cellSphereDiffeomorph.apply_symm_apply p.val
  obtain ⟨z,hz⟩ := p.property
  let w := cellSphereDiffeomorph.symm z
  have hw : sourceSphere w=z := cellSphereDiffeomorph.apply_symm_apply z
  have hm : normalSlice O T v u=normalSlice Q S z₃ w := by
    calc
      _=sliceMap O T v (sourceSphere u) := (sliceMap_source O T v u).symm
      _=f p.val := (congrArg (fun x=>sliceMap O T v x) hu).trans (congrArg (fun m : C(CleanSphereArcs.SphereTwo,FullLevel U g t)=>m p.val) hfmetric).symm
      _=sliceMap Q S z₃ z := hz.symm
      _=normalSlice Q S z₃ w := (congrArg (fun x=>sliceMap Q S z₃ x) hw.symm).trans
        (sliceMap_source Q S z₃ w)
  have hmold : actualBandParallelBeltSphere D₂ h₂ B t ht v u=
      bandAttachingSphere D₃ h₃ B t ht w := by
    rw [hfirst,←hsecond]
    exact hm
  have htrans : MeetTransverseAt (normalSlice O T v) (normalSlice Q S z₃) u w hm := by
    have h := htr u w hmold
    simpa only [hfirst,←hsecond] using h
  have hregular := originalTransverseNormalTarget_holds (FullLevel U g t)
    (handleRadius D₂) (handleRadius D₃) O T Q S v z₃ u w hm htrans
  dsimp only at hregular
  rw [hu,←hfmetric] at hregular
  exact ⟨hi,hregular.1,hregular.2.1,hregular.2.2,hdegree,
    hsign hregular.1 hregular.2.2⟩

/-- Full old finite-count target is retained, including all original fields and complete finiteness. -/
theorem originalBandFiniteChart_forget (h : originalBandFiniteChartTarget) :
    originalSphereFiniteCountTarget := by
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  obtain ⟨e,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount,hlocal⟩ :=
    h P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  exact ⟨e,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount⟩

end Poincare4D.ActualOriginalSphereIdentification
#print axioms Poincare4D.ActualOriginalSphereIdentification.originalBandFiniteChartTarget_holds
#print axioms Poincare4D.ActualOriginalSphereIdentification.originalBandFiniteChart_forget
