import OriginalBandFiniteChartMain
import OriginalBandOutwardCountTarget
import SphereOutwardConventionMain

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


open ActualSphereHomologyOutwardComparison
/-- Real outward-normal local signs and their complete sum for SAME original band data. -/
theorem originalBandOutwardCountTarget_holds : originalBandOutwardCountTarget := by
  obtain ⟨_houtclass,κ,hκ,hκall⟩ := sphereOutwardConventionTarget_holds
  refine ⟨κ,hκ,?_⟩
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
  let T := bandBeltTube D₂ h₂ B t ht
  let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
  let S := bandAttachingTube D₃ h₃ B t ht
  let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
  obtain ⟨e,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount,hloc⟩ :=
    originalBandFiniteChartTarget_holds P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  let d := actualFiniteSphereChart e z₃
  have hdy : e (z₃ : OnePoint (NormalBall (handleRadius D₃)))∈d.source := by
    rw [actualFiniteSphereChart_source]; exact ⟨z₃,rfl⟩
  let δ := sphereChartFactor d (e (z₃ : OnePoint (NormalBall (handleRadius D₃)))) hdy
  let μ := κ*δ
  have hδ : δ=1 ∨ δ= -1 := sphereChartFactor_unit d _ hdy
  have hμ : μ=1 ∨ μ= -1 := by
    rcases hκ with hκ|hκ <;> rcases hδ with hδ|hδ <;> norm_num [μ,hκ,hδ]
  let f := originalParallelBeltFamily D₂ h₂ B t ht v
  have hnorm (p : {z : CleanSphereArcs.SphereTwo | f z∈Set.range (sliceMap Q S z₃)}) :
      actualTubeSourceIndex Q S e f z₃ hsrc p=μ * outwardNormalIndex Q S f z₃ p.val := by
    obtain ⟨_hi,_hd,_hinv,_hdet,_hdegree,hsign⟩ := hloc p
    rw [hsign,hκall p.val p.val (mem_chart_source ActualSphereChartLocalIndex.E p.val)]
    dsimp only [μ,δ,outwardNormalIndex]
    ring
  have hglobal : ActualOriginalHomologicalIncidence.tubeIncidenceDegree Q S e f=
      μ * ∑ᶠ p : {z : CleanSphereArcs.SphereTwo | f z∈Set.range (sliceMap Q S z₃)},
        outwardNormalIndex Q S f z₃ p.val := by
    let _ := hsrc.fintype
    rw [hcount,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _=>hnorm p)
  refine ⟨e,hμ,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount,hglobal,?_⟩
  intro p
  obtain ⟨hi,hd,hinv,hdet,hdegree,hsign⟩ := hloc p
  exact ⟨hi,hd,hinv,hdet,hdegree,hsign,hnorm p⟩

/-- Entire old original finite-chart target is preserved, not only a selected local identity. -/
theorem originalBandOutwardCount_forget (h : originalBandOutwardCountTarget) :
    originalBandFiniteChartTarget := by
  obtain ⟨_κ,_hκ,H⟩ := h
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  obtain ⟨e,_hμ,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount,_hglobal,hloc⟩ :=
    H P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  refine ⟨e,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount,?_⟩
  intro p
  obtain ⟨hi,hd,hinv,hdet,hdegree,hsign,_hnorm⟩ := hloc p
  exact ⟨hi,hd,hinv,hdet,hdegree,hsign⟩

end Poincare4D.ActualOriginalSphereIdentification
#print axioms Poincare4D.ActualOriginalSphereIdentification.originalBandOutwardCountTarget_holds
#print axioms Poincare4D.ActualOriginalSphereIdentification.originalBandOutwardCount_forget
