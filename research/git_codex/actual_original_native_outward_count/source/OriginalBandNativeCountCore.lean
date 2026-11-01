import OriginalBandNativeCountTarget
import NativeOutwardIndex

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
open ActualOriginalNativeOutwardCount
/-- Actual SAME original witnesses, entire old fields and COMPLETE hit set retained. -/
theorem originalBandNativeCountTarget_holds : originalBandNativeCountTarget := by
  obtain ⟨κ,hκ,H⟩ := originalBandOutwardCountTarget_holds
  refine ⟨κ,hκ,?_⟩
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
  obtain ⟨e,hμ,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount,hglobal,hloc⟩ :=
    H P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  let d := actualFiniteSphereChart e z₃
  let μ := κ * sphereChartFactor d (e (z₃ : OnePoint (NormalBall (handleRadius D₃))))
    (by rw [actualFiniteSphereChart_source]; exact ⟨z₃,rfl⟩)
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
  have hpoint (p : {z : CleanSphereArcs.SphereTwo | f z∈Set.range (sliceMap Q S z₃)})
      (γ : ℝ → CellBoundary 3) (s : ℝ)
      (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) ∞ γ)
      (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γ s))
      (heq : sourceSphere (γ s)=p.val) :
      outwardNormalIndex Q S f z₃ p.val=actualCoorientedArcIndex O T Q S v γ s := by
    have hxQ : f p.val∈Q := by
      obtain ⟨z,hz⟩ := p.property
      rw [←hz]
      change ((S (z₃,cellSphereDiffeomorph.symm z)) : FullLevel U g t)∈Q
      exact (S (z₃,cellSphereDiffeomorph.symm z)).property
    have hmem : normalSlice O T v (γ s)∈Q := by
      rw [←sliceMap_source O T v (γ s),heq,←hfmetric]
      exact hxQ
    have h := nativeOutwardIndexTarget_holds (FullLevel U g t)
      (handleRadius D₂) (handleRadius D₃) O T Q S v z₃ γ s hγ hr hmem
    rw [←hfmetric,heq] at h
    exact h
  refine ⟨e,hμ,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount,hglobal,?_,?_⟩
  · intro Γ τ hΓ hreg hsource
    calc
      ActualOriginalHomologicalIncidence.tubeIncidenceDegree Q S e f=
          μ * ∑ᶠ p : {z : CleanSphereArcs.SphereTwo | f z∈Set.range (sliceMap Q S z₃)},
            outwardNormalIndex Q S f z₃ p.val := hglobal
      _=μ * ∑ᶠ p : {z : CleanSphereArcs.SphereTwo | f z∈Set.range (sliceMap Q S z₃)},
          actualCoorientedArcIndex O T Q S v (Γ p) (τ p) := by
        apply congrArg (fun n : ℤ=>μ*n)
        let _ := hsrc.fintype
        rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
        exact Finset.sum_congr rfl (fun p _=>hpoint p (Γ p) (τ p) (hΓ p) (hreg p) (hsource p))
  · intro p
    obtain ⟨hi,hd,hinv,hdet,hdegree,hsign,hnorm⟩ := hloc p
    refine ⟨hi,hd,hinv,hdet,hdegree,hsign,hnorm,?_⟩
    intro γ s hγ hr heq
    exact hnorm.trans (congrArg (fun n : ℤ=>μ*n) (hpoint p γ s hγ hr heq))

/-- The ENTIRE previous raw, not selected old fields, is retained. -/
theorem originalBandNativeCount_forget (h : originalBandNativeCountTarget) :
    originalBandOutwardCountTarget := by
  obtain ⟨κ,hκ,H⟩ := h
  refine ⟨κ,hκ,?_⟩
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  obtain ⟨e,hμ,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount,hglobal,_hnative,hloc⟩ :=
    H P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  refine ⟨e,hμ,v,hv,hf,hk,hdf,hdk,hidx,htr,hfin,hsrc,hcount,hglobal,?_⟩
  intro p
  obtain ⟨hi,hd,hinv,hdet,hdegree,hsign,hnorm,_hmark⟩ := hloc p
  exact ⟨hi,hd,hinv,hdet,hdegree,hsign,hnorm⟩

end Poincare4D.ActualOriginalSphereIdentification
