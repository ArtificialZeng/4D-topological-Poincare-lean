import AdjacentRadialReadClassTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAdjacentRadialReadClass
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualRetainedCocoreFinishHomotopy ActualOriginalSameBandSmallNativeBelt
open CountableMorseSupplier RegularMorseSphereLevels RegularChartFamilyRefinement
open FiniteCommonCriticalAttachments ActualRefinedAdjacentCountBand
open ActualNativeStageInclusionPi1
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open ActualOriginalAdjacentStageRead ActualRadialReadCollapse ActualRadialReadNormalProduct ActualFixedRoundingRadialComparison
open ActualSuspensionChoiceIsotopy DifferentialGeometry.Topology.Morse.CellAttachment

/-- Build a radial T on the actual fixed stage; keep the same R and transport
and identify all working-source classes via the real inverse-B read square. -/
theorem sameStageRadialBandReadTarget_holds : sameStageRadialBandReadTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c η hg hsub W p hk R₂ hR lo hi Rband hα B t ht Rt
  dsimp only
  intro hpoint
  rcases W.facts with ⟨hρ,hρη,hE,hevalue,hefix,heifix,heends,heiends,hdeep,
    ha,halower,halowerdeep,hacell,haends,hreg,hcommon,hnorm,htrace,
    hcanonical,hreads,hretained,hsameband,hthree,hnative⟩
  obtain ⟨T,hdata,hsource⟩:=fixedRoundingRadialSourceProperty_holds F W.A hg hsub
    W.S W.E hE W.e hevalue W.a ha p hk
  obtain ⟨hI,hB,hT⟩:=ActualSuspensionFinalRegularity.actual_normalized_final_regularity
    P U g f₀ f₁ u v c W.ρ N F W.A W.S hg
  let hrI : ∀y : FullLevel U g (c+W.A.b/4),nativeModel.IsInteriorPoint y.val →
      ¬IsCriticalPointAt nativeModel g y.val := fun y _=>hI y.val y.property
  let _:=actualFullLevelSmoothChartedSpace U g hg (c+W.A.b/4) hrI hB hT
  let _:=bandLevelChartedSpace Rband hg t ht
  obtain ⟨L,hL,hLi,Rrad,hRrad,hRradL,V,Vr,e,er,hV,hepoint,heread,hVimage,hVr,
    hmap,herchoice,herradial,hread,hfibre,hclosed,d,hd,hpos,hinv1,hinv2,hcollapse,hclass⟩:=
    actual_radial_read_collapse P U g f₀ f₁ u v c W.ρ N F W.A hg W.S T W.a htrace p hk
      hdata hsource R₂ hR.1 hrI hB hT
  refine ⟨T,hdata,hsource,hrI,hB,hT,L,hL,hLi,Rrad,hRrad,hRradL,V,Vr,e,er,hV,
    hepoint,heread,hVimage,hVr,hmap,herchoice,herradial,hread,hfibre,hclosed,d,
    hd,hpos,hinv1,hinv2,hcollapse,hclass,?_⟩
  intro X _ f n
  let back : C(FullLevel U g t,FullLevel U g (c+W.A.b/4)) :=
    ⟨(B.maps (c+W.A.b/4) hα t ht).symm,(B.maps (c+W.A.b/4) hα t ht).symm.continuous⟩
  have hreadmap : (R₂.comp (upperLevelInclusion F W.A)).comp (back.comp f)=Rt.comp f := by
    apply ContinuousMap.ext
    intro x
    exact (hpoint (f x)).symm
  calc
    integralSingularHomologyMap n ((radialCollapseRead Vr d).comp (back.comp f))=
      integralSingularHomologyMap n ((R₂.comp (upperLevelInclusion F W.A)).comp (back.comp f)) :=
        hclass X (back.comp f) n
    _=integralSingularHomologyMap n (Rt.comp f) :=
      congrArg (integralSingularHomologyMap n) hreadmap

/-- BOTH actual old stages, SAME chosen read and full native3 K/hK/n/LES
remain; only the new same-W2 radial working-read statement is appended. -/
theorem originalAdjacentRadialNativeReadTarget_holds : originalAdjacentRadialNativeReadTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj p₂ hk₂ p₃ hk₃
  let F:=refinedJointFamily A₀ F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hcα,hασ₂,hσ₂t,htσ₃,hσ₃β,hβc,hα,hσ₂,hσ₃,ht,hαt,htcut,
    htdeep,hα',hβ,hαβ,R₂,hchoice,Sret,readβ,hfacts,hOld₃,ht',Rt,hrestrict,hinverse,
    hforward,hworking⟩:=
      actual_original_adjacent_stage_class_read P U g f₀ f₁ A₀ hg u v N F₀ hends
        i j hadj p₂ hk₂ p₃ hk₃
  let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  have hnew:=sameStageRadialBandReadTarget_holds P U g f₀ f₁ u v N F c₂ η hg A₀.sublevels
    W₂ p₂ hk₂ R₂ hchoice α β Rband hα' B t ht' Rt hinverse
  change adjacentRadialNativeReadProperty F c₂ c₃ η hg p₂ hk₂ p₃ hk₃
  exact ⟨W₂,W₃,Rband,B,hcα,hασ₂,hσ₂t,htσ₃,hσ₃β,hβc,hα,hσ₂,hσ₃,ht,hαt,htcut,
    htdeep,hα',hβ,hαβ,R₂,hchoice,Sret,readβ,hfacts,hOld₃,ht',Rt,hrestrict,hinverse,
    hforward,hworking,hnew⟩

#print axioms sameStageRadialBandReadTarget_holds
#print axioms originalAdjacentRadialNativeReadTarget_holds
end Poincare4D.ActualAdjacentRadialReadClass
