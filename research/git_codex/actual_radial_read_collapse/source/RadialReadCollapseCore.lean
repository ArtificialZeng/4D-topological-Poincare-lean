import RadialReadCollapseTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRadialReadCollapse

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison
open ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualRetainedCocoreFinishHomotopy ActualSmallNativeBeltBandShell ActualModelZeroCocoreAxis
open NormalTubeParallelTransversality FramedSphereTransport ActualOriginalParallelCollapseHomotopy
open ActualOriginalSameBandSmallNativeBelt ActualSuspensionChoiceIsotopy
open ActualTubeCorrection RelativeMarkedTrace ActualFreeFaceLevelIsotopy
open ActualFixedRoundingRadialComparison
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open ActualRadialReadNormalProduct ActualFinalLevelChoiceHomology ActualOriginalNormalTubeCollapse
open ManifoldRelativeImmersion


/-- The complete read, not only its fibre, is the literal geometric collapse. -/
theorem normalReadCollapseTarget_holds : normalReadCollapseTarget := by
  intro X _ _ _ V d R hfinite hvalues
  ext x
  change R x=normalCoreIdentity.onePointCongr (normalTubeCollapse V d x)
  by_cases hx : x∈V
  · obtain ⟨w,hw⟩:=d.surjective ⟨x,hx⟩
    have hp : (d w).val=x := congrArg Subtype.val hw
    rw [←hp,hvalues,normalTubeCollapse_apply]
    rfl
  · have hr : R x=OnePoint.infty := by
      by_contra h
      apply hx
      change x∈(V:Set X)
      rw [hfinite]
      exact h
    rw [hr,(normalTubeCollapse_infty_iff V d x).2 hx]
    rfl

/-- SAME complete radial witnesses, actual normal collapse and unchanged
source/read class supplied without any wanted class/degree hypothesis. -/
theorem radialReadCollapseTarget_holds : radialReadCollapseTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ρ N F A hg S T a htrace p h₂ hdata hsource R hR hrI hrB hrT
  let _:=actualFullLevelSmoothChartedSpace U g hg (c+A.b/4) hrI hrB hrT
  obtain ⟨L,hL,hLi,Rrad,hRrad,hRradL,V,Vr,e,er,hV,hepoint,heread,hVimage,hVr,
    hmap,herchoice,herradial,hread,hfibre,hclosed,d,hd,hpos,hinv1,hinv2⟩:=
    actual_radial_read_normal_product P U g f₀ f₁ u v c ρ N F A hg S T a htrace p h₂
      hdata hsource R hR hrI hrB hrT
  have hvalues (w : NormalSphereProduct 1) :
      Rrad (d w).val=(normalCoreIdentity w.1:OnePoint OpenCore) := by
    rw [hd]
    exact hread (radialProductSource w)
  have hcollapse : Rrad=radialCollapseRead Vr d :=
    normalReadCollapseTarget_holds _ Vr d Rrad hVr hvalues
  refine ⟨L,hL,hLi,Rrad,hRrad,hRradL,V,Vr,e,er,hV,hepoint,heread,hVimage,hVr,
    hmap,herchoice,herradial,hread,hfibre,hclosed,d,hd,hpos,hinv1,hinv2,hcollapse,?_⟩
  obtain ⟨Lf,hLf,_,_,_,_,K,_,Ki,_,_,_,hclass⟩:=
    actual_normalized_level_choice_homology P U g f₀ f₁ u v c ρ N F A S T
  have hLeq : L=Lf 0 := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    exact (hL x).trans (hLf 0 x).symm
  have hRmap : Rrad=(R.comp (upperLevelInclusion F A)).comp
      (⟨L.symm,L.symm.continuous⟩ : C(FullLevel U g (c+A.b/4),FullLevel U g (c+A.b/4))) := by
    ext y
    exact hRrad y
  intro X _ f n
  rw [←hcollapse,hRmap,hLeq]
  exact hclass X (OnePoint OpenCore) (R.comp (upperLevelInclusion F A)) f n

#print axioms normalReadCollapseTarget_holds
#print axioms radialReadCollapseTarget_holds
end Poincare4D.ActualRadialReadCollapse
