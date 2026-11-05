import OriginalNativeReadZeroSource
import OriginalOrientationReuseOriginal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalNativeReadZero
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
open ActualAdjacentRadialReadClass ActualNativeTubeRoleReadZero ActualRadialNativeSourceIdentity
open OriginalCountableMorseDecomposition CountableMorseSupplier
open ActualOriginalNormalTubeCollapse ActualOriginalHomologicalIncidence ManifoldRelativeImmersion
open FramedSphereTransport
open ActualRegularLevelOrientation ActualNativeTubeIntegralDegree
open ActualWhitneyMeetingEndpointSignComparison NormalTubeParallelTransversality
open DifferentialGeometry.LocalDegree
open ActualSmallNativeBeltBandShell ActualOriginalParallelCollapseHomotopy ActualModelZeroCocoreAxis

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Actual geometric zero dictionary from the retained SAME-stage producer.
The original caller below internally supplies this producer and P connectivity. -/
theorem nativeOriginalReadZero_of_sameStage [SimplyConnectedSpace P]
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀q : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤q})
    (W : StageWitness F c₂ η hg)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk₂ : F.interior.k p₂.val=2)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk₃ : F.interior.k p₃.val=3)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c₂+W.A.b/4∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (R₂ : C(upperCarrier F W.A,OnePoint OpenCore))
    (Rt : C(FullLevel U g t,OnePoint OpenCore))
    (hradial : sameStageRadialBandReadProperty F c₂ η hg W p₂ hk₂ R₂ lo hi Rband hα B t ht Rt)
    (hOld₂ : g p₂.val.val+(handleRadius (indexTwoChart (F.interior.D p₂.val) hk₂))^2/2∈Icc lo hi)
    (hOld₃ : g p₃.val.val-handleHeight (indexThreeChart (F.interior.D p₃.val) hk₃)∈Icc lo hi) :
    nativeOriginalReadZeroProperty F c₂ c₃ hg p₂ hk₂ p₃ hk₃ lo hi Rband hOld₂ hOld₃
      (c₂+W.A.b/4) hα B t ht Rt := by
  let α:=c₂+W.A.b/4
  let D₂:=indexTwoChart (F.interior.D p₂.val) hk₂
  let D₃:=indexThreeChart (F.interior.D p₃.val) hk₃
  obtain ⟨T,hdata,hsource,hrI,hrB,hrT,L,hL,hLi,Rrad,hRrad,hRradL,V,Vr,e,er,hV,
    hepoint,heread,hVimage,hVr,hmap,herchoice,herradial,hread,hfibre,hclosed,d,
    hd,hpos,hinv1,hinv2,hcollapse,hclassα,hclassworking⟩:=hradial
  let _:=actualFullLevelSmoothChartedSpace U g hg α hrI hrB hrT
  let _:=bandLevelChartedSpace Rband hg (g p₂.val.val+(handleRadius D₂)^2/2) hOld₂
  let _:=bandLevelChartedSpace Rband hg (g p₃.val.val-handleHeight D₃) hOld₃
  let _:=bandLevelChartedSpace Rband hg t ht
  let _ : IsManifold JFour ∞ (FullLevel U g α) := actualFullLevel_isManifold U g hg α hrI hrB hrT
  obtain ⟨oα⟩:=exists_actual_full_level_orientation_of_simply_connected U g hg hsub α hrI hrB hrT
  let Q₃:=transportedTubeOpen (B.maps _ hOld₃ α hα) (attachingTubeOpen U g D₃)
  let d₃:=bandAttachingTube D₃ hOld₃ B α hα
  let e₃:=normalDiskOnePointSphere (handleRadius D₃) (beltNormalRadius_pos D₃)
  let z₁ : NormalBall 1:=⟨0,by norm_num⟩
  let z₃ : NormalBall (handleRadius D₃):=⟨0,by simpa using beltNormalRadius_pos D₃⟩
  let f₃t:=originalAttachingFamily D₃ hOld₃ B t ht
  let f₃α:=originalAttachingFamily D₃ hOld₃ B α hα
  let back : C(FullLevel U g t,FullLevel U g α):=
    ⟨(B.maps α hα t ht).symm,(B.maps α hα t ht).symm.continuous⟩
  have hback : back.comp f₃t=sliceMap Q₃ d₃ z₃ := by
    apply ContinuousMap.ext
    intro z
    calc
      back (f₃t z)=f₃α z := actual_native_three_inverse_source_identity P U g hg lo hi
        (g p₃.val.val) Rband D₃ hOld₃ B α hα t ht z
      _=sliceMap Q₃ d₃ z₃ z := (actual_native_three_zero_slice hg lo hi
        (g p₃.val.val) Rband D₃ hOld₃ B α hα z).symm
  have hreadmap : tubeReadToTarget Vr d normalCoreIdentity.onePointCongr (sliceMap Q₃ d₃ z₃)=
      (radialCollapseRead Vr d).comp (back.comp f₃t) := by
    rw [hback]
    rfl
  have hclass : integralSingularHomologyMap 2
      (tubeReadToTarget Vr d normalCoreIdentity.onePointCongr (sliceMap Q₃ d₃ z₃))
        integralCanonicalSphereClass=
      integralSingularHomologyMap 2 (Rt.comp f₃t) integralCanonicalSphereClass := by
    rw [hreadmap]
    exact LinearMap.congr_fun (hclassworking CoreSphere f₃t 2) integralCanonicalSphereClass
  obtain ⟨eT,heT,unit,hunit,hrole,hzero⟩:=actual_native_tube_role_read_zero
    (FullLevel U g α) oα 1 (handleRadius D₃) (by norm_num) (beltNormalRadius_pos D₃)
      Vr d Q₃ d₃ e₃
  have hzeroRead:=hzero (OnePoint OpenCore) normalCoreIdentity.onePointCongr z₁ z₃
  obtain ⟨Y,hrsmall,hradius,hY,hYinterior,hYvalue,hYlevels,small,old,hsmall,hYzero,
    hold,hYone,fSmall,fOld,hfSmall,hfOld,hfCount,K,hK,hKlevel,hKmap,hKends⟩:=
    actual_small_native_belt_band_shell P U g f₀ f₁ u v N F c₂ W.ρ W.A hg p₂ hk₂
      lo hi Rband hα hOld₂ B α hα
  have hSliceSmall : sliceMap Vr d z₁=small := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    have hparam : radialProductSource (z₁,cellSphereDiffeomorph.symm z)=
        (zeroOpenCore,z) := by
      apply Prod.ext
      · apply Subtype.ext
        rfl
      · change cellBoundary3Sphere (cellSphereDiffeomorph.symm z)=z
        rw [actual_metric_sphere_inverse_same_original,Homeomorph.apply_symm_apply]
    calc
      ((sliceMap Vr d z₁ z):FullLevel U g α).val=
        ((d (z₁,cellSphereDiffeomorph.symm z)).val).val := rfl
      _=((er (radialProductSource (z₁,cellSphereDiffeomorph.symm z))).val).val :=
        congrArg (fun q:Vr=>q.val.val) (hd (z₁,cellSphereDiffeomorph.symm z))
      _=radialOutgoingPoint F W.A p₂ hk₂ (zeroOpenCore,z) := by
        rw [hparam]
        exact herradial (zeroOpenCore,z)
      _=(F.interior.D p₂.val).χ (recombine (F.interior.hk p₂.val) 0
          (Real.sqrt (2*(W.A.qI p₂).ε) • positiveDirection F p₂ hk₂ z)) :=
        actual_radial_zero_source_identity P U g f₀ f₁ u v c₂ W.ρ N F W.A p₂ hk₂ z
      _=(small z).val := (hsmall z).symm
  have hfSmallId : fSmall=small := by
    apply ContinuousMap.ext
    intro z
    exact (hfSmall z).trans (B.self α hα (small z))
  let O₂:=transportedTubeOpen (B.maps _ hOld₂ α hα) (beltTubeOpen U g D₂)
  let d₂:=bandBeltTube D₂ hOld₂ B α hα
  let z₂ : NormalBall (handleRadius D₂):=⟨0,by simpa using beltNormalRadius_pos D₂⟩
  have hNative (ν : NormalBall (handleRadius D₂)) : nativeTubeSphere O₂ d₂ ν=
      originalParallelBeltFamily D₂ hOld₂ B α hα ν := by
    apply ContinuousMap.ext
    intro z
    change normalSlice O₂ d₂ ν (cellBoundary3Sphere.symm z)=_
    exact ((original_selected_family_sheet_identities D₂ hOld₂ D₃ hOld₃ B α hα ν).1 z).symm
  have hDegreeSmallOld : tubeIncidenceDegree Q₃ d₃ e₃ (sliceMap Vr d z₁)=
      tubeIncidenceDegree Q₃ d₃ e₃ (originalParallelBeltFamily D₂ hOld₂ B α hα z₂) := by
    have hk:=euclideanSphereDegree_eq_of_homotopy (collapseHomotopy Q₃ d₃ e₃ K)
    change tubeIncidenceDegree Q₃ d₃ e₃ fSmall=tubeIncidenceDegree Q₃ d₃ e₃ fOld at hk
    have hfold : fOld=originalParallelBeltFamily D₂ hOld₂ B α hα z₂ := by
      apply ContinuousMap.ext
      exact hfCount
    rw [hfSmallId,←hSliceSmall,hfold] at hk
    exact hk
  dsimp only [nativeOriginalReadZeroProperty]
  intro ν
  have hparallel := tube_incidence_parallel Q₃ d₃ e₃ O₂ d₂ z₂ ν
  rw [hNative z₂,hNative ν] at hparallel
  have hdeg:=hDegreeSmallOld.trans hparallel
  change integralSingularHomologyMap 2 (Rt.comp f₃t) integralCanonicalSphereClass=0 ↔ _
  rw [←hclass]
  exact hzeroRead.trans (by rw [hdeg])

/-- SAME original realization supplies P connectivity and orientation internally;
all old original data remain before appending the actual native-count dictionary. -/
theorem originalNativeReadZeroTarget_holds : originalNativeReadZeroTarget := by
  intro P _ _ _ _ U R u v N F₀ hends
  dsimp only
  intro i j hadj p₂ hk₂ p₃ hk₃
  let _ : SimplyConnectedSpace P:=original_puncture_simply_connected U R
  let F:=refinedJointFamily R.data F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hcα,hασ₂,hσ₂t,htσ₃,hσ₃β,hβc,hα,hσ₂,hσ₃,ht,hαt,htcut,
    htdeep,hα',hβ,hαβ,R₂,hchoice,Sret,readβ,hfacts,hOld₃,ht',Rt,hrestrict,hinverse,
    hforward,hworking,hradial⟩:=actual_original_adjacent_radial_native_read P U
      R.function R.bottom_function R.top_function R.data R.data.smooth u v N F₀ hends
        i j hadj p₂ hk₂ p₃ hk₃
  let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  have hnew:=nativeOriginalReadZero_of_sameStage F c₂ c₃ η R.data.smooth R.data.sublevels
    W₂ p₂ hk₂ p₃ hk₃ α β Rband hα' B t ht' R₂ Rt hradial hσ₂ hOld₃
  change originalNativeReadZeroStageProperty F c₂ c₃ η R.data.smooth p₂ hk₂ p₃ hk₃
  exact ⟨W₂,W₃,Rband,B,hcα,hασ₂,hσ₂t,htσ₃,hσ₃β,hβc,hα,hσ₂,hσ₃,ht,hαt,htcut,
    htdeep,hα',hβ,hαβ,R₂,hchoice,Sret,readβ,hfacts,hOld₃,ht',Rt,hrestrict,hinverse,
    hforward,hworking,hradial,hσ₂,hnew⟩

#print axioms nativeOriginalReadZero_of_sameStage
#print axioms originalNativeReadZeroTarget_holds
end Poincare4D.ActualOriginalNativeReadZero
