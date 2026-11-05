import OriginalSignedPhysicalTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalSignedMatrix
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

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}


open ActualOriginalAdjacentStageRead

open ActualUniformAdjacentStageWitnesses

open ActualAdjacentRadialReadClass
open ActualUniformNativeThreeRead ActualChosenColevelCoordinates ActualColevelTwoBasis
open ActualAllStrataLocalTwoPair

open ActualUniformChosenColevelCoordinates ActualAdjacentColevelBoundary ActualColevelThreeBasis
variable {c ρ c₂ ρ₂ : ℝ}

open ActualOriginalColevelBoundaryMatrix ActualOriginalNativeReadZero
open OriginalCountableMorseDecomposition ActualOriginalNormalTubeCollapse
open ActualOriginalHomologicalIncidence ManifoldRelativeImmersion NormalTubeParallelTransversality FramedSphereTransport

open ActualOriginalMatrixForwardZero ActualNativeCoherentFixedGen
open ActualRadialReadNormalProduct ActualRadialReadCollapse ActualFixedRoundingRadialComparison
open ActualRegularLevelOrientation ActualNativeTubeIntegralDegree
open ActualWhitneyMeetingEndpointSignComparison

open DifferentialGeometry.LocalDegree
open ActualRadialNativeSourceIdentity ActualWhitneyMeetingEndpointSignComparison
open ActualSmallNativeBeltBandShell ActualOriginalParallelCollapseHomotopy ActualModelZeroCocoreAxis
open ActualSuspensionChoiceIsotopy DifferentialGeometry.Topology.Morse.CellAttachment

/-- Extract the actual geometric comparison already used by
OriginalNativeReadZeroCore, before any role/sign argument. The SAME radial tube
and shell are chosen ONCE for this row, before the entire column family. -/
theorem originalPhysicalRow
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W : StageWitness F c₂ η hg)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk₂ : F.interior.k p₂.val=2)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c₂+W.A.b/4∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (R₂ : C(upperCarrier F W.A,OnePoint OpenCore))
    (Rt : C(FullLevel U g t,OnePoint OpenCore))
    (hradial : sameStageRadialBandReadProperty F c₂ η hg W p₂ hk₂ R₂ lo hi Rband hα B t ht Rt)
    (hOld₂ : g p₂.val.val+(handleRadius (indexTwoChart (F.interior.D p₂.val) hk₂))^2/2∈Icc lo hi)
    (hOld₃ : ∀j : NativeColumns F c₃,
      g j.val.val.val-handleHeight (indexThreeChart (F.interior.D j.val.val) j.property)∈Icc lo hi) :
    let α:=c₂+W.A.b/4
    let _:=bandLevelChartedSpace Rband hg α hα
    let _:=bandLevelChartedSpace Rband hg t ht
    let _ : IsManifold JFour ∞ (FullLevel U g α) := actualFullLevel_isManifold U g hg α
      (bandInteriorRegular Rband α hα) (bandBottomRegular Rband α hα) (bandTopRegular Rband α hα)
    let D₂:=indexTwoChart (F.interior.D p₂.val) hk₂
    let D₃:=fun j : NativeColumns F c₃ => indexThreeChart (F.interior.D j.val.val) j.property
    let Q₃:=fun j : NativeColumns F c₃ =>
      let _:=bandLevelChartedSpace Rband hg (g j.val.val.val-handleHeight (D₃ j)) (hOld₃ j)
      transportedTubeOpen (B.maps _ (hOld₃ j) α hα) (attachingTubeOpen U g (D₃ j))
    let d₃:=fun j : NativeColumns F c₃ =>
      let _:=bandLevelChartedSpace Rband hg (g j.val.val.val-handleHeight (D₃ j)) (hOld₃ j)
      bandAttachingTube (D₃ j) (hOld₃ j) B α hα
    let e₃:=fun j : NativeColumns F c₃ =>
      normalDiskOnePointSphere (handleRadius (D₃ j)) (beltNormalRadius_pos (D₃ j))
    let z₃:=fun j : NativeColumns F c₃ =>
      (⟨0,by simpa using beltNormalRadius_pos (D₃ j)⟩ : NormalBall (handleRadius (D₃ j)))
    let z₁ : NormalBall 1:=⟨0,by norm_num⟩
    ∃Vr : Opens (FullLevel U g α),
    ∃d : NormalSphereProduct 1 ≃ₘ⟮NormalProductModel,JFour⟯ Vr,
      (∀j : NativeColumns F c₃,integralSingularHomologyMap 2
        (tubeReadToTarget Vr d normalCoreIdentity.onePointCongr (sliceMap (Q₃ j) (d₃ j) (z₃ j)))
          integralCanonicalSphereClass=
        integralSingularHomologyMap 2
          (Rt.comp (originalAttachingFamily (D₃ j) (hOld₃ j) B t ht)) integralCanonicalSphereClass) ∧
      ∀(j : NativeColumns F c₃) (ν : NormalBall (handleRadius D₂)),
        tubeIncidenceDegree (Q₃ j) (d₃ j) (e₃ j) (sliceMap Vr d z₁)=
          tubeIncidenceDegree (Q₃ j) (d₃ j) (e₃ j)
            (originalParallelBeltFamily D₂ hOld₂ B α hα ν) := by
  let α:=c₂+W.A.b/4
  let D₂:=indexTwoChart (F.interior.D p₂.val) hk₂
  obtain ⟨T,hdata,hsource,hrI,hrB,hrT,L,hL,hLi,Rrad,hRrad,hRradL,V,Vr,e,er,hV,
    hepoint,heread,hVimage,hVr,hmap,herchoice,herradial,hread,hfibre,hclosed,d,
    hd,hpos,hinv1,hinv2,hcollapse,hclassα,hclassworking⟩:=hradial
  let _:=bandLevelChartedSpace Rband hg α hα
  let _:=bandLevelChartedSpace Rband hg (g p₂.val.val+(handleRadius D₂)^2/2) hOld₂
  let _:=bandLevelChartedSpace Rband hg t ht
  let _ : IsManifold JFour ∞ (FullLevel U g α) := actualFullLevel_isManifold U g hg α
    (bandInteriorRegular Rband α hα) (bandBottomRegular Rband α hα) (bandTopRegular Rband α hα)
  let z₁ : NormalBall 1:=⟨0,by norm_num⟩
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
  refine ⟨Vr,d,?_,?_⟩
  · intro j
    let D₃:=indexThreeChart (F.interior.D j.val.val) j.property
    let _:=bandLevelChartedSpace Rband hg (g j.val.val.val-handleHeight D₃) (hOld₃ j)
    let Q₃:=transportedTubeOpen (B.maps _ (hOld₃ j) α hα) (attachingTubeOpen U g D₃)
    let d₃:=bandAttachingTube D₃ (hOld₃ j) B α hα
    let z₃ : NormalBall (handleRadius D₃):=⟨0,by simpa using beltNormalRadius_pos D₃⟩
    let f₃t:=originalAttachingFamily D₃ (hOld₃ j) B t ht
    let f₃α:=originalAttachingFamily D₃ (hOld₃ j) B α hα
    let back : C(FullLevel U g t,FullLevel U g α):=
      ⟨(B.maps α hα t ht).symm,(B.maps α hα t ht).symm.continuous⟩
    have hback : back.comp f₃t=sliceMap Q₃ d₃ z₃ := by
      apply ContinuousMap.ext
      intro z
      calc
        back (f₃t z)=f₃α z := actual_native_three_inverse_source_identity P U g hg lo hi
          (g j.val.val.val) Rband D₃ (hOld₃ j) B α hα t ht z
        _=sliceMap Q₃ d₃ z₃ z := (actual_native_three_zero_slice hg lo hi
          (g j.val.val.val) Rband D₃ (hOld₃ j) B α hα z).symm
    have hreadmap : tubeReadToTarget Vr d normalCoreIdentity.onePointCongr (sliceMap Q₃ d₃ z₃)=
        (radialCollapseRead Vr d).comp (back.comp f₃t) := by
      rw [hback]
      rfl
    change integralSingularHomologyMap 2
      (tubeReadToTarget Vr d normalCoreIdentity.onePointCongr (sliceMap Q₃ d₃ z₃))
        integralCanonicalSphereClass=_
    rw [hreadmap]
    exact LinearMap.congr_fun (hclassworking CoreSphere f₃t 2) integralCanonicalSphereClass
  · intro j ν
    let D₃:=indexThreeChart (F.interior.D j.val.val) j.property
    let _:=bandLevelChartedSpace Rband hg (g j.val.val.val-handleHeight D₃) (hOld₃ j)
    let Q₃:=transportedTubeOpen (B.maps _ (hOld₃ j) α hα) (attachingTubeOpen U g D₃)
    let d₃:=bandAttachingTube D₃ (hOld₃ j) B α hα
    let e₃:=normalDiskOnePointSphere (handleRadius D₃) (beltNormalRadius_pos D₃)
    let O₂:=transportedTubeOpen (B.maps _ hOld₂ α hα) (beltTubeOpen U g D₂)
    let d₂:=bandBeltTube D₂ hOld₂ B α hα
    let z₂ : NormalBall (handleRadius D₂):=⟨0,by simpa using beltNormalRadius_pos D₂⟩
    have hNative (μ : NormalBall (handleRadius D₂)) : nativeTubeSphere O₂ d₂ μ=
        originalParallelBeltFamily D₂ hOld₂ B α hα μ := by
      apply ContinuousMap.ext
      intro z
      change normalSlice O₂ d₂ μ (cellBoundary3Sphere.symm z)=_
      exact ((original_selected_family_sheet_identities D₂ hOld₂ D₃ (hOld₃ j) B α hα μ).1 z).symm
    have hDegreeSmallOld : tubeIncidenceDegree Q₃ d₃ e₃ (sliceMap Vr d z₁)=
        tubeIncidenceDegree Q₃ d₃ e₃ (originalParallelBeltFamily D₂ hOld₂ B α hα z₂) := by
      have hk:=euclideanSphereDegree_eq_of_homotopy (collapseHomotopy Q₃ d₃ e₃ K)
      change tubeIncidenceDegree Q₃ d₃ e₃ fSmall=tubeIncidenceDegree Q₃ d₃ e₃ fOld at hk
      have hfold : fOld=originalParallelBeltFamily D₂ hOld₂ B α hα z₂ := by
        apply ContinuousMap.ext
        exact hfCount
      rw [hfSmallId,←hSliceSmall,hfold] at hk
      exact hk
    have hparallel := tube_incidence_parallel Q₃ d₃ e₃ O₂ d₂ z₂ ν
    rw [hNative z₂,hNative ν] at hparallel
    exact hDegreeSmallOld.trans hparallel

#print axioms originalPhysicalRow
end Poincare4D.ActualOriginalSignedMatrix
