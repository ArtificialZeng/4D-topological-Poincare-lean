import OriginalNativeReadZeroCore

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

/-- Complete originalRealization SAME-data read/native-count zero dictionary.
This proves the equivalence, never that its two sides actually vanish. -/
theorem actual_original_native_read_zero : originalNativeReadZeroTarget :=
  originalNativeReadZeroTarget_holds

/-- Entire original tuple and native-count property explicitly inlined. -/
theorem actual_original_native_read_zero_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (R : OriginalRealization U)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F₀ : JointFamily U R.function R.bottom_function R.top_function u v N)
    (_hends : RegularEndpoints (U:=U) (g:=R.function) (f₀:=R.bottom_function)
      (f₁:=R.top_function) (u:=u) (v:=v)),
    let F:=refinedJointFamily R.data F₀
    ∀i j : valueIndex F,i.val+1=j.val →
    let c₂:=value F i
    let c₃:=value F j
    ∀p₂ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₂,∀hk₂ : F.interior.k p₂.val=2,
    ∀p₃ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₃,∀hk₃ : F.interior.k p₃.val=3,
      ∃W₂ : StageWitness F c₂ ((c₃-c₂)/8) R.data.smooth,∃W₃ : StageWitness F c₃ ((c₃-c₂)/8) R.data.smooth,
  let D₂ := indexTwoChart (F.interior.D p₂.val) hk₂
  let D₃ := indexThreeChart (F.interior.D p₃.val) hk₃
  let α := c₂+W₂.A.b/4
  let β := c₃-W₃.A.cut.δ
  let σ₂ := R.function p₂.val.val+(handleRadius D₂)^2/2
  let σ₃ := R.function p₃.val.val-handleHeight D₃
  let t := (c₂+c₃)/2
  ∃Rband : RegularBand U R.function α β,
  ∃B : SmoothTransportFamily U R.function R.data.smooth α β Rband,
    c₂<α ∧ α<σ₂ ∧ σ₂<t ∧ t<σ₃ ∧ σ₃<β ∧ β<c₃ ∧
    α∈Icc α β ∧ σ₂∈Icc α β ∧ σ₃∈Icc α β ∧ t∈Icc α β ∧
    α≤t ∧ t≤c₃-W₃.A.cut.δ ∧ t<c₃-W₃.A.b ∧
    ∃hα : α∈Icc α β,∃hβ : β∈Icc α β,∃hαβ : α≤β,
    ∃R₂ : C(upperCarrier F W₂.A,OnePoint OpenCore),
      ChosenStageRead F W₂.A W₂.a R.data.smooth p₂ hk₂ R₂ ∧
      ∃Sret : StrongSublevelRetraction R.function α β hαβ,
      ∃readβ : C(SublevelSpace R.function β,OnePoint OpenCore),
        BandReadFacts R.data.smooth Rband α β hα hβ hαβ B (c₂-W₂.A.b) R₂ Sret readβ ∧
        ∃hOld₃ : σ₃∈Icc α β,∃ht : t∈Icc α β,
        let _ := bandLevelChartedSpace Rband R.data.smooth α hα
        let _ := bandLevelChartedSpace Rband R.data.smooth t ht
        ∃Rt : C(FullLevel U R.function t,OnePoint OpenCore),
          (∀x,Rt x=readβ ⟨x.val,by change R.function x.val≤β;rw [x.property];exact ht.2⟩) ∧
          (∀x,Rt x=R₂ ⟨((B.maps α hα t ht).symm x).val,
            ((B.maps α hα t ht).symm x).property.le⟩) ∧
          (∀x : FullLevel U R.function α,Rt (B.maps α hα t ht x)=R₂ ⟨x.val,x.property.le⟩) ∧
          (nativeThreeWorkingReadProperty F W₃.A W₃.a R.data.smooth p₃ hk₃ α β Rband hOld₃ B t ht readβ Rt ∧
          sameStageRadialBandReadProperty F c₂ ((c₃-c₂)/8) R.data.smooth W₂ p₂ hk₂ R₂ α β Rband hα B t ht Rt ∧
          ∃hOld₂ : σ₂∈Icc α β,
            let D₂:=indexTwoChart (F.interior.D p₂.val) hk₂
  let D₃:=indexThreeChart (F.interior.D p₃.val) hk₃
  let _:=bandLevelChartedSpace Rband R.data.smooth (R.function p₃.val.val-handleHeight D₃) hOld₃
  let _:=bandLevelChartedSpace Rband R.data.smooth α hα
  let _:=bandLevelChartedSpace Rband R.data.smooth t ht
  let _ : IsManifold JFour ∞ (FullLevel U R.function α) := actualFullLevel_isManifold U R.function R.data.smooth α
    (bandInteriorRegular Rband α hα) (bandBottomRegular Rband α hα) (bandTopRegular Rband α hα)
  let Q₃:=transportedTubeOpen (B.maps _ hOld₃ α hα) (attachingTubeOpen U R.function D₃)
  let d₃:=bandAttachingTube D₃ hOld₃ B α hα
  let e₃:=normalDiskOnePointSphere (handleRadius D₃) (beltNormalRadius_pos D₃)
  ∀ν : NormalBall (handleRadius D₂),
    (integralSingularHomologyMap 2
      (Rt.comp (originalAttachingFamily D₃ hOld₃ B t ht)) integralCanonicalSphereClass=0 ↔
      tubeIncidenceDegree Q₃ d₃ e₃ (originalParallelBeltFamily D₂ hOld₂ B α hα ν)=0)) :=
  actual_original_native_read_zero

#print axioms actual_original_native_read_zero
#print axioms actual_original_native_read_zero_literal
end Poincare4D.ActualOriginalNativeReadZero
