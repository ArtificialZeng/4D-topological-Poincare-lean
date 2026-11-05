import OriginalSignedMatrixFamily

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


/-- Retain the ENTIRE old tuple and its SAME read families. The complete band
facts supply both old source memberships independently of any eligible source
being nonempty. Actual matrix VALUE is projected from the retained native packet. -/
theorem uniformSignedMatrixRowsProperty_of_forwardZero [SimplyConnectedSpace P]
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀q : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤q})
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (hband : uniformBandFacts F c₂ c₃ η hg W₂ W₃)
    (h : uniformMatrixForwardZeroRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformSignedMatrixRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,hD,R₂,readβ,hrows,ht,Rt,hworking⟩:=h
  obtain ⟨hcα,hαt,htβ,hβc,hα0,hβ0,ht0,htdeep,hrowBand,hcolumnBand⟩:=hband
  let _:=bandLevelChartedSpace Rband hg α hα
  let _:=bandLevelChartedSpace Rband hg t ht
  let _ : IsManifold JFour ∞ (FullLevel U g α) := actualFullLevel_isManifold U g hg α
    (bandInteriorRegular Rband α hα) (bandBottomRegular Rband α hα) (bandTopRegular Rband α hα)
  let hOld₂ : ∀i : NativeRows F c₂,
      g i.val.val.val+(handleRadius (indexTwoChart (F.interior.D i.val.val) i.property))^2/2∈Icc α β :=
    fun i=>(hrowBand i.val i.property).2.2
  let hOld₃ : ∀j : NativeColumns F c₃,
      g j.val.val.val-handleHeight (indexThreeChart (F.interior.D j.val.val) j.property)∈Icc α β :=
    fun j=>(hcolumnBand j.val j.property).2.2
  let R₂I:=fun i : NativeRows F c₂ => R₂ i.val i.property
  let RtI:=fun i : NativeRows F c₂ => Rt i.val i.property
  let E:=fun (i : NativeRows F c₂) (j : NativeColumns F c₃) =>
    adjacentBoundaryEntry F W₂.A W₂.a W₂.C W₃.A W₃.a hαβ Sret
      ⟨.inl i.val,i.property⟩ ⟨.inl j.val,j.property⟩
  have hradial (i : NativeRows F c₂) :
      sameStageRadialBandReadProperty F c₂ η hg W₂ i.val i.property (R₂I i)
        α β Rband hα B t ht (RtI i) := (hworking i.val i.property).2.2.2.1
  have hvalue (i : NativeRows F c₂) (j : NativeColumns F c₃) :
      integralAbsoluteToRelative 2 targetPoint
        (integralSingularHomologyMap 2
          ((RtI i).comp (originalAttachingFamily
            (indexThreeChart (F.interior.D j.val.val) j.property) (hOld₃ j) B t ht))
              integralCanonicalSphereClass)=E i j • targetGenerator := by
    obtain ⟨hσ₃,hpacket,hzero⟩:=(hworking i.val i.property).2.2.2.2 j.val j.property
    exact nativeThreeMatrixReadProperty_entry_value F W₂.A W₂.a W₂.C i.val i.property
      W₃.A W₃.a hg j.val j.property α β Rband hσ₃ B t ht
        (readβ i.val i.property) (RtI i) hαβ Sret hpacket
  have hphysical:=actual_original_physical_family P U g f₀ f₁ u v c₂ c₃ η N F hg hsub
    W₂ W₃ Rband B hα ht hOld₂ hOld₃ R₂I RtI hradial
  obtain ⟨oα,rowSign,columnSign,hrow,hcol,hsigned⟩:=
    coherentEntries_of_physical F c₂ c₃ η hg W₂ W₃ Rband B hα ht hOld₂ hOld₃ RtI E hvalue hphysical
  refine ⟨hα,hβ,hαβ,Sret,hS,hspec,hD,R₂,readβ,hrows,ht,Rt,hworking,
    oα,(fun p₂ hk₂=>rowSign ⟨p₂,hk₂⟩),(fun p₃ hk₃=>columnSign ⟨p₃,hk₃⟩),?_,?_,?_⟩
  · intro p₂ hk₂
    exact hrow ⟨p₂,hk₂⟩
  · intro p₃ hk₃
    exact hcol ⟨p₃,hk₃⟩
  · intro p₂ hk₂ p₃ hk₃ hOld₂' hσ₃
    exact hsigned ⟨p₂,hk₂⟩ ⟨p₃,hk₃⟩

/-- Forget only the appended shared orientation/coherent signs. Every old
stage, matrix, SAME R2/readBeta/Rt, radial and native witness remains. -/
theorem uniformSignedMatrixRowsProperty_forget
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (h : uniformSignedMatrixRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformMatrixForwardZeroRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,hD,R₂,readβ,hrows,ht,Rt,hworking,hsigned⟩:=h
  exact ⟨hα,hβ,hαβ,Sret,hS,hspec,hD,R₂,readβ,hrows,ht,Rt,hworking⟩

#print axioms uniformSignedMatrixRowsProperty_of_forwardZero
#print axioms uniformSignedMatrixRowsProperty_forget
end Poincare4D.ActualOriginalSignedMatrix
