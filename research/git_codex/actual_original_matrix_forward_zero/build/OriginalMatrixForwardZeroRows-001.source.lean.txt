import OriginalMatrixForwardZeroPacket

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalMatrixForwardZero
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

/-- Keep the ENTIRE already chosen matrix/native/radial row tuple once,
adding the actual forward-zero dictionary for every hOld2 and ALL normals. -/
theorem uniformMatrixForwardZeroRowsProperty_of_matrix [SimplyConnectedSpace P]
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (h : uniformBoundaryMatrixRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformMatrixForwardZeroRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,hD,R₂,readβ,hrows,ht,Rt,hworking⟩:=h
  refine ⟨hα,hβ,hαβ,Sret,hS,hspec,hD,R₂,readβ,hrows,ht,Rt,?_⟩
  intro p₂ hk₂
  obtain ⟨hrestrict,hinverse,hforward,hradial,hnative⟩:=hworking p₂ hk₂
  refine ⟨hrestrict,hinverse,hforward,hradial,?_⟩
  intro p₃ hk₃
  obtain ⟨hσ₃,hpacket⟩:=hnative p₃ hk₃
  refine ⟨hσ₃,hpacket,?_⟩
  intro hOld₂
  exact nativeEntryForwardZeroProperty_of_matrix F c₂ c₃ η hg W₂ W₃
    p₂ hk₂ p₃ hk₃ α β Rband hα B t ht (R₂ p₂ hk₂) (Rt p₂ hk₂)
    hradial hOld₂ hσ₃ hαβ Sret (readβ p₂ hk₂) hpacket

/-- Project only the appended entry/count zero dictionary; all old stages,
actual matrix data, reads, native witnesses and radial fields are unchanged. -/
theorem uniformMatrixForwardZeroRowsProperty_forget
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (h : uniformMatrixForwardZeroRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformBoundaryMatrixRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,hD,R₂,readβ,hrows,ht,Rt,hworking⟩:=h
  refine ⟨hα,hβ,hαβ,Sret,hS,hspec,hD,R₂,readβ,hrows,ht,Rt,?_⟩
  intro p₂ hk₂
  obtain ⟨hrestrict,hinverse,hforward,hradial,hnative⟩:=hworking p₂ hk₂
  refine ⟨hrestrict,hinverse,hforward,hradial,?_⟩
  intro p₃ hk₃
  obtain ⟨hσ₃,hpacket,_hzero⟩:=hnative p₃ hk₃
  exact ⟨hσ₃,hpacket⟩

#print axioms uniformMatrixForwardZeroRowsProperty_of_matrix
#print axioms uniformMatrixForwardZeroRowsProperty_forget
end Poincare4D.ActualOriginalMatrixForwardZero
