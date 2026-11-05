import OriginalMatrixNativePacket

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalColevelBoundaryMatrix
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

open ActualNativeThreeLowerRead ActualColevelThreeNativeColumn

/-- Strengthen the ENTIRE old rows under SAME stages, band, retraction and
all read families; the actual original producer will supply h internally. -/
theorem uniformBoundaryMatrixRowsProperty_of_chosen
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (h : uniformChosenColevelRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformBoundaryMatrixRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrows,ht,Rt,hworking⟩:=h
  have hm:=actual_adjacent_colevel_boundary P U g f₀ f₁ u v c₂ c₃ W₂.ρ W₃.ρ N F
    W₂.A W₂.a W₂.C W₃.A W₃.a hαβ Sret
  refine ⟨hα,hβ,hαβ,Sret,hS,hspec,⟨hm.1,hm.2.1⟩,R₂,readβ,hrows,ht,Rt,?_⟩
  intro p₂ hk₂
  obtain ⟨hrestrict,hinverse,hforward,hrad,hnative⟩:=hworking p₂ hk₂
  refine ⟨hrestrict,hinverse,hforward,hrad,?_⟩
  intro p₃ hk₃
  obtain ⟨hσ₃,hpacket⟩:=hnative p₃ hk₃
  refine ⟨hσ₃,?_⟩
  exact nativeThreeMatrixReadProperty_of_working F W₂.A W₂.a W₂.C p₂ hk₂ W₃.A W₃.a hg p₃ hk₃
    α β Rband hσ₃ B t ht (readβ p₂ hk₂) (Rt p₂ hk₂) hαβ Sret
    (R₂ p₂ hk₂) (hrows p₂ hk₂).1.1 (hrows p₂ hk₂).2.1 hpacket

/-- Recover every old uniform coordinate/native/radial field and SAME data. -/
theorem uniformBoundaryMatrixRowsProperty_forget
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (h : uniformBoundaryMatrixRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformChosenColevelRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,_hm,R₂,readβ,hrows,ht,Rt,hworking⟩:=h
  refine ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrows,ht,Rt,?_⟩
  intro p₂ hk₂
  obtain ⟨hrestrict,hinverse,hforward,hrad,hnative⟩:=hworking p₂ hk₂
  refine ⟨hrestrict,hinverse,hforward,hrad,?_⟩
  intro p₃ hk₃
  obtain ⟨hσ₃,hpacket⟩:=hnative p₃ hk₃
  exact ⟨hσ₃,nativeThreeMatrixReadProperty_forget F W₂.A W₂.a W₂.C p₂ hk₂ W₃.A W₃.a hg p₃ hk₃
    α β Rband hσ₃ B t ht (readβ p₂ hk₂) (Rt p₂ hk₂) hαβ Sret hpacket⟩

/-- The original uniform chosen producer is called ONCE; its complete tuple
is retained and all genuine matrix/read values are proved internally. -/
theorem originalColevelBoundaryMatrixTarget_holds : originalColevelBoundaryMatrixTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj
  let F:=refinedJointFamily A₀ F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hband,hrows⟩:=
    actual_uniform_chosen_colevel_coordinates P U g f₀ f₁ A₀ hg u v N F₀ hends i j hadj
  exact ⟨W₂,W₃,Rband,B,hband,
    uniformBoundaryMatrixRowsProperty_of_chosen F c₂ c₃ η hg W₂ W₃ Rband B hrows⟩

/-- Exact logical forget to the ENTIRE old original target, by projection only. -/
theorem originalColevelBoundaryMatrixTarget_forget
    (h : originalColevelBoundaryMatrixTarget) : uniformChosenColevelCoordinatesTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj
  let F:=refinedJointFamily A₀ F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hband,hrows⟩:=h P U g f₀ f₁ A₀ hg u v N F₀ hends i j hadj
  exact ⟨W₂,W₃,Rband,B,hband,
    uniformBoundaryMatrixRowsProperty_forget F c₂ c₃ η hg W₂ W₃ Rband B hrows⟩

#print axioms uniformBoundaryMatrixRowsProperty_of_chosen
#print axioms uniformBoundaryMatrixRowsProperty_forget
#print axioms originalColevelBoundaryMatrixTarget_holds
#print axioms originalColevelBoundaryMatrixTarget_forget
end Poincare4D.ActualOriginalColevelBoundaryMatrix
