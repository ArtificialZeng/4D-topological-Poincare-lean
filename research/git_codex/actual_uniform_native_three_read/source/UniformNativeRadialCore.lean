import UniformNativeRadialTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualUniformNativeThreeRead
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

/-- Remove only the appended per-row radial conjunct; every old native
witness, full row family and column statement is retained literally. -/
theorem uniformNativeRadialRowsProperty_forget
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (h : uniformNativeRadialRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformNativeThreeRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrows,ht,Rt,hworking⟩:=h
  refine ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrows,ht,Rt,?_⟩
  intro p₂ hk₂
  obtain ⟨hrestrict,hinverse,hforward,_hrad,hnative⟩:=hworking p₂ hk₂
  exact ⟨hrestrict,hinverse,hforward,hnative⟩

/-- The previously proved uniform witness is used once. Its SAME R2 and Rt
supply the real fixed-stage radial packet for each row, before all columns;
no pairwise stage producer or new successful radial/framing input is used. -/
theorem uniformNativeRadialRowsProperty_of_nativeRows
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (h : uniformNativeThreeRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformNativeRadialRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrows,ht,Rt,hworking⟩:=h
  let _:=bandLevelChartedSpace Rband hg α hα
  let _:=bandLevelChartedSpace Rband hg t ht
  refine ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrows,ht,Rt,?_⟩
  intro p₂ hk₂
  obtain ⟨hrestrict,hinverse,hforward,hnative⟩:=hworking p₂ hk₂
  have hrad:=ActualAdjacentRadialReadClass.sameStageRadialBandReadTarget_holds
    P U g f₀ f₁ u v N F c₂ η hg W₂.C.sublevels W₂ p₂ hk₂ (R₂ p₂ hk₂)
    (hrows p₂ hk₂).1 α β Rband hα B t ht (Rt p₂ hk₂) hinverse
  exact ⟨hrestrict,hinverse,hforward,hrad,hnative⟩

/-- Entire original uniform native-three tuple retained before the additional
SAME-stage radial statement for every row; all actual geometry is internal. -/
theorem uniformNativeRadialReadTarget_holds : uniformNativeRadialReadTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj
  let F:=refinedJointFamily A₀ F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hband,hnative⟩:=
    actual_uniform_native_three_read P U g f₀ f₁ A₀ hg u v N F₀ hends i j hadj
  exact ⟨W₂,W₃,Rband,B,hband,
    uniformNativeRadialRowsProperty_of_nativeRows F c₂ c₃ η hg W₂ W₃ Rband B hnative⟩

#print axioms uniformNativeRadialRowsProperty_forget
#print axioms uniformNativeRadialRowsProperty_of_nativeRows
#print axioms uniformNativeRadialReadTarget_holds
end Poincare4D.ActualUniformNativeThreeRead
