import UniformChosenColevelTarget
import ChosenColevelCoordinatesMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualUniformChosenColevelCoordinates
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

/-- Forget only the appended chosen coordinates, retaining EVERY old
witness, retraction/read/band/working/native/radial field with SAME parameters. -/
theorem uniformChosenColevelRowsProperty_forget
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (h : uniformChosenColevelRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformNativeRadialRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrows,ht,Rt,hworking⟩:=h
  refine ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,?_,ht,Rt,hworking⟩
  intro p₂ hk₂
  exact ⟨(hrows p₂ hk₂).1,(hrows p₂ hk₂).2.1,(hrows p₂ hk₂).2.2.1⟩

/-- Use the already chosen entire row tuple once. The proof hR is literally
the old ChosenStageRead.first; ANY-class coordinates are supplied by the
actual SAME-a full colevel basis inverse and actual generic chosen-read theorem. -/
theorem uniformChosenColevelRowsProperty_of_radialRows
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (h : uniformNativeRadialRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformChosenColevelRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrows,ht,Rt,hworking⟩:=h
  refine ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,?_,ht,Rt,hworking⟩
  intro p₂ hk₂
  have hR := (hrows p₂ hk₂).1.1
  have hc := (actual_chosen_colevel_coordinates P U g f₀ f₁ u v c₂ W₂.ρ N F W₂.A W₂.a W₂.C).2.2
    p₂ hk₂ (R₂ p₂ hk₂) hR
  exact ⟨(hrows p₂ hk₂).1,(hrows p₂ hk₂).2.1,(hrows p₂ hk₂).2.2,hR,hc⟩

/-- The complete original uniform producer is called once. No stage, band,
read, native-three or radial witness is replaced to get coordinates. -/
theorem uniformChosenColevelCoordinatesTarget_holds : uniformChosenColevelCoordinatesTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj
  let F:=refinedJointFamily A₀ F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hband,hrows⟩:=
    actual_uniform_native_radial_read P U g f₀ f₁ A₀ hg u v N F₀ hends i j hadj
  exact ⟨W₂,W₃,Rband,B,hband,
    uniformChosenColevelRowsProperty_of_radialRows F c₂ c₃ η hg W₂ W₃ Rband B hrows⟩

/-- Exact old full target is recovered on SAME witnesses, by projection only. -/
theorem uniformChosenColevelCoordinatesTarget_forget
    (h : uniformChosenColevelCoordinatesTarget) : uniformNativeRadialReadTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj
  let F:=refinedJointFamily A₀ F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hband,hrows⟩:=h P U g f₀ f₁ A₀ hg u v N F₀ hends i j hadj
  exact ⟨W₂,W₃,Rband,B,hband,
    uniformChosenColevelRowsProperty_forget F c₂ c₃ η hg W₂ W₃ Rband B hrows⟩

#print axioms uniformChosenColevelRowsProperty_forget
#print axioms uniformChosenColevelRowsProperty_of_radialRows
#print axioms uniformChosenColevelCoordinatesTarget_holds
#print axioms uniformChosenColevelCoordinatesTarget_forget
end Poincare4D.ActualUniformChosenColevelCoordinates
