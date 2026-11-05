import OriginalAdjacentStageClassReadCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalAdjacentStageRead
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




/-- Both complete original stages, the actual deep SAME-point native3 lower
read and the exact working-level class. No orientation or desired count input. -/
theorem actual_original_adjacent_stage_class_read : originalAdjacentStageClassReadTarget :=
  originalAdjacentStageClassReadTarget_holds

/-- Full expanded original-data raw interface. The audit also expands the
whole native/class property and stage-pair payload locally. -/
theorem actual_original_adjacent_stage_class_read_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (A₀ : OriginalMorseData U g f₀ f₁)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F₀ : JointFamily U g f₀ f₁ u v N)
    (_hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v)),
    let F := refinedJointFamily A₀ F₀
    ∀i j : valueIndex F, i.val+1=j.val →
    let c₂ := value F i
    let c₃ := value F j
    ∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,∀hk₂ : F.interior.k p₂.val=2,
    ∀p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃,∀hk₃ : F.interior.k p₃.val=3,
      adjacentStageClassReadProperty F c₂ c₃ ((c₃-c₂)/8) hg p₂ hk₂ p₃ hk₃ := actual_original_adjacent_stage_class_read

#print axioms actual_original_adjacent_stage_class_read
#print axioms actual_original_adjacent_stage_class_read_literal
end Poincare4D.ActualOriginalAdjacentStageRead
