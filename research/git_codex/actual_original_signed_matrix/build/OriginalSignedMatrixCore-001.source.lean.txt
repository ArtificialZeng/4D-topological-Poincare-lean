import OriginalSignedMatrixRows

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


/-- Choose the old full original tuple ONCE. R internally supplies ambient
connectivity and compact sublevels; the actual same-read physical families and
fixed-GEN dictionary append coherent signs without a successful sign input. -/
theorem originalSignedMatrixTarget_holds : originalSignedMatrixTarget := by
  intro P _ _ _ _ U R u v N F₀ hends
  dsimp only
  intro i j hadj
  let _ : SimplyConnectedSpace P:=original_puncture_simply_connected U R
  let F:=refinedJointFamily R.data F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hband,hold⟩:=actual_original_matrix_forward_zero P U R u v N F₀ hends i j hadj
  exact ⟨W₂,W₃,Rband,B,hband,
    uniformSignedMatrixRowsProperty_of_forwardZero F c₂ c₃ η R.data.smooth R.data.sublevels
      W₂ W₃ Rband B hband hold⟩

/-- Projection to the EXACT complete old OriginalRealization-only target. -/
theorem originalSignedMatrixTarget_forget (h : originalSignedMatrixTarget) :
    originalMatrixForwardZeroTarget := by
  intro P _ _ _ _ U R u v N F₀ hends
  dsimp only
  intro i j hadj
  obtain ⟨W₂,W₃,Rband,B,hband,hsigned⟩:=h P U R u v N F₀ hends i j hadj
  exact ⟨W₂,W₃,Rband,B,hband,
    uniformSignedMatrixRowsProperty_forget (refinedJointFamily R.data F₀)
      (value (refinedJointFamily R.data F₀) i) (value (refinedJointFamily R.data F₀) j)
      ((value (refinedJointFamily R.data F₀) j-value (refinedJointFamily R.data F₀) i)/8)
      R.data.smooth W₂ W₃ Rband B hsigned⟩

#print axioms originalSignedMatrixTarget_holds
#print axioms originalSignedMatrixTarget_forget
end Poincare4D.ActualOriginalSignedMatrix
