import OriginalNativeReadZeroTarget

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
open ActualWhitneyMeetingEndpointSignComparison ActualTransverseSphereCornerChart
open NormalTubeParallelTransversality

private theorem equalSet_inverse_same_homeomorph
    {Y H E : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {S T : Set Y} (h : S=T) [ChartedSpace H T] (z : T) :
    letI := equalSetChartedSpace (H:=H) h
    (equalSetDiffeomorph I h).symm z=(Homeomorph.setCongr h).symm z := by
  subst T
  rfl

/-- The metric source and original fixed cell-sphere source preserve EACH z. -/
theorem actual_metric_sphere_inverse_same_original (z : CoreSphere) :
    cellSphereDiffeomorph.symm z=cellBoundary3Sphere.symm z := by
  exact equalSet_inverse_same_homeomorph 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2)
    cellBoundary3_set_eq_sphere z

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}

-- Literal native3 zero slice at the SAME original parameter, not a range equality.
omit [T2Space P] in
theorem actual_native_three_zero_slice
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (lo hi c₃ : ℝ)
    (Rband : RegularBand U g lo hi)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (hOld : c₃-handleHeight D₃∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (α : ℝ) (hα : α∈Icc lo hi) :
    let _:=bandLevelChartedSpace Rband hg (c₃-handleHeight D₃) hOld
    let _:=bandLevelChartedSpace Rband hg α hα
    let _ : IsManifold JFour ∞ (FullLevel U g α) := actualFullLevel_isManifold U g hg α
      (bandInteriorRegular Rband α hα) (bandBottomRegular Rband α hα) (bandTopRegular Rband α hα)
    let Q₃:=transportedTubeOpen (B.maps _ hOld α hα) (attachingTubeOpen U g D₃)
    let d₃:=bandAttachingTube D₃ hOld B α hα
    let z₃ : NormalBall (handleRadius D₃):=⟨0,by simpa using beltNormalRadius_pos D₃⟩
    ∀z : CoreSphere,sliceMap Q₃ d₃ z₃ z=originalAttachingFamily D₃ hOld B α hα z := by
  let _:=bandLevelChartedSpace Rband hg (c₃-handleHeight D₃) hOld
  let _:=bandLevelChartedSpace Rband hg α hα
  let _ : IsManifold JFour ∞ (FullLevel U g α) := actualFullLevel_isManifold U g hg α
    (bandInteriorRegular Rband α hα) (bandBottomRegular Rband α hα) (bandTopRegular Rband α hα)
  dsimp only
  intro z
  change normalSlice _ _ _ (cellSphereDiffeomorph.symm z)=_
  rw [actual_metric_sphere_inverse_same_original]
  exact congrFun (bandAttachingTube_zero_section D₃ hOld B α hα) (cellBoundary3Sphere.symm z)

#print axioms actual_metric_sphere_inverse_same_original
#print axioms actual_native_three_zero_slice
end Poincare4D.ActualOriginalNativeReadZero
