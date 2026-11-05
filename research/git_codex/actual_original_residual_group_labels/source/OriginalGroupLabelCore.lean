import OriginalGroupLabelNormalization
import OriginalZeroWhiskerMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalResidualGroupLabels
open ActualOriginalCommonUnitLedger
open ActualOriginalCanonicalBoundaryJet ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualOriginalMarkedBoundarySolidTorus ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryPlacement
open ActualOriginalBoundaryPlacementAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalSameCapBoundaryFrame
open ActualOriginalSupportedWholeImageSDR ActualSupportedTwoStageSDR
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility ActualRealizedPlumbingCut ActualPlumbingCutPresentation
open ActualOriginalSupportedOverlap ActualSupportedCrossOverlapScaling ActualSupportedInnerEndpointCollars
open ActualOriginalFiniteSupportedKIsotopy ActualSupportedEndpointMatchingWindows
open ActualFootProductIsotopy ActualOriginalSupportedEndpointCollars
open ActualOriginalInteriorSelfPlumbing
open ActualOriginalClosedMixedPairs
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour ICoord)


open ManifoldRelativeImmersion (RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)

open ActualNativeCellCollapse
open ActualNativeNormalLinearization
open ActualCanonicalPatchRebuild
open ActualCanonicalResidualTubes
open ActualOriginalSourceGraph
open ActualOriginalPatchGluing
open ActualOriginalOpenNeighborhood
open ActualOriginalTubeWindows
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)


open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

open ActualOriginalBoundarySelfCleaning
open ActualOriginalFiniteSelfPlumbing
open ActualOriginalOpposingCleanRadius
open ActualOriginalCutOpposingSelfPlumbing
open ActualOriginalCutMixedSource
open ActualOriginalJointPlumbing
open ActualOriginalJointWholeSource
open ActualOriginalJointResidual
open ActualOriginalResidualBoundary
open ActualOriginalResidualNormalTubes
open ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition
open ActualOriginalPlumbingNormalLoop
open ActualOriginalFootProduct ActualOriginalFootCell ActualOriginalAttachingCollar ActualOriginalFiniteCollars ActualOriginalOpenWindows

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualOriginalSameCapCanonicalRealization
open ActualOriginalAnnularMarkedCollar ActualSameGProtectedAmbientCollar
open ActualOriginalProtectedAmbientCollar ActualProtectedMarkedWholeCut
open ActualOriginalProtectedMarkedWholeCut ActualProtectedRoundMarkedWholeCut ActualSameGMarkedRadialGauge

open ActualSameGProtectedNormalField ActualSameGProtectedAmbientCollar
open ActualSameGGlobalPushOff ActualRoundMarkerPullback ActualOriginalProtectedRoundMarkedWholeCut

open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

open ActualOriginalProtectedFieldEuler ActualSameGMixedHitContinuation

open ActualOriginalMixedHitApplication ActualMaskedTwoCapSphere ActualTwoCapCompressionSphere
open ActualIncomingJointCollar ActualRoundedCompressionProfiles

open ActualOriginalMaskedSphereApplication ActualExpandedSphereResidualLedger

open ActualOriginalExpandedSphereLedgerApplication ActualOriginalUnitPlaneNative


open ActualOriginalGlobalResidualLedger

open ActualOriginalRetainedUnitCoefficient

/-- Discharge continuity, the actual collar and central labels from the SAME original witness. -/
theorem originalGroupLabelFromWitnessTarget_holds :
    originalGroupLabelFromWitnessTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g hWitness oX hUnit hReady
  have hg : Continuous g :=
    (show ContMDiff IPlane JFour ∞ g from hWitness.2.2.2.1).continuous
  have hR : 0 < (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) :=
    mul_pos (by norm_num [t₁]) (FiniteKinkPorts.outerRadius_pos _)
  unfold OriginalCommonUnitReady at hReady
  unfold OriginalGroupLabelReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hRest⟩
  refine ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,?_⟩
  have hCollar : ∀ z : ℂ, |‖z‖-1|<a/2 →
      cap z=ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
        (z,(betaPt (T.sign 1 (T.children 1 w).1 (T.children 1 w).2):ℂ)) :=
    fun z hz => (hmark z hz).2
  have hZero : centralResidualLabelProperty cap
      (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2) := by
    intro beta
    exact actual_original_central_residual_whisker_equality
      T hT (T.children 1 w).1 (T.children 1 w).2 beta cap
  revert hRest
  repeat' first
    | apply Exists.imp
      intro x
    | apply andMapKeepingLeft
      intro hKeep
  intro hTail
  exact ⟨normalizedRealizedWithGroupLabelLedger_of_common cap g oX
    hR hg hCollar hZero hTail.1,hTail.2⟩

/-- Original inputs only: retain the existing orientation and all original data. -/
theorem originalGroupLabelPairTarget_holds : originalGroupLabelPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,hReady,hUnit⟩ :=
    actual_original_common_unit_ledger T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,
    originalGroupLabelFromWitnessTarget_holds T hT w F g hFull oX hUnit hReady,hUnit⟩

theorem originalGroupLabelForgetTarget_holds : originalGroupLabelForgetTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g oX
  unfold OriginalGroupLabelReady OriginalCommonUnitReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h=>⟨normalizedRealizedWithGroupLabelLedger_forget _ _ h.1,h.2⟩

theorem originalGroupLabelPairForgetTarget_holds :
    originalGroupLabelPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,hReady,hUnit⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,
    originalGroupLabelForgetTarget_holds T hT w g oX hReady,hUnit⟩

end Poincare4D.ActualOriginalResidualGroupLabels
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelFromWitnessTarget_holds
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelPairTarget_holds
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelForgetTarget_holds
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelPairForgetTarget_holds
