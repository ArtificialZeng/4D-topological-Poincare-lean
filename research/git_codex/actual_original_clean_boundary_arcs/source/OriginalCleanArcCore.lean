import OriginalCleanArcNormalization
import OriginalRepairedSphereMain
import OriginalArcInputsCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalCleanBoundaryArcs
open ActualOriginalRepairedSphereLedger
open ActualOriginalResidualGroupLabels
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

/-- Supply the strict unit-foot and complete self-pair inputs from the original data. -/
theorem originalCleanArcFromWitnessTarget_holds :
    originalCleanArcFromWitnessTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g _hWitness hPairs oX hUnit hReady
  have hUnitInterior := ActualRepairedSphereCleanArcs.originalUnitFootInteriorTarget_holds T hT w g hUnit
  have hDiskPairs := ActualRepairedSphereCleanArcs.diskSelfPairsSubtypeTarget_holds
    (ieSet T (T.children 1 w).1) g
    ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) hPairs
  have hR : 0 < (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) :=
    mul_pos (by norm_num [t₁]) (FiniteKinkPorts.outerRadius_pos _)
  unfold OriginalRepairedSphereReady at hReady
  unfold OriginalCleanArcReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hRest⟩
  refine ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,?_⟩
  revert hRest
  repeat' first
    | apply Exists.imp
      intro x
    | apply andMapKeepingLeft
      intro hKeep
  intro hTail
  exact ⟨normalizedRealizedWithCleanArcLedger_of_repaired cap g oX
    hR (by assumption) hDiskPairs hUnitInterior hTail.1,hTail.2⟩

/-- Original inputs only: retain the existing orientation and all original data. -/
theorem originalCleanArcPairTarget_holds : originalCleanArcPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,hReady,hUnit⟩ :=
    actual_original_repaired_sphere_ledger T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,
    originalCleanArcFromWitnessTarget_holds T hT w F g hFull hpairs oX hUnit hReady,hUnit⟩

theorem originalCleanArcForgetTarget_holds : originalCleanArcForgetTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g oX
  unfold OriginalCleanArcReady OriginalRepairedSphereReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h=>⟨normalizedRealizedWithCleanArcLedger_forget _ _ h.1,h.2⟩

theorem originalCleanArcPairForgetTarget_holds :
    originalCleanArcPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,hReady,hUnit⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,
    originalCleanArcForgetTarget_holds T hT w g oX hReady,hUnit⟩

end Poincare4D.ActualOriginalCleanBoundaryArcs
#print axioms Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcFromWitnessTarget_holds
#print axioms Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcPairTarget_holds
#print axioms Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcForgetTarget_holds
#print axioms Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcPairForgetTarget_holds
