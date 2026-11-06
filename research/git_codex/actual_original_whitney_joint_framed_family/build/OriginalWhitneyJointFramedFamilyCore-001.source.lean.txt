import OriginalWhitneyJointFramedNormalization
import OriginalWhitneyThickenedFamilyMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalWhitneyJointFramedFamily
open ActualOriginalSignedWhitneyCorners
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

/-- Only original inputs: retain the same F/g, orientation, cap, all selections and original unit plane. -/
theorem originalWhitneyJointFramedPairTarget_holds : originalWhitneyJointFramedPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,hReady,hUnit⟩ :=
    ActualOriginalWhitneyThickenedFamily.actual_original_whitney_thickened_family T hT w
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  have hSmoothG : ContMDiff IPlane JFour ∞ g := hFull.2.2.2.1
  have hRankG : ∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z) :=
    hFull.2.2.2.2.1
  have hInteriorG : ∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z) :=
    fun z _ => hFull.2.2.2.2.2.1 z
  have hDoubleG : (doublePointImages g (closedBall (0 : ℂ) R)).Finite := himages
  have hR : 0 < R := by
    obtain ⟨_,_,_,_,_,_,_,r₀,hr₀,hRoom,_⟩ := hFull
    exact dist_nonneg.trans_lt (mem_ball.mp (hRoom (mem_closedBall_self hr₀.le)))
  refine ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,?_,hUnit⟩
  unfold ActualOriginalWhitneyThickenedFamily.OriginalWhitneyThickenedReady at hReady
  unfold OriginalWhitneyJointFramedReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinvCap,hdouble,hrel,hmark,hRest⟩
  refine ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinvCap,hdouble,hrel,hmark,?_⟩
  revert hRest
  repeat' first
    | apply Exists.imp
      intro x
    | apply andMapKeepingLeft
      intro hKeep
  intro hTail
  exact ⟨normalizedRealizedWithJointFramedLedger_of_thickened cap g oX
    hR hSmoothG hRankG hInteriorG hDoubleG hTail.1,hTail.2⟩

end Poincare4D.ActualOriginalWhitneyJointFramedFamily
#print axioms Poincare4D.ActualOriginalWhitneyJointFramedFamily.originalWhitneyJointFramedPairTarget_holds
