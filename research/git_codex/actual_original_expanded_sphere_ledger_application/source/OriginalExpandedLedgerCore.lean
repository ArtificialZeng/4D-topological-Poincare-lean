import OriginalExpandedLedgerNormalization
import OriginalExpandedLedgerWitness

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalExpandedSphereLedgerApplication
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


open ActualOriginalMaskedSphereApplication

/-- The full original witness supplies the expanded singleton, and the SAME old
Ready tuple supplies the strict source feet. No old choice is replaced. -/
theorem originalExpandedLedgerFromWitnessTarget_holds :
    originalExpandedLedgerFromWitnessTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g hWitness hReady
  have hg : ContMDiff IPlane JFour ∞ g := hWitness.2.2.2.1
  obtain ⟨_,_,hinc⟩ := original_witness_expanded_singleton T hT w F g hWitness
  unfold OriginalMaskedSphereReady at hReady
  unfold OriginalExpandedLedgerReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hRest⟩
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  refine ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,?_⟩
  revert hRest
  repeat' first
    | apply Exists.imp
      intro x
    | apply andMapKeepingLeft
      intro hKeep
  intro hTail
  refine ⟨?_,hTail.2⟩
  refine normalizedRealizedWithExpandedLedger_of_original_inputs cap g hcap hcapRank hg
    ?_ ?_ (ieMarkedChart T v hT j) (crossingAngles (T.sign 1 v j)).1
    β (a/2) a ha ha1 (originalDiskGluing T w (originalHit T w)) hinc ?_ ?_ ?_ _ hTail.1
  · exact (FiniteKinkPorts.outerRadius_pos (T.kinkCount 2 w)).trans (by assumption)
  · assumption
  · exact fun z hz => (hmark z hz).2
  · exact ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
  · intro z hz y hy hxy
    exact (show ∀ p : MixedPairs cap g (closedBall (0:ℂ) 1)
      (OriginalExpandedDisk T w : Set ℂ), ‖p.val.2‖ < _ from by assumption)
      ⟨(z,y),hz,hy,hxy⟩

/-- Original-only consumer retaining the entire original F/g witness and all
self-transversality, finite-source and old normalized choices. -/
theorem originalExpandedLedgerPairTarget_holds : originalExpandedLedgerPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    actual_original_masked_sphere_application T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalExpandedLedgerFromWitnessTarget_holds T hT w F g hFull hReady⟩

/-- Structural forgetting only the expanded ledger inside the old family. -/
theorem originalExpandedLedgerForgetTarget_holds : originalExpandedLedgerForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalExpandedLedgerReady OriginalMaskedSphereReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithExpandedLedger_forget _ _ h.1,h.2⟩

theorem originalExpandedLedgerPairForgetTarget_holds :
    originalExpandedLedgerPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalExpandedLedgerForgetTarget_holds T hT w g hReady⟩

end Poincare4D.ActualOriginalExpandedSphereLedgerApplication
#print axioms Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerFromWitnessTarget_holds
#print axioms Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerPairTarget_holds
#print axioms Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerForgetTarget_holds
#print axioms Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerPairForgetTarget_holds
