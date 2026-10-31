import OriginalProtectedFieldMain
import SameGProtectedFieldMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalProtectedFieldEuler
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

open ActualRoundMarkerPullback ActualOriginalProtectedRoundMarkedWholeCut

open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

/-- Actual root producer supplied here: no protected-extension success input
remains in the original-only target. -/
theorem originalProtectedFieldEulerFromReadyTarget_holds :
    originalProtectedFieldEulerFromReadyTarget :=
  originalProtectedFieldEulerFromReady_of_field
    ActualSameGProtectedNormalField.actual_same_g_protected_normal_field

theorem originalProtectedFieldEulerPairTarget_holds :
    originalProtectedFieldEulerPairTarget :=
  originalProtectedFieldEulerPair_of_field
    ActualSameGProtectedNormalField.actual_same_g_protected_normal_field

theorem originalProtectedFieldEulerForgetTarget_holds :
    originalProtectedFieldEulerForgetTarget :=
  originalProtectedFieldEulerForget

theorem originalProtectedFieldEulerPairForgetTarget_holds :
    originalProtectedFieldEulerPairForgetTarget :=
  originalProtectedFieldEulerPairForget


/-- Literal expanded original target: no structural success input remains. -/
theorem original_protected_field_euler_ready_literal :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ g : ℂ → ieSet T (T.children 1 w).1,
      ActualOriginalGlobalPushOff.OriginalGlobalPushOffReady T hT w g → OriginalProtectedFieldEulerReady T hT w g :=
  originalProtectedFieldEulerFromReadyTarget_holds


/-- Literal expanded original target: no structural success input remains. -/
theorem original_protected_field_euler_pair_literal :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
      selfTriples g (OriginalExpandedDisk T w : Set ℂ)=∅ ∧
      (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
      (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      OriginalProtectedFieldEulerReady T hT w g :=
  originalProtectedFieldEulerPairTarget_holds

end Poincare4D.ActualOriginalProtectedFieldEuler
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerFromReadyTarget_holds
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairTarget_holds
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerForgetTarget_holds
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairForgetTarget_holds
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.original_protected_field_euler_ready_literal
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.original_protected_field_euler_pair_literal
