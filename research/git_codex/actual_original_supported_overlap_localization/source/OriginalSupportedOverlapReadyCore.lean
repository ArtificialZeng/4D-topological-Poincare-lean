import OriginalSupportedOverlapReadyTarget
import SupportedOverlapLocalizationCore
import SupportedMatchingWindowsMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedOverlap
open ActualOriginalFiniteSupportedKIsotopy ActualSupportedEndpointMatchingWindows
open ActualFootProductIsotopy ActualOriginalSupportedEndpointCollars
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalBoundarySelfCleaning
open ActualOriginalCutOpposingSelfPlumbing ActualOriginalOpposingCleanRadius

open ActualNativeCellCollapse
open ActualNativeNormalLinearization
open ActualCanonicalPatchRebuild
open ActualCanonicalResidualTubes
open ActualOriginalPatchGluing
open ActualOriginalOpenNeighborhood
open ActualOriginalTubeWindows
open ActualOriginalJointPlumbing
open ActualOriginalJointWholeSource
open ActualOriginalJointResidual
open ActualOriginalResidualBoundary
open ActualOriginalResidualNormalTubes
open ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition
open ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct ActualOriginalFootCell ActualOriginalAttachingCollar ActualOriginalFiniteCollars ActualOriginalOpenWindows

/-- SAME selected finite branch packet and disjoint-collar H; all original
witnesses retained, new actual cell/strict-collar collapse certificates supplied. -/
theorem originalSupportedOverlapFromReadyTarget_holds : originalSupportedOverlapFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal,hFoot,hProduct,hCell,hCollar,B,H,W,L,N,G,R,K,P,hNative,hCross,hKFoot,Qiso,A,hEndpoint⟩
  let E : ∀ i, OriginalSupportedEndpointCollar D B H Qiso A.aggregate A.capRoom A.opposingRoom i :=
    fun i => Classical.choice (hEndpoint i)
  obtain ⟨M⟩ := supportedEndpointMatchingWindowsDefaultTarget_holds _ cap g _ _ Jc D B H Qiso
    A.aggregate A.capRoom A.opposingRoom E
  obtain ⟨Loc⟩ := supportedOverlapLocalizationTarget_holds _ cap g _ _ Jc D B H Qiso
    A.aggregate A.capRoom A.opposingRoom E (fun i => (E i).eps) (fun i => (E i).eta) M hResidual hSource
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal,hFoot,hProduct,hCell,hCollar,B,H,W,L,N,G,R,K,P,hNative,hCross,hKFoot,Qiso,A,hEndpoint,E,M,⟨Loc⟩⟩

end Poincare4D.ActualOriginalSupportedOverlap
#print axioms Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapFromReadyTarget_holds
