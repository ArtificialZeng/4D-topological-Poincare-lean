import OriginalSameCapRealizedReadyTarget
import OriginalSameCapCompatibleCore
import RealizedCutInsideOpenCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapCompatibleRealization
open ActualOriginalSupportedWholeImageSDR ActualSupportedTwoStageSDR
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility ActualRealizedPlumbingCut ActualPlumbingCutPresentation
open ActualRealizedCutCallerConfinement ActualSupportedOpenUnionHomotopy
open ActualOriginalSupportedOverlap ActualSupportedCrossOverlapScaling ActualSupportedInnerEndpointCollars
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
theorem originalSameCapRealizedFromReadyTarget_holds : originalSameCapRealizedFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal,hFoot,hProduct,hCell,hCollar,B,H,W,L,N,G,R,K,P,hNative,hCross,hKFoot,Qiso,A,hEndpoint,E,M,hLoc,Cx,Cs,hInner,hSDR⟩
  obtain ⟨sdr⟩ := hSDR
  obtain ⟨Pcap,⟨Gcap⟩⟩ := produce_same_cap_compatible_packet cap hcap hcapRank
    (fun z _ => hcapInt z) hcapT hcapN hself hinv hdouble hClean
  let U := supportedOpenUnion D B H Qiso A.aggregate
    sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho
  have hCapU : cap '' closedBall (0:ℂ) 1 ⊆ U := fun _ hq =>
    sdr.core_subset (Or.inl hq)
  have hCut := realizedCutInsideOpenTarget_holds _ cap (closedBall (0:ℂ) 1)
    (isCompact_closedBall _ _) Pcap Gcap U sdr.domain_open hCapU
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal,hFoot,hProduct,hCell,hCollar,B,H,W,L,N,G,R,K,P,hNative,hCross,hKFoot,Qiso,A,hEndpoint,E,M,hLoc,Cx,Cs,hInner,⟨sdr⟩,sdr,Pcap,Gcap,hCut⟩

end Poincare4D.ActualOriginalSameCapCompatibleRealization
#print axioms Poincare4D.ActualOriginalSameCapCompatibleRealization.originalSameCapRealizedFromReadyTarget_holds
