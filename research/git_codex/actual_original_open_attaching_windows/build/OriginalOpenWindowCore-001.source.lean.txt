import OriginalOpenWindowTarget
import FiniteAttachingWindowCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpenWindows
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

open ActualOriginalJointPlumbing
open ActualOriginalJointWholeSource
open ActualOriginalJointResidual
open ActualOriginalResidualBoundary
open ActualOriginalResidualNormalTubes
open ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition
open ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct ActualOriginalFootCell ActualOriginalAttachingCollar ActualOriginalFiniteCollars

/-- SAME selected finite branch packet and disjoint-collar H; all original
witnesses retained, new actual SAME-cut window recognition supplied. -/
theorem originalOpenWindowFromReadyTarget_holds : originalOpenWindowFromReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal,hFoot,hProduct,hCell,hCollar,B,hSeparated⟩
  obtain ⟨H⟩ := hSeparated
  have hWindows := finiteAttachingWindowsTarget_holds _ cap g (closedBall (0:ℂ) 1)
    (closedBall (0:ℂ) r) Jc D B H
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal,hFoot,hProduct,hCell,hCollar,B,H,hWindows⟩

end Poincare4D.ActualOriginalOpenWindows
#print axioms Poincare4D.ActualOriginalOpenWindows.originalOpenWindowFromReadyTarget_holds
