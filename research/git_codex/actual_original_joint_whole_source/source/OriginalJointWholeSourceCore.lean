import OriginalJointWholeSourceTarget
import JointWholeSourceLaws

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalJointWholeSource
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

/-- Actual cut C is compact; the full WHOLE-union recognition producer acts on
SAME original maps/r and old joint J. Old mixed/g-self records remain literal. -/
theorem originalWholeSourceCapFromReadyTarget_holds : originalWholeSourceCapFromReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hg hReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,hOldJoint⟩
  obtain ⟨J⟩ := hOldJoint
  obtain ⟨Jc,hSameMixed,hSameG,_hTrace,hCapAvoid,hWhole⟩ := jointWholeSourceTarget_holds
    (ieSet T (T.children 1 w).1) cap g hcap hg (closedBall (0:ℂ) 1)
    (closedBall (0:ℂ) r) (isCompact_closedBall _ _) J
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole⟩

end Poincare4D.ActualOriginalJointWholeSource
#print axioms Poincare4D.ActualOriginalJointWholeSource.originalWholeSourceCapFromReadyTarget_holds
