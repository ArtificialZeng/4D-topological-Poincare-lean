import OriginalResidualNormalTubeTarget
import DisjointResidualTubeCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalResidualNormalTubes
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

/-- Full ORIGINAL F/g witness supplies opposing rank/interiority. Only the
ORIGINAL whole disks are made contractible, never the punctured residuals. -/
theorem originalResidualTubesFromWitnessTarget_holds : originalResidualTubesFromWitnessTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g hWitness hReady
  have hShape := hWitness
  rcases hShape with ⟨_hF,_hGlue,_hRange,hg,hRankG,hIntG,_hCont,_hRest⟩
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole,hResidual,hSource,hModel⟩
  have hr : 0<r := (FiniteKinkPorts.outerRadius_pos _).trans hrLo
  have : ContractibleSpace (closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,mem_closedBall_self (by norm_num)⟩
  have : ContractibleSpace (closedBall (0:ℂ) r) :=
    (convex_closedBall (0:ℂ) r).contractibleSpace ⟨0,mem_closedBall_self hr.le⟩
  have hSub : closedBall (0:ℂ) r⊆(OriginalExpandedDisk T w : Set ℂ) :=
    closedBall_subset_closedBall hrHi.le
  have hTubes := residualTubePairTarget_holds (ieSet T (T.children 1 w).1)
    cap g hcap hg (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r)
    (isCompact_closedBall _ _) (isCompact_closedBall _ _) hcapRank
    (fun z hz => hRankG z (hSub hz)) (fun z _ => hcapInt z) (fun z _ => hIntG z) Jc
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole,hResidual,hSource,hModel,hTubes⟩

end Poincare4D.ActualOriginalResidualNormalTubes
#print axioms Poincare4D.ActualOriginalResidualNormalTubes.originalResidualTubesFromWitnessTarget_holds
