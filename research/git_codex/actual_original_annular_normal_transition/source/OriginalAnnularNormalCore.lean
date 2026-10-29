import OriginalAnnularNormalTarget
import AnnularNativeComparisonCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalAnnularNormalTransition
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

/-- EVERY selected original overlap retains its SAME H/chart/width/radius. -/
theorem all_original_normal_transitions {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
    (D : ResidualTubePair cap g S C J) : AllOriginalNormalTransitions D := by
  refine ⟨?_,?_,?_⟩
  · intro p
    exact ⟨fun A => ⟨actualAnnularNormalTransition A,actual_native_normal_comparison A⟩,
      fun A => ⟨actualAnnularNormalTransition A,actual_native_normal_comparison A⟩⟩
  · intro q
    exact ⟨fun A => ⟨actualAnnularNormalTransition A,actual_native_normal_comparison A⟩,
      fun A => ⟨actualAnnularNormalTransition A,actual_native_normal_comparison A⟩⟩
  · intro q
    exact ⟨fun A => ⟨actualAnnularNormalTransition A,actual_native_normal_comparison A⟩,
      fun A => ⟨actualAnnularNormalTransition A,actual_native_normal_comparison A⟩⟩

/-- SAME actual tube pair/model/radii/source markings. Every circle containment
needed by the generic overlap producer is supplied from old ACTUAL boundary data. -/
theorem originalAnnularNormalFromReadyTarget_holds : originalAnnularNormalFromReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps⟩
  have hNormal := all_original_normal_transitions D
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,
    J,Jc,hSameMixed,hSameG,hCapAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal⟩

end Poincare4D.ActualOriginalAnnularNormalTransition
#print axioms Poincare4D.ActualOriginalAnnularNormalTransition.originalAnnularNormalFromReadyTarget_holds
