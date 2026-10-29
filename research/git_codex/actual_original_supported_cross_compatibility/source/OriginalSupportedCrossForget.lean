import OriginalSupportedCrossMain
import OriginalSupportedCrossForgetTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedCrossCompatibility
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalResidualNormalTubes

/-- SAME full witnesses and finite packet/collar H; forget ONLY new cell/collar collapse records; retain all native linearizations.
The old rebuilt marked neighborhood uses SAME explicit K and P. -/
theorem originalSupportedCrossForgetTarget_holds : originalSupportedCrossForgetTarget := by
  intro T hT w g h
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases h with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,J,Jc,hSameMixed,hSameG,hJointAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal,hFoot,hProduct,hCell,hCollar,B,H,W,L,N,G,R,K,P,hNative,hCross,hKFoot,Qiso,A,hEndpoint,E,M,hLoc,_Cx,_Cs,_hInner⟩
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,J,Jc,hSameMixed,hSameG,hJointAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal,hFoot,hProduct,hCell,hCollar,B,H,W,L,N,G,R,K,P,hNative,hCross,hKFoot,Qiso,A,hEndpoint,E,M,hLoc⟩

theorem originalSupportedCrossPairForgetTarget_holds : originalSupportedCrossPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalSupportedCrossForgetTarget_holds T hT w g hReady⟩

end Poincare4D.ActualOriginalSupportedCrossCompatibility
#print axioms Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossForgetTarget_holds
#print axioms Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairForgetTarget_holds
