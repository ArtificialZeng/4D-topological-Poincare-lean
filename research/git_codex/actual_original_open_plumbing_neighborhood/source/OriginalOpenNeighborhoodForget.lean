import OriginalOpenNeighborhoodMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpenNeighborhood
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalResidualNormalTubes

/-- SAME full witnesses and finite packet/collar H; forget ONLY new cell-interior and physical OPEN-neighborhood certificates.
The old Nonempty localization certificate uses that SAME explicit L. -/
theorem originalOpenNeighborhoodCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalOpenNeighborhoodCapReady T hT w g) :
    ActualOriginalTubeWindows.OriginalTubeWindowCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases h with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,J,Jc,hSameMixed,hSameG,hJointAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal,hFoot,hProduct,hCell,hCollar,B,H,W,L,_hNeighborhood⟩
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,J,Jc,hSameMixed,hSameG,hJointAvoid,hWhole,hResidual,hSource,hModel,D,hOverlaps,hNormal,hFoot,hProduct,hCell,hCollar,B,H,W,⟨L⟩⟩

theorem originalOpenNeighborhoodCapPair_forget (h : originalOpenNeighborhoodPairTarget) :
    ActualOriginalTubeWindows.originalTubeWindowPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalOpenNeighborhoodCapReady_forget T hT w g hReady⟩

end Poincare4D.ActualOriginalOpenNeighborhood
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.originalOpenNeighborhoodCapReady_forget
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.originalOpenNeighborhoodCapPair_forget
