import OriginalResidualBoundaryMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalResidualBoundary
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalJointResidual

/-- SAME witnesses/r/Qc and every old field; forget ONLY the boundary overlap
record. No rechoice or existence-only replacement of original data. -/
theorem originalResidualBoundaryCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalResidualBoundaryCapReady T hT w g) :
    OriginalResidualCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases h with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,J,Jc,hSameMixed,hSameG,hJointAvoid,hWhole,hResidual,_hSource,_hModel⟩
  exact ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,Qc,hCutRec,hFeet,hPairEq,J,Jc,hSameMixed,hSameG,hJointAvoid,hWhole,hResidual⟩

theorem originalResidualBoundaryCapPair_forget (h : originalResidualBoundaryCapPairTarget) :
    originalResidualCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalResidualBoundaryCapReady_forget T hT w g hReady⟩

end Poincare4D.ActualOriginalResidualBoundary
#print axioms Poincare4D.ActualOriginalResidualBoundary.originalResidualBoundaryCapReady_forget
#print axioms Poincare4D.ActualOriginalResidualBoundary.originalResidualBoundaryCapPair_forget
