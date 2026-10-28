import OriginalTransverseCapMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMixedTransversality
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas.Incoming

/-- The stronger cap retains ALL previous fields with the SAME three witnesses;
no formerly required marked-boundary or relative-control clause is discarded. -/
theorem originalTransverseCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalTransverseCapReady T hT w g) :
    ActualOriginalImmersionCapPair.OriginalCapReady T hT w g := by
  rcases h with ⟨d0,cap,a,h⟩
  refine ⟨d0,cap,a,?_⟩
  tauto

end Poincare4D.ActualOriginalMixedTransversality
#print axioms Poincare4D.ActualOriginalMixedTransversality.originalTransverseCapReady_forget
