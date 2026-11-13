import Row3Caps

noncomputable section
set_option autoImplicit false
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- A7. The auxiliary row-3 nullhomotopy-data output under exactly the frozen hypothesis. -/
theorem row3OutputTarget_holds : row3OutputTarget := by
  intro T hT
  exact ⟨{
    filling := fun v => Classical.choice (secondMeridianFilling_of_lowNonterminal T hT v)
    torus := row3Torus T
    torus_eq := fun _ _ _ => rfl
    compression := row3Compression T hT
    dualCap := row3DualCap T hT
    dualCap_boundary := row3DualCap_boundary T hT }⟩
end Poincare4D.Thm51Rows34
