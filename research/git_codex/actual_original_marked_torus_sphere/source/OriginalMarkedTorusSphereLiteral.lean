import OriginalMarkedTorusSphereTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalMarkedTorusSphere
open DifferentialGeometry.Topology (CellBoundary)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

theorem originalMarkedTorusSphereTarget_literal :
    originalMarkedTorusSphereTarget ↔
  (∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ qT : CellBoundary 3 → ieSet T (T.children 1 w).1,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) ∞ qT ∧
      Set.range qT =
        (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv ''
          {z : ℂ × ℂ | ‖z.1‖ = 1 ∧ ‖z.2‖ = 1}) := Iff.rfl

end Poincare4D.ActualOriginalMarkedTorusSphere

#print axioms Poincare4D.ActualOriginalMarkedTorusSphere.originalMarkedTorusSphereTarget_literal
