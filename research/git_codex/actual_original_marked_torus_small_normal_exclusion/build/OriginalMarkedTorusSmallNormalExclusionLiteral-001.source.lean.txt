import OriginalMarkedTorusSmallNormalExclusionTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (JFour)

/-- The exact original torus and all three normal coordinates, written out. -/
def originalMarkedTorusSmallNormalExclusionLiteral : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (A : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞)
      (ε : ℝ), 0 < ε →
      ∃ n : Fin 3 → ℝ, ‖((⟨0,n 0⟩ : ℂ),(⟨n 1,n 2⟩ : ℂ))‖ < ε ∧
        ∀ x ∈ A.source,
          A x ∈ (ieMarkedChart T v hT j).toPartialEquiv '' {q : ℂ × ℂ | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1} →
          ![x.1.im,x.2.re,x.2.im] ≠ n

theorem originalMarkedTorusSmallNormalExclusionTarget_eq_literal :
    originalMarkedTorusSmallNormalExclusionTarget = originalMarkedTorusSmallNormalExclusionLiteral :=
  rfl

end Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion

#print axioms Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion.originalMarkedTorusSmallNormalExclusionTarget_eq_literal
