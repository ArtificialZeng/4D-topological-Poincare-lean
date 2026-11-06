import OriginalMarkedTorusSphereTarget
import ManifoldArcEuclideanCoordinates

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (JFour)
open ManifoldArcRealization (arcSplitLinear)
open ActualOriginalTorusCompactIncidence (unitTorus)

/-- An arbitrarily small displacement normal to the actual coordinate axis
avoids the whole original marked torus in the same chart. -/
def originalMarkedTorusSmallNormalExclusionTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
    ∀ (A : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞)
      (ε : ℝ), 0 < ε →
      ∃ n : Fin 3 → ℝ, ‖arcSplitLinear.symm (0,n)‖ < ε ∧
        ∀ x ∈ A.source, A x ∈ Qt → (arcSplitLinear x).2 ≠ n

end Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion

#print axioms Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion.originalMarkedTorusSmallNormalExclusionTarget
