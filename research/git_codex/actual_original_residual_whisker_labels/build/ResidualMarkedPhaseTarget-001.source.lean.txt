import OriginalResidualWhiskerTarget

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualIncomingJointCollar (phase)

/-- The marked annular chart trace winds once and contracts as a based loop
in the original incoming space. -/
def residualMarkedPhaseTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (i : Vertex T 1),
    letI := lChartedSpace (ieFamily T i)
    letI := lIsManifold (ieFamily T i)
    ∀ (k : Fin (T.kinkCount 1 i)) (α β : Circle) (ρ φ : C(unitInterval,ℝ)),
      (∀ t, |ρ t - 1| < TorusNeighborhood.collarWidth/2) →
      ρ 0 = ρ 1 → φ 0 = 0 → φ 1 = 2*Real.pi →
      let c := ieMarkedChart T i hT k
      let x := c (ρ 0 • (α:ℂ),(β:ℂ))
      ∃ P : Path x x,
        (∀ t, P t = c (ρ t • (α:ℂ),(β:ℂ)*phase (φ t))) ∧
        P.Homotopic (Path.refl x)

end Poincare4D.ActualOriginalResidualWhiskerLabels
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.residualMarkedPhaseTarget
