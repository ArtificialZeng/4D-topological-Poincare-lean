import LocalCompactMain
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPositiveTimeCylinderCover
open Set Metric Function Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)

/-- Every point of the original positive-time circle cylinder, including both
angular junctions, lies in finitely many compact global smooth plane images.
No smoothness of the original whole cylinder or successful-cover input. -/
def positiveTimeCylinderCoverTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2) (ε : ℝ), 0 < ε →
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ n : ℕ, ∃ e : Fin n → ℂ → ieSet T (T.children 1 w).1,
    ∃ K : Fin n → Set ℂ,
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧
      (∀ i, IsCompact (K i)) ∧
      ∀ (t : I), ε ≤ (t : ℝ) → ∀ ht : (t : ℝ) ≤ t₁, ∀ y,
        truncC3Map T w (Sum.inr ⟨(t, y), ht⟩) ∈ ⋃ i, e i '' K i
end Poincare4D.ActualPositiveTimeCylinderCover
#print axioms Poincare4D.ActualPositiveTimeCylinderCover.positiveTimeCylinderCoverTarget
