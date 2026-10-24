import PositiveCylinderCore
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

/-- Literal frozen consumer, including the entire original circle. -/
theorem positiveTimeCylinderCover_raw :
  ∀ (T : LevelTree) (w : Vertex T 2) (ε : ℝ), 0 < ε →
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ n : ℕ, ∃ e : Fin n → ℂ → ieSet T (T.children 1 w).1,
    ∃ K : Fin n → Set ℂ,
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧
      (∀ i, IsCompact (K i)) ∧
      ∀ (t : I), ε ≤ (t : ℝ) → ∀ ht : (t : ℝ) ≤ t₁, ∀ y,
        truncC3Map T w (Sum.inr ⟨(t, y), ht⟩) ∈ ⋃ i, e i '' K i := positiveTimeCylinderCoverTarget_holds

/-- The domain is nonempty whenever the positive lower bound is below t1. -/
theorem positiveTimeDomain_nonempty (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ t₁) :
    ∃ t : I, ε ≤ (t:ℝ) ∧ (t:ℝ) ≤ t₁ := by
  have ht : ε ∈ I := ⟨hε.le, hε1.trans (by norm_num [t₁])⟩
  exact ⟨⟨ε,ht⟩,le_refl _,hε1⟩
end Poincare4D.ActualPositiveTimeCylinderCover
#print axioms Poincare4D.ActualPositiveTimeCylinderCover.positiveTimeCylinderCoverTarget_holds
#print axioms Poincare4D.ActualPositiveTimeCylinderCover.positiveTimeCylinderCover_raw
