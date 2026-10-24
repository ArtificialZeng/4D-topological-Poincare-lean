import SeamHomeomorphCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3OutsideSeamHomeomorph
open Set Metric Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk)
open ActualC3OutsideSeamSource

theorem seamSourceChartTarget_holds : seamSourceChartTarget := by
  intro T w
  exact ⟨seamChart T w,seamChart_source T w,seamChart_target T w,fun _ hx => seamChart_value T w hx⟩

theorem seamHomeomorphTarget_holds : seamHomeomorphTarget := seamSourceChartTarget_holds

/-- Literal original source chart contract, with exact full source and target. -/
theorem seamSourceChart_raw :
  ∀ (T : LevelTree) (w : Vertex T 2),
    ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
      ψ.source = sourceBox ∧ ψ.target = targetSet T w ∧
      (∀ x ∈ ψ.source, (ψ x : ℂ) = sourceMap (T.kinkCount 2 w) x) := seamSourceChartTarget_holds

/-- The coordinate domain genuinely includes the seam and points on BOTH sides. -/
theorem seamChart_both_sides (T : LevelTree) (w : Vertex T 2) :
    ((-1/128,3/4) : ℝ × ℝ) ∈ (seamChart T w).source ∧
    ((0,3/4) : ℝ × ℝ) ∈ (seamChart T w).source ∧
    ((1/128,3/4) : ℝ × ℝ) ∈ (seamChart T w).source := by
  rw [seamChart_source]
  norm_num [sourceBox]

/-- The central chart point lies on the original time-zero circle of radius R. -/
theorem seamChart_zero_norm (T : LevelTree) (w : Vertex T 2) :
    ‖(seamChart T w (0,3/4) : ℂ)‖ = FiniteKinkPorts.outerRadius (T.kinkCount 2 w) := by
  have hx := (seamChart_both_sides T w).2.1
  rw [seamChart_value T w hx,sourceMap_norm _ (seamChart_source T w ▸ hx)]
  simp [radius]

end Poincare4D.ActualC3OutsideSeamHomeomorph
#print axioms Poincare4D.ActualC3OutsideSeamHomeomorph.seamSourceChartTarget_holds
#print axioms Poincare4D.ActualC3OutsideSeamHomeomorph.seamSourceChart_raw
#print axioms Poincare4D.ActualC3OutsideSeamHomeomorph.seamChart_zero_norm
