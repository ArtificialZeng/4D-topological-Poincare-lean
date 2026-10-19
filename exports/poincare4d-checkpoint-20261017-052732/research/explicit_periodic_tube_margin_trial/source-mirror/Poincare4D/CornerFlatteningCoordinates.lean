import Poincare4D.OpenCoordinateComparison
import Poincare4D.CutSeamCornerFlat

/-! The actual open partial change from full original seam parameters to
the proved corner-flattening coordinates. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamEdgeChart
open Set Metric Topology
open CutSeamCornerFlat

def cornerComparison (δ : ℝ) (hδ : 0 < δ) (c : ℝ) :
    OpenPartialHomeomorph Spatial Spatial := by
  letI : Nonempty (Source δ) := ⟨center δ hδ⟩
  exact OpenCoordinateComparison.comparison (parameterMap δ c) (flatMap δ)
    (isOpenEmbedding_parameterMap δ c) (isOpenEmbedding_flatMap δ)

theorem cornerComparison_source (δ : ℝ) (hδ : 0 < δ) (c : ℝ) :
    (cornerComparison δ hδ c).source = range (parameterMap δ c) := by
  let : Nonempty (Source δ) := ⟨center δ hδ⟩
  exact OpenCoordinateComparison.comparison_source _ _ _ _

theorem cornerComparison_apply (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (p : Source δ) :
    cornerComparison δ hδ c (parameterMap δ c p) = flatMap δ p := by
  let : Nonempty (Source δ) := ⟨center δ hδ⟩
  exact OpenCoordinateComparison.comparison_apply _ _ _ _ p

theorem parameterMap_mem_cornerComparison_source (δ : ℝ) (hδ : 0 < δ) (c : ℝ)
    (p : Source δ) : parameterMap δ c p ∈ (cornerComparison δ hδ c).source := by
  rw [cornerComparison_source]
  exact mem_range_self p

theorem cornerComparison_center (δ : ℝ) (hδ : 0 < δ) (c : ℝ) :
    cornerComparison δ hδ c (parameterMap δ c (center δ hδ)) = ((0,0),0) := by
  rw [cornerComparison_apply,flatMap_center]

theorem cornerComparison_nonneg_iff (δ : ℝ) (hδ : 0 < δ) (c : ℝ)
    {p : Spatial} (hp : p ∈ (cornerComparison δ hδ c).source) :
    0 ≤ (cornerComparison δ hδ c p).1.2 ↔
      (1/2:ℝ) ≤ p.1.1 ∨ ‖(p.1.2:ℂ)+Complex.I*(p.2:ℂ)‖ ≤ δ := by
  rw [cornerComparison_source] at hp
  obtain ⟨q,rfl⟩ := hp
  rw [cornerComparison_apply]
  exact flatMap_nonneg_iff δ c q

end Poincare4D.CutSeamEdgeChart
