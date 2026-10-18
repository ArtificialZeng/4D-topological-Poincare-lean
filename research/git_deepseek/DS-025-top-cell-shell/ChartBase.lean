import DerivedChartNormBridge

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair LashofNormChartBridge

namespace DSTopCellShell

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Removing the zero-dimensional second factor. -/
def roundE4Equiv : RoundFactors 4 ≃ₜ E4 :=
  Homeomorph.prodUnique E4 (EuclideanSpace ℝ (Fin 0))

theorem roundE4Equiv_apply (p : RoundFactors 4) : roundE4Equiv p = p.1 := rfl

theorem roundE4Equiv_symm_apply (y : E4) : roundE4Equiv.symm y = (y, 0) := by
  refine Prod.ext ?_ ?_
  · rfl
  · show ((Homeomorph.prodUnique E4 (EuclideanSpace ℝ (Fin 0))).symm y).2 =
      (0 : EuclideanSpace ℝ (Fin 0))
    rw [Homeomorph.prodUnique_symm_apply_snd]
    exact Subsingleton.elim _ _

end DSTopCellShell
