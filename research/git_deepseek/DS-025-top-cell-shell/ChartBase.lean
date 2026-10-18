import DerivedChartNormBridge

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair LashofNormChartBridge

namespace DSTopCellShell

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The zero-dimensional second factor is a point, so removing it is a homeomorphism. -/
def roundE4Equiv : RoundFactors 4 ≃ₜ E4 :=
  Homeomorph.prodUnique E4 (EuclideanSpace ℝ (Fin 0))

end DSTopCellShell
