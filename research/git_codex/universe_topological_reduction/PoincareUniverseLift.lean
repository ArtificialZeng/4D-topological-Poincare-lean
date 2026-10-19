import ShrinkChartedTransfer
import Poincare4D.BasicTopology

noncomputable section

open scoped ContinuousMap

namespace Poincare4D.UniverseTopologicalReduction

universe u

/-- The exact original benchmark hypotheses force model-smallness in every universe. -/
theorem homotopySphere4_small {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euclidean4 M] (h : M ≃ₕ Sphere4) : Small.{0} M := by
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  exact compactChartedSpace_small Euclidean4 M

/-- Lift any actual Type0 proof of the original topological Poincare statement.
The unsolved proof is an explicit function parameter. No compactness or deep theorem
is inserted into the original benchmark hypotheses. -/
theorem poincare4d_of_type0
    (solve : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace Euclidean4 N], (N ≃ₕ Sphere4) → Nonempty (N ≃ₜ Sphere4))
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euclidean4 M] (h : M ≃ₕ Sphere4) :
    Nonempty (M ≃ₜ Sphere4) := by
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  exact lift_compact_charted_homeomorph Euclidean4 Sphere4 solve h

end Poincare4D.UniverseTopologicalReduction
