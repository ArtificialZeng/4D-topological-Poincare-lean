import Poincare4D.BasicTopology
import Poincare4D.Endpoints

/-!
# An exact reduction of the original four-dimensional benchmark

Compactness is derived from the original hypotheses, rather than supplied as
an additional assumption. Consequently the equivalence below has exactly the
benchmark's manifold and homotopy-equivalence hypotheses.

The right-hand side remains unproved. In particular this module is not a
completed proof of `poincare_4d_topological`.
-/

open scoped ContinuousMap
open Set

namespace Poincare4D

universe u

/-- Under the exact benchmark hypotheses, a Euclidean puncture is equivalent
to the requested homeomorphism. Both implications are proved here. -/
theorem poincare4d_iff_euclidean_puncture
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euclidean4 M] (h : M ≃ₕ Sphere4) :
    Nonempty (M ≃ₜ Sphere4) ↔
      ∃ p : M, Nonempty (({p}ᶜ : Set M) ≃ₜ Euclidean4) := by
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  exact nonempty_homeomorph_sphere_iff_euclidean_puncture

end Poincare4D
