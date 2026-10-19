import LocallyFiniteComposition
import TwoStep

/-! # DS-007: monotonicity of the growth

If a homeomorphism's support is disjoint from the old interior `r.F '' {q | 0 < q.1}`, then the
old interior is contained in the new chart's interior — the tube grows monotonically.  This is
the natural invariant for chaining growth steps whose moves avoid the already-established tube.
(The *iterated* form needs the hypothesis relative to each intermediate interior, not the
original one, so it is not stated here.) -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily
open SupportComposition

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **Growth monotonicity**: a move supported away from the old interior preserves it. -/
theorem interior_subset_ambientExtend_interior (r : RegularRayChart M 3) (H : M ≃ₜ M)
    (hdisj : Disjoint (support H) (r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})) :
    r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ⊆
      (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := by
  intro x hx
  have hfix : H x = x := by
    by_contra hne
    exact (Set.disjoint_left.mp hdisj hne) hx
  obtain ⟨q, hq, hqeq⟩ := hx
  refine ⟨q, hq, ?_⟩
  show H (r.F q) = x
  rw [hqeq]
  exact hfix

end DSInteriorGrowth
