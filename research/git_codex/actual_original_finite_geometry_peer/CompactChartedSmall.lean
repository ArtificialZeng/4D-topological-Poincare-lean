import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Basic.Countable.Small
import Mathlib.Logic.Small.Set

noncomputable section

open Set

namespace Poincare4D.UniverseTopologicalReduction

universe u v

/-- An actual chart source has no larger universe size than the model. -/
theorem chartSource_small {H : Type v} {M : Type u}
    [TopologicalSpace H] [TopologicalSpace M]
    (e : OpenPartialHomeomorph M H) : Small.{v} e.source := by
  apply small_of_injective (f := fun x : e.source => e x)
  intro x y hxy
  exact Subtype.ext (e.injOn x.property y.property hxy)

/-- Compactness reduces the atlas to finitely many model-small chart sources. -/
theorem compactChartedSpace_small (H : Type v) (M : Type u)
    [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [CompactSpace M] : Small.{v} M := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source)
    (by intro x _; exact mem_iUnion.mpr ⟨x, mem_chart_source H x⟩)
  let : ∀ i : s, Small.{v} ((chartAt H i.val).source) :=
    fun i => chartSource_small (chartAt H i.val)
  have hcover : (⋃ i : s, (chartAt H i.val).source) = (univ : Set M) := by
    apply eq_univ_of_forall
    intro x
    have hx := hs (mem_univ x)
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  have : Small.{v} (univ : Set M) := by
    rw [← hcover]
    infer_instance
  exact small_univ_iff.mp inferInstance

end Poincare4D.UniverseTopologicalReduction
