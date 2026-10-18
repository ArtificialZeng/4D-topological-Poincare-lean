import Fixed

/-! # DS-007: one-step growth for an arbitrary original open embedding

Generalizes the DS-006 one-step: the target is `j '' K.space` for an **arbitrary** original open
embedding `j : E4 → M`, and the conclusion lands in the **new positive half-space image**
`(r.ambientExtend H).F '' {q | 0 < q.1}` — the stronger interior conclusion supplied by DS-005
with `u := expu r e` (whose exact range is `r.F '' {q | 0 < q.1}`).  No premise places either
target in `C` or in the old tube. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **Generalized one-step growth**: arbitrary original open embedding target, interior output. -/
theorem exists_one_step_growth (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {C : Set M} (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})
    (j : EuclideanSpace ℝ (Fin 4) → M) (hj : Topology.IsOpenEmbedding j)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      j '' K.space ⊆ (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      IsCompact (closure {x : M | H x ≠ x}) := by
  have hu : Topology.IsOpenEmbedding (expu r e) := expu_openEmbedding r e
  have hBU : C ⊆ Set.range (expu r e) := by
    rw [expu_range]
    exact hCint
  obtain ⟨H, hfix, hKengulf, hcomp⟩ :=
    DSCellEngulfing.exists_contractible_cell_engulfing_retaining_compact
      (M := M) (u := expu r e) (j := j) hu hj hC hBU K hK hdim
  refine ⟨H, hfix, ?_, hcomp⟩
  rw [expu_range] at hKengulf
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hKengulf hy
  obtain ⟨q, hq, rfl⟩ := hz
  exact ⟨q, hq, hzy⟩

end DSInteriorGrowth
