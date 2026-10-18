import DS005
import AnchoredTubeGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # DS-006: interior tube growth

Given an existing regular ray chart `r`, the old-cell chart
`u x = r.F (Real.exp ((e x).1), (e x).2)` has range exactly the **interior** of `r`'s tube
(`r.F '' {q | 0 < q.1}`), so the DS-005 contractible-cell engulfing producer applies with
`j = r.F ∘ e` and its engulfing conclusion transports into the **new tube**
`(r.ambientExtend H).tube = H '' r.tube` — the target genuinely enters the grown tube.
-/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The exponential chart through the tube: `u(x) = r.F (exp (e x).1, (e x).2)`. -/
noncomputable def expu (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    EuclideanSpace ℝ (Fin 4) → M :=
  fun x => r.F (Real.exp (e x).1, (e x).2)

/-- The range of the exponential chart is exactly the positive half-space image. -/
theorem expu_range (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    Set.range (expu r e) = r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(Real.exp (e x).1, (e x).2), Real.exp_pos _, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨e.symm (Real.log q.1, q.2), ?_⟩
    simp only [expu]
    rw [Homeomorph.apply_symm_apply]
    exact congrArg (fun t => r.F (t, q.2)) (Real.exp_log hq)

/-- The exponential chart is an open embedding. -/
theorem expu_openEmbedding (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    Topology.IsOpenEmbedding (expu r e) := by
  have hφ : Topology.IsOpenEmbedding (Prod.map Real.exp id :
      (ℝ × EuclideanSpace ℝ (Fin 3)) → (ℝ × EuclideanSpace ℝ (Fin 3))) :=
    Real.isOpenEmbedding_exp.prodMap Topology.IsOpenEmbedding.id
  have he : Topology.IsOpenEmbedding (⇑e) := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact e.continuous
    · exact e.injective
    · exact e.isOpenMap
  have h : expu r e = r.F ∘ (Prod.map Real.exp id) ∘ ⇑e := rfl
  rw [h]
  exact (r.openEmbedding.comp hφ).comp he

/-- The positive half-space image lies in the tube (which is the closed half-space image). -/
theorem expu_range_subset_tube (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    Set.range (expu r e) ⊆ r.tube := by
  rw [expu_range, RegularRayChart.tube]
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨⟨q, by simpa [LashofTubeAssembly.HalfSpace] using le_of_lt hq⟩, rfl⟩

section Main

variable [ContractibleSpace M]

/-- **DS-006 interior tube growth.**  For an existing regular ray chart `r`, a compact
protected set `C` inside the tube's interior, and the finite 1-complex `K`, the DS-005
contractible-cell engulfing producer yields an ambient homeomorphism `H` fixing `C` such that
the target `(r.F ∘ e) '' K.space` enters the **new tube** `(r.ambientExtend H).tube`, with
compact moved closure. -/
theorem exists_interior_tube_growth (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {C : Set M} (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      (r.F ∘ ⇑e) '' K.space ⊆ (r.ambientExtend H).tube ∧
      IsCompact (closure {x : M | H x ≠ x}) := by
  have hu : Topology.IsOpenEmbedding (expu r e) := expu_openEmbedding r e
  have hCu : C ⊆ Set.range (expu r e) := by
    rw [expu_range]
    exact hCint
  have hj : Topology.IsOpenEmbedding (r.F ∘ ⇑e) := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact r.openEmbedding.continuous.comp e.continuous
    · exact r.openEmbedding.injective.comp e.injective
    · exact r.openEmbedding.isOpenMap.comp e.isOpenMap
  obtain ⟨H, hfix, hKengulf, hcomp⟩ :=
    DSCellEngulfing.exists_contractible_cell_engulfing_retaining_compact
      (M := M) (u := expu r e) (j := r.F ∘ ⇑e) hu hj hC hCu K hK hdim
  refine ⟨H, hfix, ?_, hcomp⟩
  rw [RegularRayChart.ambientExtend_tube]
  exact hKengulf.trans (Set.image_mono (expu_range_subset_tube r e))

end Main

end DSInteriorGrowth
