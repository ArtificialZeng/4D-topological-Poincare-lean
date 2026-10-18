import Nonvac

/-! # DS-007: fixed second-vertex specialization of the DS-006 non-vacuity

Codex's final review left `fixed_vertex_specialization_pending: true`.  This file specializes the
DS-006 non-vacuity at the concrete second vertex `v₁ = e.symm (-2, 0)`, with the distinctness
proved from injectivity and no new premises.  The frozen DS-006 source is untouched. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- The fixed distinctness of the two concrete vertices. -/
theorem edgeNe_fixed (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3))) ≠ e.symm (-2, (0 : EuclideanSpace ℝ (Fin 3))) := by
  intro h
  have h' : ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) = ((-2 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) :=
    e.symm.injective h
  simp only [Prod.mk.injEq] at h'
  norm_num at h'

/-- **Fixed second vertex**: the DS-006 non-vacuity at `v₁ = e.symm (-2, 0)`. -/
theorem growth_nonidentity_fixed (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {C : Set M} (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      (r.F ∘ ⇑e) '' (edgeComplexAt (edgeNe_fixed e)).space ⊆ (r.ambientExtend H).tube ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∈ (r.ambientExtend H).tube) ∧
      (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∉ r.tube) ∧
      H ≠ Homeomorph.refl M :=
  growth_nonidentity r e hC hCint (e.symm (-2, (0 : EuclideanSpace ℝ (Fin 3)))) (edgeNe_fixed e)

end DSInteriorGrowth
