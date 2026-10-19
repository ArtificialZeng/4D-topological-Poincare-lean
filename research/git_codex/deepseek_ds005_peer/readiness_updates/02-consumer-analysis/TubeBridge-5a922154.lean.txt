import DS005
import AnchoredTubeGeometry

/-! # DS-005 → DS-001: compact-collar extension of a normal-tube chart

The DS-005 compact engulfing homeomorphism, applied with the protected set a **compact** collar
inside the old cell, extends a regular ray chart's tube while fixing that collar.  This is the
compiled bridge between the contractible-cell engulfing producer and the DS-001 normal-tube
machinery (the `ambientExtend`/`collar_subset_ambientExtend_tube` consumer side).
-/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSCellEngulfing

/-- **Compact-collar tube extension** from the DS-005 producer.  Given a regular ray chart `r`,
an identification `e : E4 ≃ₜ ℝ × ℝ³` of the engulfing model with the chart model, an old open
cell `u`, a **compact** collar `C ⊆ range u` that lies in the chart's tube, and the finite
spine `K`, there is an ambient homeomorphism `H` fixing `C` pointwise whose extended chart
`r.ambientExtend H` has its tube still containing `C`, with compact moved closure. -/
theorem tube_collar_extension_of_ds005
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [ContractibleSpace M]
    (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {u : EuclideanSpace ℝ (Fin 4) → M} (hu : Topology.IsOpenEmbedding u)
    {C : Set M} (hC : IsCompact C) (hCu : C ⊆ Set.range u)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) (hCtube : C ⊆ r.tube) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      C ⊆ (r.ambientExtend H).tube ∧
      IsCompact (closure {x : M | H x ≠ x}) := by
  have hj : Topology.IsOpenEmbedding (r.F ∘ ⇑e) := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact r.openEmbedding.continuous.comp e.continuous
    · exact r.openEmbedding.injective.comp e.injective
    · exact r.openEmbedding.isOpenMap.comp e.isOpenMap
  obtain ⟨H, hfix, -, hcomp⟩ :=
    exists_contractible_cell_engulfing_retaining_compact
      (M := M) (u := u) (j := r.F ∘ ⇑e) hu hj hC hCu K hK hdim
  exact ⟨H, hfix, r.collar_subset_ambientExtend_tube H hfix hCtube, hcomp⟩

end DSCellEngulfing
