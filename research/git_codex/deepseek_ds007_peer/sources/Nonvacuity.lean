import TwoStep

/-! # DS-007: non-vacuity at the concrete edge

Specializes one target to the concrete edge containing `r.F (-1, 0)` with second vertex
`e.symm (-2, 0)` (distinctness from injectivity), and derives `H ≠ identity` with no new
membership or distinctness premise: the point lands in the new interior, so a hypothetical
identity would put it inside the old tube, contradicting `r.F`'s injectivity. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **DS-007 non-vacuity**. -/
theorem retained_new_target_nonidentity (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    ∃ H : M ≃ₜ M,
      ((r.F ∘ ⇑e) '' (edgeComplexAt (edgeNe_fixed e)).space ∪
        (r.F ∘ ⇑e) '' (edgeComplexAt (edgeNe_fixed e)).space) ⊆
        (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∈
        (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}) ∧
      (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∉ r.tube) ∧
      H ≠ Homeomorph.refl M := by
  have hC : IsCompact (∅ : Set M) := isCompact_empty
  have hCint : (∅ : Set M) ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} :=
    empty_subset _
  have hj : Topology.IsOpenEmbedding (r.F ∘ ⇑e) :=
    Topology.IsOpenEmbedding.comp r.openEmbedding e.isOpenEmbedding
  obtain ⟨H, -, htarget, hcomp⟩ :=
    exists_retained_new_target_growth r e hC hCint
      (r.F ∘ ⇑e) (r.F ∘ ⇑e) hj hj
      (edgeComplexAt (edgeNe_fixed e)) (edgeComplexAt (edgeNe_fixed e))
      (edgeComplexAt_faces_finite (edgeNe_fixed e)) (edgeComplexAt_card_le_two (edgeNe_fixed e))
      (edgeComplexAt_faces_finite (edgeNe_fixed e)) (edgeComplexAt_card_le_two (edgeNe_fixed e))
  have hmemb : (r.F ∘ ⇑e) (e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3)))) ∈
      (r.F ∘ ⇑e) '' (edgeComplexAt (edgeNe_fixed e)).space :=
    ⟨e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3))), left_mem_edgeComplexAt_space (edgeNe_fixed e), rfl⟩
  have hpoint : (r.F ∘ ⇑e) (e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3)))) =
      r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) := by simp
  have hnew : r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∈
      (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := by
    rw [← hpoint]
    exact htarget (Or.inl hmemb)
  refine ⟨H, htarget, hcomp, hnew, RF_neg_one_notMem_tube r, ?_⟩
  intro hid
  rw [hid] at hnew
  have himg : (r.ambientExtend (Homeomorph.refl M)).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}
      ⊆ r.tube := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact ⟨⟨q, by simpa [LashofTubeAssembly.HalfSpace] using le_of_lt hq⟩, rfl⟩
  exact RF_neg_one_notMem_tube r (himg hnew)

end DSInteriorGrowth
