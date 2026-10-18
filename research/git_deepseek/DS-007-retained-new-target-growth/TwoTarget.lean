import Nonvacuity

/-! # DS-007: two distinct concrete targets retained

A stronger non-vacuity: the two targets are the concrete edges at `e.symm (-1,0)/(-2,0)` and at
`e.symm (-3,0)/(-4,0)`; both original images land in the final interior (the first one retained
after the second step), and `H ≠ id`.  No membership or distinctness premise is added. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

theorem edgeNe_fixed₂ (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    e.symm (-3, (0 : EuclideanSpace ℝ (Fin 3))) ≠ e.symm (-4, (0 : EuclideanSpace ℝ (Fin 3))) := by
  intro h
  have h' : ((-3 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) = ((-4 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) :=
    e.symm.injective h
  simp only [Prod.mk.injEq] at h'
  norm_num at h'

/-- **Two concrete targets retained**, non-identity homeomorphism. -/
theorem retained_two_target_nonidentity (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    ∃ H : M ≃ₜ M,
      ((r.F ∘ ⇑e) '' (edgeComplexAt (edgeNe_fixed e)).space ∪
        (r.F ∘ ⇑e) '' (edgeComplexAt (edgeNe_fixed₂ e)).space) ⊆
        (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∈
        (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}) ∧
      (r.F (-3, (0 : EuclideanSpace ℝ (Fin 3))) ∈
        (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}) ∧
      (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∉ r.tube) ∧
      H ≠ Homeomorph.refl M := by
  have hC : IsCompact (∅ : Set M) := isCompact_empty
  have hCint : (∅ : Set M) ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := empty_subset _
  have hj : Topology.IsOpenEmbedding (r.F ∘ ⇑e) :=
    Topology.IsOpenEmbedding.comp r.openEmbedding e.isOpenEmbedding
  obtain ⟨H, -, htarget, hcomp⟩ :=
    exists_retained_new_target_growth r e hC hCint
      (r.F ∘ ⇑e) (r.F ∘ ⇑e) hj hj
      (edgeComplexAt (edgeNe_fixed e)) (edgeComplexAt (edgeNe_fixed₂ e))
      (edgeComplexAt_faces_finite (edgeNe_fixed e)) (edgeComplexAt_card_le_two (edgeNe_fixed e))
      (edgeComplexAt_faces_finite (edgeNe_fixed₂ e)) (edgeComplexAt_card_le_two (edgeNe_fixed₂ e))
  have hm₁ : (r.F ∘ ⇑e) (e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3)))) ∈
      (r.F ∘ ⇑e) '' (edgeComplexAt (edgeNe_fixed e)).space :=
    ⟨e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3))), left_mem_edgeComplexAt_space (edgeNe_fixed e), rfl⟩
  have hm₂ : (r.F ∘ ⇑e) (e.symm (-3, (0 : EuclideanSpace ℝ (Fin 3)))) ∈
      (r.F ∘ ⇑e) '' (edgeComplexAt (edgeNe_fixed₂ e)).space :=
    ⟨e.symm (-3, (0 : EuclideanSpace ℝ (Fin 3))), left_mem_edgeComplexAt_space (edgeNe_fixed₂ e), rfl⟩
  have hp₁ : (r.F ∘ ⇑e) (e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3)))) =
      r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) := by simp
  have hp₂ : (r.F ∘ ⇑e) (e.symm (-3, (0 : EuclideanSpace ℝ (Fin 3)))) =
      r.F (-3, (0 : EuclideanSpace ℝ (Fin 3))) := by simp
  have hnew₁ : r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∈
      (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := by
    rw [← hp₁]; exact htarget (Or.inl hm₁)
  have hnew₂ : r.F (-3, (0 : EuclideanSpace ℝ (Fin 3))) ∈
      (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := by
    rw [← hp₂]; exact htarget (Or.inr hm₂)
  refine ⟨H, htarget, hcomp, hnew₁, hnew₂, RF_neg_one_notMem_tube r, ?_⟩
  intro hid
  rw [hid] at hnew₁
  have himg : (r.ambientExtend (Homeomorph.refl M)).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}
      ⊆ r.tube := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact ⟨⟨q, by simpa [LashofTubeAssembly.HalfSpace] using le_of_lt hq⟩, rfl⟩
  exact RF_neg_one_notMem_tube r (himg hnew₁)

end DSInteriorGrowth
