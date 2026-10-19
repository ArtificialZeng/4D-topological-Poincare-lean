import TwoTarget

/-! # DS-007: the two steps exposed, with genuine movement of the first target

Exposes the intermediate homeomorphisms: `H₁` genuinely engulfs `A₁ = j₁ '' K₁.space` into the
new interior while fixing `C`; `H₂` fixes `C₁ = C ∪ A₁` (hence retains `A₁` pointwise) and
engulfs the ORIGINAL `A₂ = j₂ '' K₂.space`.  The concrete witness shows the first step **moves**
the target point `r.F (-1,0)` — impossible for the identity, unlike the superseded
identity-satisfied iteration statements. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **DS-007 refined**: the two steps exposed. -/
theorem exists_retained_new_target_growth_refined (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {C : Set M} (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})
    (j₁ j₂ : EuclideanSpace ℝ (Fin 4) → M)
    (hj₁ : Topology.IsOpenEmbedding j₁) (hj₂ : Topology.IsOpenEmbedding j₂)
    (K₁ K₂ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (hK₁ : K₁.faces.Finite) (hd₁ : ∀ s ∈ K₁.faces, s.card ≤ 2)
    (hK₂ : K₂.faces.Finite) (hd₂ : ∀ s ∈ K₂.faces, s.card ≤ 2) :
    ∃ (H₁ H₂ : M ≃ₜ M),
      (∀ x ∈ C, H₁ x = x) ∧
      j₁ '' K₁.space ⊆ (r.ambientExtend H₁).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      IsCompact (closure {x : M | H₁ x ≠ x}) ∧
      (∀ x ∈ C ∪ j₁ '' K₁.space, H₂ x = x) ∧
      j₂ '' K₂.space ⊆
        ((r.ambientExtend H₁).ambientExtend H₂).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      IsCompact (closure {x : M | H₂ x ≠ x}) := by
  obtain ⟨H₁, hfix₁, hK₁eng, hcomp₁⟩ :=
    exists_one_step_growth r e hC hCint j₁ hj₁ K₁ hK₁ hd₁
  have hA₁ : IsCompact (j₁ '' K₁.space) :=
    (isCompact_complex_space K₁ hK₁).image hj₁.continuous
  have hC₁ : IsCompact (C ∪ j₁ '' K₁.space) := hC.union hA₁
  have hC₁int : C ∪ j₁ '' K₁.space ⊆
      (r.ambientExtend H₁).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨q, hq, hqeq⟩ := hCint hx
      refine ⟨q, hq, ?_⟩
      show H₁ (r.F q) = x
      rw [hqeq]
      exact hfix₁ x hx
    · exact hK₁eng hx
  obtain ⟨H₂, hfix₂, hK₂eng, hcomp₂⟩ :=
    exists_one_step_growth (r.ambientExtend H₁) e hC₁ hC₁int j₂ hj₂ K₂ hK₂ hd₂
  exact ⟨H₁, H₂, hfix₁, hK₁eng, hcomp₁, hfix₂, hK₂eng, hcomp₂⟩

/-- **Genuine movement witness**: the first step moves the target point `r.F (-1,0)` (which is
in the engulfed concrete edge and outside the old tube), and the second step fixes it; the
composite is not the identity. -/
theorem retained_growth_moves_target (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    ∃ (H₁ H₂ : M ≃ₜ M),
      (r.F ∘ ⇑e) '' (edgeComplexAt (edgeNe_fixed e)).space ⊆
        (r.ambientExtend H₁).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      (H₂ (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3)))) = r.F (-1, (0 : EuclideanSpace ℝ (Fin 3)))) ∧
      (H₁ (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3)))) ≠ r.F (-1, (0 : EuclideanSpace ℝ (Fin 3)))) := by
  obtain ⟨H₁, H₂, -, hK₁eng, -, hfix₂, -, -⟩ :=
    exists_retained_new_target_growth_refined r e
      (C := (∅ : Set M)) isCompact_empty (empty_subset _)
      (r.F ∘ ⇑e) (r.F ∘ ⇑e)
      (Topology.IsOpenEmbedding.comp r.openEmbedding e.isOpenEmbedding)
      (Topology.IsOpenEmbedding.comp r.openEmbedding e.isOpenEmbedding)
      (edgeComplexAt (edgeNe_fixed e)) (edgeComplexAt (edgeNe_fixed e))
      (edgeComplexAt_faces_finite (edgeNe_fixed e)) (edgeComplexAt_card_le_two (edgeNe_fixed e))
      (edgeComplexAt_faces_finite (edgeNe_fixed e)) (edgeComplexAt_card_le_two (edgeNe_fixed e))
  have hmemb : (r.F ∘ ⇑e) (e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3)))) ∈
      (r.F ∘ ⇑e) '' (edgeComplexAt (edgeNe_fixed e)).space :=
    ⟨e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3))), left_mem_edgeComplexAt_space (edgeNe_fixed e), rfl⟩
  have hpoint : (r.F ∘ ⇑e) (e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3)))) =
      r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) := by simp
  -- H₂ fixes the point (it is in A₁ ⊆ C₁)
  have hfix₂pt : H₂ (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3)))) =
      r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) :=
    hfix₂ _ (Or.inr (hpoint ▸ hmemb))
  -- H₁ genuinely moves the point: otherwise injectivity would put it in the old interior
  have hmoves : H₁ (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3)))) ≠
      r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) := by
    intro hfix
    have hptmem : r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∈
        (r.ambientExtend H₁).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} :=
      hpoint ▸ hK₁eng hmemb
    obtain ⟨q, hq, hqeq⟩ := hptmem
    -- H₁ (r.F q) = r.F (-1,0) = H₁ (r.F (-1,0)), hence r.F q = r.F (-1,0), hence q = (-1,0)
    have hqeq' : H₁ (r.F q) = r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) := hqeq
    have h1 : H₁ (r.F q) = H₁ (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3)))) := by
      rw [hqeq', hfix]
    have h2 : r.F q = r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) := H₁.injective h1
    have h3 : q = (-1, (0 : EuclideanSpace ℝ (Fin 3))) := r.openEmbedding.injective h2
    rw [h3] at hq
    norm_num at hq
  exact ⟨H₁, H₂, hK₁eng, hfix₂pt, hmoves⟩

end DSInteriorGrowth
