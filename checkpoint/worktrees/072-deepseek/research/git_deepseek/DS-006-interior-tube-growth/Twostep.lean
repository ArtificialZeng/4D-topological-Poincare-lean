import Growth

/-! # DS-006: two-step growth iteration (target containment)

Two successive growth steps compose on targets: with nested collars `C₂ ⊆ C₁` and both target
images inside the inner collar `C₂`, one ambient homeomorphism fixes `C₂` and puts **both**
targets into the final (doubly grown) tube.  The compact-support conclusion is left for the
strengthened version; this isolates the containment/fixing mechanism of the assembly. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

theorem exists_interior_tube_growth_twostep_targets (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {C₁ C₂ : Set M} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) (hC₂C₁ : C₂ ⊆ C₁)
    (hC₁int : C₁ ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})
    (K₁ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK₁ : K₁.faces.Finite)
    (hd₁ : ∀ s ∈ K₁.faces, s.card ≤ 2)
    (K₂ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK₂ : K₂.faces.Finite)
    (hd₂ : ∀ s ∈ K₂.faces, s.card ≤ 2)
    (hK₁C₂ : (r.F ∘ ⇑e) '' K₁.space ⊆ C₂)
    (hK₂C₂ : (r.F ∘ ⇑e) '' K₂.space ⊆ C₂) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C₂, H x = x) ∧
      (r.F ∘ ⇑e) '' (K₁.space ∪ K₂.space) ⊆ (r.ambientExtend H).tube := by
  obtain ⟨H₁, hfix₁, hK₁engulf, _⟩ :=
    exists_interior_tube_growth r e hC₁ hC₁int K₁ hK₁ hd₁
  have hC₂int₁ : C₂ ⊆ (r.ambientExtend H₁).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := by
    intro x hx
    obtain ⟨q, hq, hqeq⟩ := hC₁int (hC₂C₁ hx)
    refine ⟨q, hq, ?_⟩
    have hx' : H₁ (r.F q) = x := by
      rw [hqeq]
      exact hfix₁ x (hC₂C₁ hx)
    exact hx'
  obtain ⟨H₂, hfix₂, hK₂engulf, _⟩ :=
    exists_interior_tube_growth (r.ambientExtend H₁) e hC₂ hC₂int₁ K₂ hK₂ hd₂
  let H : M ≃ₜ M := H₁.trans H₂
  have hHfix : ∀ x ∈ C₂, H x = x := by
    intro x hx
    show H₂ (H₁ x) = x
    rw [hfix₁ x (hC₂C₁ hx)]
    exact hfix₂ x hx
  refine ⟨H, hHfix, ?_⟩
  have hfin : (r.ambientExtend H).tube = H₂ '' ((r.ambientExtend H₁).tube) := by
    show ((r.ambientExtend H₁).ambientExtend H₂).tube = H₂ '' ((r.ambientExtend H₁).tube)
    rw [RegularRayChart.ambientExtend_tube]
  rw [hfin]
  intro y hy
  rw [Set.image_union] at hy
  rcases hy with hy | hy
  · obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨(r.F ∘ ⇑e) z, hK₁engulf ⟨z, hz, rfl⟩, by
      show H₂ ((r.F ∘ ⇑e) z) = (r.F ∘ ⇑e) z
      exact hfix₂ _ (hK₁C₂ ⟨z, hz, rfl⟩)⟩
  · obtain ⟨z, hz, rfl⟩ := hy
    have hpC₂ : r.F (e z) ∈ C₂ := hK₂C₂ ⟨z, hz, rfl⟩
    have hH₁fix : H₁ (r.F (e z)) = r.F (e z) := hfix₁ _ (hC₂C₁ hpC₂)
    have hmem : ((r.ambientExtend H₁).F ∘ ⇑e) z ∈
        ((r.ambientExtend H₁).ambientExtend H₂).tube := hK₂engulf ⟨z, hz, rfl⟩
    have heq : ((r.ambientExtend H₁).F ∘ ⇑e) z = r.F (e z) := by
      show H₁ (r.F (e z)) = r.F (e z)
      exact hH₁fix
    rw [heq] at hmem
    exact hfin ▸ hmem

/-- **Two-step growth, compact support retained.**  Same hypotheses as
`exists_interior_tube_growth_twostep_targets`, with the moved set's closure compact. -/
theorem exists_interior_tube_growth_twostep (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {C₁ C₂ : Set M} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) (hC₂C₁ : C₂ ⊆ C₁)
    (hC₁int : C₁ ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})
    (K₁ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK₁ : K₁.faces.Finite)
    (hd₁ : ∀ s ∈ K₁.faces, s.card ≤ 2)
    (K₂ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK₂ : K₂.faces.Finite)
    (hd₂ : ∀ s ∈ K₂.faces, s.card ≤ 2)
    (hK₁C₂ : (r.F ∘ ⇑e) '' K₁.space ⊆ C₂)
    (hK₂C₂ : (r.F ∘ ⇑e) '' K₂.space ⊆ C₂) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C₂, H x = x) ∧
      (r.F ∘ ⇑e) '' (K₁.space ∪ K₂.space) ⊆ (r.ambientExtend H).tube ∧
      IsCompact (closure {x : M | H x ≠ x}) := by
  obtain ⟨H₁, hfix₁, hK₁engulf, hcomp₁⟩ :=
    exists_interior_tube_growth r e hC₁ hC₁int K₁ hK₁ hd₁
  have hC₂int₁ : C₂ ⊆ (r.ambientExtend H₁).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := by
    intro x hx
    obtain ⟨q, hq, hqeq⟩ := hC₁int (hC₂C₁ hx)
    refine ⟨q, hq, ?_⟩
    have hx' : H₁ (r.F q) = x := by
      rw [hqeq]
      exact hfix₁ x (hC₂C₁ hx)
    exact hx'
  obtain ⟨H₂, hfix₂, hK₂engulf, hcomp₂⟩ :=
    exists_interior_tube_growth (r.ambientExtend H₁) e hC₂ hC₂int₁ K₂ hK₂ hd₂
  let H : M ≃ₜ M := H₁.trans H₂
  have hHfix : ∀ x ∈ C₂, H x = x := by
    intro x hx
    show H₂ (H₁ x) = x
    rw [hfix₁ x (hC₂C₁ hx)]
    exact hfix₂ x hx
  have htargets : (r.F ∘ ⇑e) '' (K₁.space ∪ K₂.space) ⊆ (r.ambientExtend H).tube := by
    have hfin : (r.ambientExtend H).tube = H₂ '' ((r.ambientExtend H₁).tube) := by
      show ((r.ambientExtend H₁).ambientExtend H₂).tube = H₂ '' ((r.ambientExtend H₁).tube)
      rw [RegularRayChart.ambientExtend_tube]
    rw [hfin]
    intro y hy
    rw [Set.image_union] at hy
    rcases hy with hy | hy
    · obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨(r.F ∘ ⇑e) z, hK₁engulf ⟨z, hz, rfl⟩, by
        show H₂ ((r.F ∘ ⇑e) z) = (r.F ∘ ⇑e) z
        exact hfix₂ _ (hK₁C₂ ⟨z, hz, rfl⟩)⟩
    · obtain ⟨z, hz, rfl⟩ := hy
      have hpC₂ : r.F (e z) ∈ C₂ := hK₂C₂ ⟨z, hz, rfl⟩
      have hH₁fix : H₁ (r.F (e z)) = r.F (e z) := hfix₁ _ (hC₂C₁ hpC₂)
      have hmem : ((r.ambientExtend H₁).F ∘ ⇑e) z ∈
          ((r.ambientExtend H₁).ambientExtend H₂).tube := hK₂engulf ⟨z, hz, rfl⟩
      have heq : ((r.ambientExtend H₁).F ∘ ⇑e) z = r.F (e z) := by
        show H₁ (r.F (e z)) = r.F (e z)
        exact hH₁fix
      rw [heq] at hmem
      exact hfin ▸ hmem
  refine ⟨H, hHfix, htargets, ?_⟩
  -- compact support of the composition
  have hsub : {x : M | H x ≠ x} ⊆
      {x : M | H₁ x ≠ x} ∪ H₁ ⁻¹' {x : M | H₂ x ≠ x} := by
    intro x hx
    change H₂ (H₁ x) ≠ x at hx
    change H₁ x ≠ x ∨ H₂ (H₁ x) ≠ H₁ x
    by_cases h1 : H₁ x = x
    · right
      rw [h1] at hx ⊢
      exact hx
    · exact Or.inl h1
  have hcl : closure {x : M | H x ≠ x} ⊆
      closure {x : M | H₁ x ≠ x} ∪ H₁ ⁻¹' closure {x : M | H₂ x ≠ x} := by
    refine (closure_mono hsub).trans ?_
    rw [closure_union]
    refine Set.union_subset_union_right _ ?_
    rw [← Homeomorph.preimage_closure H₁ ({x : M | H₂ x ≠ x})]
  exact IsCompact.of_isClosed_subset
    (IsCompact.union hcomp₁ (IsProperMap.isCompact_preimage H₁.isProperMap hcomp₂))
    isClosed_closure hcl

end DSInteriorGrowth
