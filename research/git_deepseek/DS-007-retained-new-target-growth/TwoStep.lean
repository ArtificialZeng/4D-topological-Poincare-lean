import OneStep

/-! # DS-007: retain a newly engulfed target while engulfing another

Two genuine growth steps: the first engulfs the arbitrary original target `j₁ '' K₁.space` into
the new interior; the increasing protected set `C₁ = C ∪ j₁ '' K₁.space` (compact, inside the new
interior) is then fixed by the second step, which engulfs the ORIGINAL `j₂ '' K₂.space`.  The
composite fixes `C` and keeps both original target images in the final interior.  No premise
places either target in `C` or in the old tube, and no `A₂ ⊆ C₁` premise is used. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- The underlying space of a finite complex is compact. -/
theorem isCompact_complex_space (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (hK : K.faces.Finite) : IsCompact K.space := by
  rw [Geometry.SimplicialComplex.space]
  refine hK.isCompact_biUnion ?_
  intro s hs
  exact (Finset.finite_toSet s).isCompact_convexHull ℝ

/-- **DS-007 theorem**. -/
theorem exists_retained_new_target_growth (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {C : Set M} (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})
    (j₁ j₂ : EuclideanSpace ℝ (Fin 4) → M)
    (hj₁ : Topology.IsOpenEmbedding j₁) (hj₂ : Topology.IsOpenEmbedding j₂)
    (K₁ K₂ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (hK₁ : K₁.faces.Finite) (hd₁ : ∀ s ∈ K₁.faces, s.card ≤ 2)
    (hK₂ : K₂.faces.Finite) (hd₂ : ∀ s ∈ K₂.faces, s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      (j₁ '' K₁.space ∪ j₂ '' K₂.space) ⊆
        (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      IsCompact (closure {x : M | H x ≠ x}) := by
  -- step 1: engulf the first arbitrary original target
  obtain ⟨H₁, hfix₁, hK₁eng, hcomp₁⟩ :=
    exists_one_step_growth r e hC hCint j₁ hj₁ K₁ hK₁ hd₁
  -- the increasing protected set
  let C₁ : Set M := C ∪ j₁ '' K₁.space
  have hA₁ : IsCompact (j₁ '' K₁.space) :=
    (isCompact_complex_space K₁ hK₁).image hj₁.continuous
  have hC₁ : IsCompact C₁ := hC.union hA₁
  have hC₁int : C₁ ⊆ (r.ambientExtend H₁).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨q, hq, hqeq⟩ := hCint hx
      refine ⟨q, hq, ?_⟩
      show H₁ (r.F q) = x
      rw [hqeq]
      exact hfix₁ x hx
    · exact hK₁eng hx
  -- step 2: fix C₁ and engulf the second ORIGINAL target (no A₂ ⊆ C₁ premise)
  obtain ⟨H₂, hfix₂, hK₂eng, hcomp₂⟩ :=
    exists_one_step_growth (r.ambientExtend H₁) e hC₁ hC₁int j₂ hj₂ K₂ hK₂ hd₂
  let H : M ≃ₜ M := H₁.trans H₂
  have hHfix : ∀ x ∈ C, H x = x := by
    intro x hx
    show H₂ (H₁ x) = x
    rw [hfix₁ x hx]
    exact hfix₂ x (Or.inl hx)
  -- the final chart is definitionally the twice-extended chart
  have hchart : (r.ambientExtend H).F = ((r.ambientExtend H₁).ambientExtend H₂).F := rfl
  refine ⟨H, hHfix, ?_, ?_⟩
  · intro y hy
    rw [hchart]
    rcases hy with hy | hy
    · -- first target: it is in C₁, hence fixed by H₂, and in the first new interior
      have hyC₁ : y ∈ C₁ := Or.inr hy
      have hyR₁ : y ∈ (r.ambientExtend H₁).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} :=
        hK₁eng hy
      have hfixy : H₂ y = y := hfix₂ y hyC₁
      obtain ⟨q, hq, hqeq⟩ := hyR₁
      refine ⟨q, hq, ?_⟩
      show H₂ ((r.ambientExtend H₁).F q) = y
      rw [hqeq]
      exact hfixy
    · exact hK₂eng hy
  · -- compact support of the composition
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
