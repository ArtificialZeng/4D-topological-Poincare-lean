import Refined

/-! # DS-007: finite-n retained-new-target growth

For any finite `n`, `n` arbitrary ORIGINAL open embeddings and finite dimension-≤1 complexes:
one ambient homeomorphism fixes the compact `C`, puts ALL original target images into the new
positive half-space image, and has compact moved closure.  Induction on `n` using the DS-007
one-step with the increasing protected set; the finite-n was gated on the DS-007 two-step and is
attempted after that body was compiled and evidenced. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **Finite-n retained-new-target growth**. -/
theorem exists_retained_growth_stages (n : ℕ) (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    (C : Set M) (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})
    (j : Fin n → EuclideanSpace ℝ (Fin 4) → M)
    (hj : ∀ k, Topology.IsOpenEmbedding (j k))
    (K : Fin n → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (hK : ∀ k, (K k).faces.Finite)
    (hd : ∀ k s, s ∈ (K k).faces → s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      (⋃ k, j k '' (K k).space) ⊆
        (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      IsCompact (closure {x : M | H x ≠ x}) := by
  induction n generalizing r C with
  | zero =>
    refine ⟨Homeomorph.refl M, fun x hx => rfl, ?_, ?_⟩
    · intro y hy
      exact absurd hy (by simp)
    · simpa using isCompact_empty
  | succ n ih =>
    -- first n steps by the induction hypothesis
    obtain ⟨H₁, hfix₁, hK₁eng, hcomp₁⟩ :=
      ih r C hC hCint (fun k : Fin n => j (Fin.castSucc k))
        (fun k => hj (Fin.castSucc k)) (fun k => K (Fin.castSucc k))
        (fun k => hK (Fin.castSucc k)) (fun k s hs => hd (Fin.castSucc k) s hs)
    -- the increasing protected set
    let C₁ : Set M := C ∪ ⋃ k : Fin n, j (Fin.castSucc k) '' (K (Fin.castSucc k)).space
    have hA₁ : IsCompact (⋃ k : Fin n, j (Fin.castSucc k) '' (K (Fin.castSucc k)).space) :=
      isCompact_iUnion fun k => (isCompact_complex_space (K (Fin.castSucc k)) (hK (Fin.castSucc k))).image
        (hj (Fin.castSucc k)).continuous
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
    -- the last step on the updated chart
    obtain ⟨H₂, hfix₂, hK₂eng, hcomp₂⟩ :=
      exists_one_step_growth (r.ambientExtend H₁) e hC₁ hC₁int
        (j (Fin.last n)) (hj (Fin.last n)) (K (Fin.last n)) (hK (Fin.last n)) (hd (Fin.last n))
    let H : M ≃ₜ M := H₁.trans H₂
    have hchart : (r.ambientExtend H).F = ((r.ambientExtend H₁).ambientExtend H₂).F := rfl
    refine ⟨H, ?_, ?_, ?_⟩
    · intro x hx
      show H₂ (H₁ x) = x
      rw [hfix₁ x hx]
      exact hfix₂ x (Or.inl hx)
    · -- decompose the union into the first n targets and the last one
      have hunion : (⋃ k : Fin (n + 1), j k '' (K k).space) =
          (⋃ k : Fin n, j (Fin.castSucc k) '' (K (Fin.castSucc k)).space) ∪
            j (Fin.last n) '' (K (Fin.last n)).space := by
        ext x
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
          rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
          · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hk⟩)
          · exact Or.inr hk
        · intro hx
          rcases hx with hx | hx
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
            exact Set.mem_iUnion.mpr ⟨Fin.castSucc i, hi⟩
          · exact Set.mem_iUnion.mpr ⟨Fin.last n, hx⟩
      rw [hunion, hchart]
      intro y hy
      rcases hy with hy | hy
      · -- first-n target: fixed by H₂ (it is in C₁), in the first interior
        have hyC₁ : y ∈ C₁ := Or.inr hy
        have hfixy : H₂ y = y := hfix₂ y hyC₁
        obtain ⟨q, hq, hqeq⟩ := hK₁eng hy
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
