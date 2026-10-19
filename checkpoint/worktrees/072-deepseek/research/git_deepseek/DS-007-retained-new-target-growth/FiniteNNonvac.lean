import FiniteN

/-! # DS-007: non-vacuity of the finite-n growth

For every `n ≥ 1`, the concrete `n` edges at `e.symm (-(2k+1), 0)/(-2k+2), 0)` are all engulfed
into the new interior, and the resulting homeomorphism is not the identity (the first edge contains
`r.F (-1,0)`, which lies outside the old tube).  No membership or distinctness premise is added. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- The `k`-th concrete edge's distinctness. -/
theorem stageEdgeNe (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    e.symm (-(2 * (k : ℝ) + 1), (0 : EuclideanSpace ℝ (Fin 3))) ≠
      e.symm (-(2 * (k : ℝ) + 2), (0 : EuclideanSpace ℝ (Fin 3))) := by
  intro h
  have h' : ((-(2 * (k : ℝ) + 1)), (0 : EuclideanSpace ℝ (Fin 3))) =
      ((-(2 * (k : ℝ) + 2)), (0 : EuclideanSpace ℝ (Fin 3))) := e.symm.injective h
  simp only [Prod.mk.injEq] at h'
  linarith [h'.1]

/-- The `k`-th concrete edge complex. -/
noncomputable def stageEdge (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    (k : ℕ) : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)) :=
  edgeComplexAt (stageEdgeNe e k)

/-- **Finite-n non-vacuity**: for `n ≥ 1`, the `n` concrete edges are engulfed into the new
interior and the homeomorphism is not the identity. -/
theorem exists_retained_growth_stages_nonidentity (n : ℕ) (hn : 0 < n)
    (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    ∃ H : M ≃ₜ M,
      (⋃ k : Fin n, (r.F ∘ ⇑e) '' (stageEdge e k).space) ⊆
        (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      H ≠ Homeomorph.refl M := by
  have hC : IsCompact (∅ : Set M) := isCompact_empty
  have hj : ∀ k : Fin n, Topology.IsOpenEmbedding (r.F ∘ ⇑e) := fun _ =>
    Topology.IsOpenEmbedding.comp r.openEmbedding e.isOpenEmbedding
  obtain ⟨H, -, hunion, hcomp⟩ :=
    exists_retained_growth_stages n r e ∅ hC (empty_subset _)
      (fun _ => r.F ∘ ⇑e) hj (fun k => stageEdge e k)
      (fun k => edgeComplexAt_faces_finite (stageEdgeNe e k))
      (fun k s hs => edgeComplexAt_card_le_two (stageEdgeNe e k) s hs)
  refine ⟨H, hunion, hcomp, ?_⟩
  intro hid
  -- the first concrete edge contains r.F (-1,0)
  have hmemb : (r.F ∘ ⇑e) (e.symm (-(2 * ((0 : ℕ) : ℝ) + 1), (0 : EuclideanSpace ℝ (Fin 3)))) ∈
      (r.F ∘ ⇑e) '' (stageEdge e (↑(⟨0, hn⟩ : Fin n))).space := by
    refine ⟨e.symm (-(2 * ((0 : ℕ) : ℝ) + 1), (0 : EuclideanSpace ℝ (Fin 3))), ?_, rfl⟩
    exact left_mem_edgeComplexAt_space (stageEdgeNe e (↑(⟨0, hn⟩ : Fin n)))
  have hpt : (r.F ∘ ⇑e) (e.symm (-(2 * ((0 : ℕ) : ℝ) + 1), (0 : EuclideanSpace ℝ (Fin 3)))) =
      r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) := by
    have h1 : (r.F ∘ ⇑e) (e.symm (-(2 * ((0 : ℕ) : ℝ) + 1), (0 : EuclideanSpace ℝ (Fin 3)))) =
        r.F (-(2 * ((0 : ℕ) : ℝ) + 1), (0 : EuclideanSpace ℝ (Fin 3))) := by simp
    rw [h1]
    norm_num
  have hnew : r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∈
      (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} := by
    rw [← hpt]
    exact hunion (Set.mem_iUnion.mpr ⟨⟨0, hn⟩, hmemb⟩)
  rw [hid] at hnew
  have himg : (r.ambientExtend (Homeomorph.refl M)).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}
      ⊆ r.tube := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact ⟨⟨q, by simpa [LashofTubeAssembly.HalfSpace] using le_of_lt hq⟩, rfl⟩
  exact RF_neg_one_notMem_tube r (himg hnew)

end DSInteriorGrowth
