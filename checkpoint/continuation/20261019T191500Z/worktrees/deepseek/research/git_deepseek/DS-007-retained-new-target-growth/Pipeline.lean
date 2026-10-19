import LocallyFiniteComposition
import TwoStep

/-! # DS-007 pipeline: the accepted two-step feeds the DS-001 p.309 consumer

After the retained-new-target two-step (the accepted DS-007 theorem), the grown chart's ray with
its range as corridor has the DS-001 p.309 global isotopy: identity at time 0, an open embedding at
every time, and the time-1 image disjoint from the produced discs.  This is the §5 formal pipeline
link between the accepted growth and the DS-001 consumer layer. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **Pipeline**: the accepted two-step, then the p.309 consumer for the grown chart. -/
theorem retained_growth_p309 (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {C : Set M} (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})
    (j₁ j₂ : EuclideanSpace ℝ (Fin 4) → M)
    (hj₁ : Topology.IsOpenEmbedding j₁) (hj₂ : Topology.IsOpenEmbedding j₂)
    (K₁ K₂ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (hK₁ : K₁.faces.Finite) (hd₁ : ∀ s ∈ K₁.faces, s.card ≤ 2)
    (hK₂ : K₂.faces.Finite) (hd₂ : ∀ s ∈ K₂.faces, s.card ≤ 2) :
    ∃ (H : M ≃ₜ M) (F : RayTubeChartFamily M 3 Unit) (Ψ : C(unitInterval × M, M)),
      (∀ x ∈ C, H x = x) ∧
      (j₁ '' K₁.space ∪ j₂ '' K₂.space) ⊆
        (r.ambientExtend H).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Topology.IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (F.chart i).toTubeChart.D) := by
  obtain ⟨H, hfix, hKeng, hcomp⟩ :=
    exists_retained_new_target_growth r e hC hCint j₁ j₂ hj₁ hj₂ K₁ K₂ hK₁ hd₁ hK₂ hd₂
  obtain ⟨F, Ψ, -, h0, hemb, hdisj⟩ :=
    produce_p309_pushoff (M := M) (k := 3) (ι := Unit)
      (fun _ => (r.ambientExtend H).ray) (fun _ => Set.range (r.ambientExtend H).F)
      (locallyFinite_of_finite _) (fun i j hij => absurd rfl hij)
      (rayStraighteningExists_of_chart (r.ambientExtend H))
  exact ⟨H, F, Ψ, hfix, hKeng, hcomp, h0, hemb, hdisj⟩

end DSInteriorGrowth
