import Growth

/-! # DS-006 → DS-001: the p.309 consumer for the grown chart

The DS-001 producer's p.309 consumer applies to the chart obtained by the interior tube growth:
with the corridor the grown chart's range (which contains its tube), the consumer yields the
single-chart isotopy `Ψ` whose time-0 map is the identity, whose every time is an open embedding,
and whose time-1 image is disjoint from the discs. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **Growth + p.309 consumer**: after the interior tube growth, the grown chart's family has a
global isotopy with the p.309 properties. -/
theorem exists_interior_tube_growth_p309 (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {C : Set M} (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ (H : M ≃ₜ M) (F : RayTubeChartFamily M 3 Unit) (Ψ : C(unitInterval × M, M)),
      (∀ x ∈ C, H x = x) ∧
      (r.F ∘ ⇑e) '' K.space ⊆ (r.ambientExtend H).tube ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Topology.IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (F.chart i).toTubeChart.D) := by
  obtain ⟨H, hfix, hKengulf, hcomp⟩ :=
    exists_interior_tube_growth r e hC hCint K hK hdim
  obtain ⟨F, Ψ, -, h0, hemb, hdisj⟩ :=
    produce_p309_pushoff (M := M) (k := 3) (ι := Unit)
      (fun _ => (r.ambientExtend H).ray) (fun _ => Set.range (r.ambientExtend H).F)
      (locallyFinite_of_finite _) (fun i j hij => absurd rfl hij)
      (rayStraighteningExists_of_chart (r.ambientExtend H))
  exact ⟨H, F, Ψ, hfix, hKengulf, hcomp, h0, hemb, hdisj⟩

end DSInteriorGrowth
