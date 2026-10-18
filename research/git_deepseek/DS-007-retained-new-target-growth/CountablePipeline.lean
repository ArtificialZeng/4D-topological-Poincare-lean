import CountableAssembly
import Pipeline

/-! # DS-007: countable pipeline — the retained-target assembly feeds the p.309 consumer

After the general retained-target assembly (arbitrary index type, disjoint locally finite
supports, explicit separation or handle or protection hypothesis), the grown chart's family has
the DS-001 p.309 global isotopy.  This is the countable counterpart of `Pipeline.lean`. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily
open SupportComposition

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **Countable pipeline**: the general retained-target assembly, then the p.309 consumer. -/
theorem countable_retained_growth_p309 (ι : Type*) (r : RegularRayChart M 3)
    (C : Set M)
    (H : ι → M ≃ₜ M)
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun n => support (H n))
    (j : ι → EuclideanSpace ℝ (Fin 4) → M)
    (K : ι → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (hengulf : ∀ n, j n '' (K n).space ⊆ H n '' (r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}))
    (hsep : ∀ n i, i ≠ n → ∀ y ∈ j n '' (K n).space, y ∉ support (H i))
    (hfixC : ∀ n x, x ∈ C → H n x = x) :
    ∃ (G : M ≃ₜ M) (F : RayTubeChartFamily M 3 Unit) (Ψ : C(unitInterval × M, M)),
      (∀ x ∈ C, G x = x) ∧
      (⋃ n, j n '' (K n).space) ⊆
        (r.ambientExtend G).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      support G = ⋃ n, support (H n) ∧
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Topology.IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (F.chart i).toTubeChart.D) := by
  obtain ⟨G, hfix, hKeng, hsupp⟩ :=
    exists_retained_growth_of_index ι r C H hdisj hlf j K hengulf hsep hfixC
  obtain ⟨F, Ψ, -, h0, hemb, hdisj'⟩ :=
    produce_p309_pushoff (M := M) (k := 3) (ι := Unit)
      (fun _ => (r.ambientExtend G).ray) (fun _ => Set.range (r.ambientExtend G).F)
      (locallyFinite_of_finite _) (fun i j hij => absurd rfl hij)
      (rayStraighteningExists_of_chart (r.ambientExtend G))
  exact ⟨G, F, Ψ, hfix, hKeng, hsupp, h0, hemb, hdisj'⟩

end DSInteriorGrowth
