# Exact reviewed signatures

All use original M with MetricSpace, E4 ChartedSpace and ContractibleSpace.

## Twostep.lean:19

```lean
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
      (r.F ∘ ⇑e) '' (K₁.space ∪ K₂.space) ⊆ (r.ambientExtend H).tube
```

## Twostep.lean:75

```lean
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
      IsCompact (closure {x : M | H x ≠ x})
```

## Stages.lean:27

```lean
theorem exists_interior_tube_growth_stages (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    ∀ (n : ℕ) (C : ℕ → Set M)
      (K : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))),
    (∀ k, IsCompact (C k)) →
    (∀ k, (K k).faces.Finite) →
    (∀ k s, s ∈ (K k).faces → s.card ≤ 2) →
    (∀ k, C (k + 1) ⊆ C k) →
    (C 0 ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}) →
    (∀ k, k ≤ n → (r.F ∘ ⇑e) '' (K k).space ⊆ C n) →
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C n, H x = x) ∧ AllInTube r e K n H ∧
      IsCompact (closure {x : M | H x ≠ x})
```

## P309.lean:21

```lean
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
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (F.chart i).toTubeChart.D)
```

## Nonvac.lean:91

```lean
theorem growth_nonidentity (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {C : Set M} (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1})
    (v₁ : EuclideanSpace ℝ (Fin 4)) (hv : e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3))) ≠ v₁) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      (r.F ∘ ⇑e) '' (edgeComplexAt hv).space ⊆ (r.ambientExtend H).tube ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∈ (r.ambientExtend H).tube) ∧
      (r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∉ r.tube) ∧
      H ≠ Homeomorph.refl M
```
