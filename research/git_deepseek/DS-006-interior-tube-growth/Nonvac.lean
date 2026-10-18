import Growth
import Calibration

/-! # DS-006: non-vacuity of the interior tube growth -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- The standard abstract 1-simplex. -/
def stdEdge : PreAbstractSimplicialComplex (Fin 2) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun s hs => ⟨hs, fun t hts ht => ht⟩

/-- The generic spine through two vertices. -/
noncomputable def spineAt (v₀ v₁ : EuclideanSpace ℝ (Fin 4)) : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
  ![v₀, v₁]

/-- The abstract edge complex on the two vertices. -/
noncomputable def edgeMapAt (v₀ v₁ : EuclideanSpace ℝ (Fin 4)) :
    PreAbstractSimplicialComplex (EuclideanSpace ℝ (Fin 4)) :=
  stdEdge.map (spineAt v₀ v₁)

/-- The union of the faces is contained in the two vertices. -/
theorem edgeMapAt_union_subset (v₀ v₁ : EuclideanSpace ℝ (Fin 4)) :
    (⋃ s ∈ (edgeMapAt v₀ v₁).faces, (s : Set (EuclideanSpace ℝ (Fin 4)))) ⊆
      ({v₀, v₁} : Set (EuclideanSpace ℝ (Fin 4))) := by
  intro x hx
  simp only [Set.mem_iUnion, Set.mem_image] at hx
  obtain ⟨s, ⟨s', -, heq⟩, hxs⟩ := hx
  subst heq
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxs
  fin_cases i <;> simp [spineAt]

/-- The generic finite edge complex through two distinct vertices. -/
noncomputable def edgeComplexAt {v₀ v₁ : EuclideanSpace ℝ (Fin 4)} (h : v₀ ≠ v₁) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)) :=
  Geometry.SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) (edgeMapAt v₀ v₁) (by
    exact (DSCalibration.affineIndependent_pair_of_ne (a := v₀) (b := v₁) h).mono
      (edgeMapAt_union_subset v₀ v₁))

theorem edgeComplexAt_faces_finite {v₀ v₁ : EuclideanSpace ℝ (Fin 4)} (h : v₀ ≠ v₁) :
    (edgeComplexAt h).faces.Finite := by
  have hsub : (edgeComplexAt h).faces ⊆
      ((Finset.univ : Finset (Fin 2)).powerset.image
        (fun s => s.image (spineAt v₀ v₁)) : Set (Finset (EuclideanSpace ℝ (Fin 4)))) := by
    intro s hs
    change s ∈ (edgeMapAt v₀ v₁).faces at hs
    obtain ⟨s', -, heq⟩ := hs
    subst heq
    exact Finset.mem_image.mpr ⟨s', Finset.mem_powerset.mpr (Finset.subset_univ _), rfl⟩
  exact Set.Finite.subset
    (Set.Finite.image (fun s => s.image (spineAt v₀ v₁))
      (Finset.finite_toSet ((Finset.univ : Finset (Fin 2)).powerset))) (by simpa using hsub)

theorem edgeComplexAt_card_le_two {v₀ v₁ : EuclideanSpace ℝ (Fin 4)} (h : v₀ ≠ v₁) :
    ∀ s ∈ (edgeComplexAt h).faces, s.card ≤ 2 := by
  intro s hs
  change s ∈ (edgeMapAt v₀ v₁).faces at hs
  obtain ⟨s', -, heq⟩ := hs
  subst heq
  calc (s'.image (spineAt v₀ v₁)).card ≤ s'.card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by simp

theorem left_mem_edgeComplexAt_space {v₀ v₁ : EuclideanSpace ℝ (Fin 4)} (h : v₀ ≠ v₁) :
    v₀ ∈ (edgeComplexAt h).space := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  refine ⟨({v₀} : Finset (EuclideanSpace ℝ (Fin 4))), ?_, ?_⟩
  · change ({v₀} : Finset (EuclideanSpace ℝ (Fin 4))) ∈ (edgeMapAt v₀ v₁).faces
    exact ⟨{(0 : Fin 2)}, Finset.singleton_nonempty 0, by ext y; simp [spineAt]⟩
  · show v₀ ∈ convexHull ℝ (↑({v₀} : Finset (EuclideanSpace ℝ (Fin 4))) : Set _)
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v₀))

/-- **`r.F (-1, 0)` is outside the old tube** (by injectivity of `r.F`). -/
theorem RF_neg_one_notMem_tube (r : RegularRayChart M 3) :
    r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∉ r.tube := by
  rw [RegularRayChart.tube]
  rintro ⟨⟨q, hq⟩, heq⟩
  have hq' : q = (-1, (0 : EuclideanSpace ℝ (Fin 3))) := r.openEmbedding.injective heq
  rw [hq'] at hq
  simp only [LashofTubeAssembly.HalfSpace, Set.mem_setOf_eq, Prod.fst_neg, Prod.fst_zero] at hq
  norm_num at hq

/-- **DS-006 non-vacuity**. -/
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
      H ≠ Homeomorph.refl M := by
  obtain ⟨H, hfix, hKengulf, hcomp⟩ :=
    exists_interior_tube_growth r e hC hCint (edgeComplexAt hv)
      (edgeComplexAt_faces_finite hv) (edgeComplexAt_card_le_two hv)
  have hmem : e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∈ (edgeComplexAt hv).space :=
    left_mem_edgeComplexAt_space hv
  have hpoint : (r.F ∘ ⇑e) (e.symm (-1, (0 : EuclideanSpace ℝ (Fin 3)))) =
      r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) := by
    simp
  have hnew : r.F (-1, (0 : EuclideanSpace ℝ (Fin 3))) ∈ (r.ambientExtend H).tube := by
    rw [← hpoint]
    exact hKengulf ⟨_, hmem, rfl⟩
  refine ⟨H, hfix, hKengulf, hcomp, hnew, RF_neg_one_notMem_tube r, ?_⟩
  intro hid
  rw [hid] at hnew
  rw [RegularRayChart.ambientExtend_tube] at hnew
  exact RF_neg_one_notMem_tube r (by simpa using hnew)

end DSInteriorGrowth
