import IndexTwoDerivedPair

open Set Metric Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

noncomputable local instance : DecidableEq FourSpace := fun a b => Classical.propDecidable (a = b)

/-- An actual finite four-dimensional simplex in the original four-space, not
an assumption of a pair chart or a boundaryless compact ambient manifold. -/
theorem exists_four_simplex :
    ∃ T : Finset FourSpace, T.card = 5 ∧ AffineIndependent ℝ ((↑) : T → FourSpace) := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (k := ℝ) (V := FourSpace) (P := FourSpace) (ι := Fin 5) (by simp [FourSpace])
  let T : Finset FourSpace := Finset.univ.image b
  refine ⟨T, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ b.ind.injective]
    exact Finset.card_univ
  · have hset : (T : Set FourSpace) = Set.range b := by simp [T]
    change AffineIndependent ℝ (fun x : (T : Set FourSpace) => (x : FourSpace))
    rw [hset]
    exact b.ind.range

/-- A fully supplied nonvacuous middle-index geometric input: sd of an actual
four-simplex, with a triangle flag containing its interior barycenter. -/
theorem exists_actual_indexTwo_input :
    ∃ K : Geometry.SimplicialComplex ℝ FourSpace, K.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 4 K ∧
      ∃ s : Finset FourSpace, s ∈ K.faces ∧ s.card = 3 ∧
        s ∉ (boundaryComplex 4 K).faces := by
  obtain ⟨T, hTcard, hT⟩ := exists_four_simplex
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hTne
  have hTne : T.Nonempty := ⟨a, ha⟩
  have hTerase : (T.erase a).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ha, hTcard]
    decide)
  obtain ⟨b, hb⟩ := hTerase
  have hbT : b ∈ T := Finset.mem_of_mem_erase hb
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  let K₀ := simplexComplex T hT
  let _ : Finite K₀.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hK₀ball : IsPLBall 4 K₀.space := by
    rw [simplexComplex_space T hT hTne]
    exact isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hK₀ : IsCombinatorialManifoldWithBoundary 4 K₀ :=
    hK₀ball.isCombinatorialManifoldWithBoundary
  let K := barycentricSubdivision K₀
  let u : Finset FourSpace := {a}
  let w : Finset FourSpace := {a, b}
  have hu : u ∈ K₀.faces := ⟨Finset.singleton_nonempty _, by simpa [u] using ha⟩
  have hw : w ∈ K₀.faces := ⟨Finset.insert_nonempty _ _, by
    simpa [w, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha hbT⟩
  have hfull : T ∈ K₀.faces := ⟨hTne, Finset.Subset.refl _⟩
  have huCard : u.card = 1 := Finset.card_singleton _
  have hwCard : w.card = 2 := by simp [w, hab]
  have huT : u ⊆ T := hu.2
  have hwT : w ⊆ T := hw.2
  have huw : u ⊆ w := by simp [u, w]
  have hcentinj := injOn_faces_of_mem_openSimplex K₀ (centroid_mem_openSimplex_of_mem_faces K₀)
  have hcu : u.centroid ℝ id ≠ w.centroid ℝ id := by
    intro h
    have hc := congrArg Finset.card (hcentinj hu hw h)
    omega
  have hcuT : u.centroid ℝ id ≠ T.centroid ℝ id := by
    intro h
    have hc := congrArg Finset.card (hcentinj hu hfull h)
    omega
  have hcwT : w.centroid ℝ id ≠ T.centroid ℝ id := by
    intro h
    have hc := congrArg Finset.card (hcentinj hw hfull h)
    omega
  let d : Finset (Finset FourSpace) := {u, w, T}
  let s : Finset FourSpace := {u.centroid ℝ id, w.centroid ℝ id, T.centroid ℝ id}
  have hd : IsFlag K₀ d := by
    constructor
    · intro f hf
      simp only [d, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact hu
      · exact hw
      · exact hfull
    · intro f hf g hg
      simp only [d, Finset.mem_insert, Finset.mem_singleton] at hf hg
      rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;>
        first | exact Or.inl Finset.Subset.rfl | exact Or.inl huw | exact Or.inl huT |
          exact Or.inl hwT | exact Or.inr huw | exact Or.inr huT | exact Or.inr hwT
  have hs : s ∈ K.faces := ⟨d, hd, Finset.insert_nonempty _ _, by simp [s, d]⟩
  have hsCard : s.card = 3 := by simp [s, hcu, hcuT, hcwT]
  have hK : IsCombinatorialManifoldWithBoundary 4 K := hK₀.barycentricSubdivision
  have hTnot : T ∉ (boundaryComplex 4 K₀).faces := by
    rw [boundaryComplex_simplexComplex hT (n := 3) hTcard]
    exact fun h => h.2.2 rfl
  have hcnot : ({T.centroid ℝ id} : Finset FourSpace) ∉ (boundaryComplex 4 K).faces :=
    centroid_not_mem_subdivided_boundary K₀ hK₀ hfull hTnot
  have hsnot : s ∉ (boundaryComplex 4 K).faces := by
    intro h
    exact hcnot ((boundaryComplex 4 K).down_closed h
      (Finset.singleton_subset_iff.mpr (by simp [s])) (Finset.singleton_nonempty _))
  exact ⟨K, Set.toFinite _, hK, s, hs, hsCard, hsnot⟩

/-- The constructed nonempty input has an actual round-disk product pair. -/
theorem exists_actual_indexTwo_example :
    ∃ K : Geometry.SimplicialComplex ℝ FourSpace, K.faces.Finite ∧
      ∃ s : Finset FourSpace, s ∈ K.faces ∧ s.card = 3 ∧
        ∃ H : (RoundTwoDisk × RoundTwoDisk) ≃ₜ (derivedNeighborhoodCell K s).space,
          (fun p => (H p : FourSpace)) ''
            {p | p.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} = lowerTrace K s := by
  obtain ⟨K, hfinite, hK, s, hs, hcard, hsB⟩ := exists_actual_indexTwo_input
  let _ : Finite K.faces := hfinite.to_subtype
  obtain ⟨H, _, htrace⟩ := exists_indexTwo_derived_pair K hK hs hsB hcard
  exact ⟨K, hfinite, s, hs, hcard, H, htrace⟩

end EdwardsKirbyDerivedHandlePair
