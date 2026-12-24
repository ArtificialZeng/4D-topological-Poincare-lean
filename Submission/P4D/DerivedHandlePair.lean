import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCells
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.ConeSphereBoundary

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set
open Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

abbrev FourSpace := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual attaching subset, made only from proper nonempty original faces. -/
noncomputable def lowerTrace (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) : Set E :=
  (derivedNeighborhoodCell K s).space ∩
    ⋃ t : Finset E, ⋃ (_ : t.Nonempty ∧ t ⊂ s), (derivedNeighborhoodCell K t).space

/-- The exact target proposition. No instance of this proposition is assumed below. -/
def ActualFourDimensionalHandlePair
    (K : Geometry.SimplicialComplex ℝ FourSpace) (s : Finset FourSpace) (k : ℕ) : Prop :=
  ∃ g : (Fin (k + 1) → ℝ) × (Fin (5 - k) → ℝ) → FourSpace,
    IsPLHomeomorphOn g
      (Convexity.StdSimplex.coordinateSet ℝ (Fin (k + 1)) ×ˢ
        Convexity.StdSimplex.coordinateSet ℝ (Fin (5 - k)))
      (derivedNeighborhoodCell K s).space ∧
    g '' (stdSimplexBoundary k ×ˢ
      Convexity.StdSimplex.coordinateSet ℝ (Fin (5 - k))) = lowerTrace K s

theorem lowerTrace_eq_boundarySimplex_inter
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) :
    lowerTrace K s = (derivedNeighborhoodCell K s).space ∩
      (derivedNeighborhood K (simplexBoundary s (K.indep hs))).space := by
  classical
  rw [← iUnion_derivedNeighborhoodCell_space K (simplexBoundary s (K.indep hs))
    (simplexBoundary_faces_subset_of_mem_faces K hs)]
  unfold lowerTrace
  congr 1
  ext x
  simp only [mem_iUnion, mem_simplexBoundary_faces_iff]
  constructor
  · rintro ⟨t, ⟨hne, hlt⟩, hxt⟩
    exact ⟨t, ⟨hlt.subset, hne, hlt.ne⟩, hxt⟩
  · rintro ⟨t, ⟨hsub, hne, hne'⟩, hxt⟩
    exact ⟨t, ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩⟩, hxt⟩

/-- Other lower-index cells contribute exactly the proper-face trace. -/
theorem lowerTrace_eq_preceding_filtration
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) :
    lowerTrace K s = (derivedNeighborhoodCell K s).space ∩
      ⋃ t ∈ {t ∈ K.faces | t.card < s.card}, (derivedNeighborhoodCell K t).space := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hxs, hx⟩
    obtain ⟨t, ⟨hne, hlt⟩, hxt⟩ := mem_iUnion₂.mp hx
    exact ⟨hxs, mem_iUnion₂.mpr ⟨t,
      ⟨K.down_closed hs hlt.subset hne, Finset.card_lt_card hlt⟩, hxt⟩⟩
  · rintro x ⟨hxs, hx⟩
    obtain ⟨t, ⟨ht, hcard⟩, hxt⟩ := mem_iUnion₂.mp hx
    have hsub : t ⊆ s := by
      rcases subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K ht hs
        ⟨x, hxt, hxs⟩ with h | h
      · exact h
      · have := Finset.card_le_card h
        omega
    exact ⟨hxs, mem_iUnion₂.mpr ⟨t,
      ⟨K.nonempty_of_mem_faces ht, Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun h => by subst t; omega⟩⟩, hxt⟩⟩

/-- The attaching trace lies in the actual conical base, without any recognition input. -/
theorem lowerTrace_subset_base
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) :
    lowerTrace K s ⊆ (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space := by
  classical
  rintro x ⟨hxs, hx⟩
  obtain ⟨t, ⟨htne, hts⟩, hxt⟩ := mem_iUnion₂.mp hx
  have ht : t ∈ K.faces := K.down_closed hs hts.subset htne
  have hcne : s.centroid ℝ id ≠ t.centroid ℝ id := by
    intro h
    have hst := injOn_faces_of_mem_openSimplex K
      (centroid_mem_openSimplex_of_mem_faces K) hs ht h
    exact hts.ne hst.symm
  have hp := pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hs ht
    (Or.inr hts.subset)
  have hxpair : x ∈ (dualCell (barycentricSubdivision K)
      {s.centroid ℝ id, t.centroid ℝ id} hp).space :=
    (derivedNeighborhoodCell_space_inter K hs ht (Or.inr hts.subset)) ▸ ⟨hxs, hxt⟩
  obtain ⟨u, hu, hxu⟩ := (dualCell _ _ hp).mem_space_iff.mp hxpair
  obtain ⟨d, hd, hne, hcontains, rfl⟩ := (mem_dualCell_faces_iff _ hp).mp hu
  apply (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).convexHull_subset_space
    (mem_upperLink_faces_iff _ _ |>.mpr ⟨d, hd, hne, ?_, rfl⟩) hxu
  intro e he
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.singleton_subset_iff.mpr (hcontains e he (Finset.mem_insert_self _ _)), ?_⟩
  intro h
  have hmem := hcontains e he (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [← h, Finset.mem_singleton] at hmem
  exact hcne hmem.symm

/-- At a maximal original face the whole base is the lower-face trace. -/
theorem maximal_base_subset_lowerTrace
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → s = t) :
    (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space ⊆ lowerTrace K s := by
  classical
  intro x hx
  obtain ⟨u, hu, hxu⟩ := (upperLink _ _).mem_space_iff.mp hx
  obtain ⟨D, hD, hne, hgt, rfl⟩ := (mem_upperLink_faces_iff _ _).mp hu
  obtain ⟨e₀, he₀, hbot⟩ := hD.exists_bot hne
  obtain ⟨v, hve, hvnot⟩ := Finset.exists_of_ssubset (hgt e₀ he₀)
  obtain ⟨d, hd, hdne, heq⟩ := hD.mem_faces he₀
  have hcent : v ∈ d.image (fun t : Finset E => t.centroid ℝ id) := heq ▸ hve
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hcent
  have htsne : t ≠ s := by
    intro h
    subst t
    exact hvnot (Finset.mem_singleton_self _)
  have hsind : s ∈ d := by
    have hsmem : s.centroid ℝ id ∈ d.image (fun t : Finset E => t.centroid ℝ id) :=
      heq ▸ (hgt e₀ he₀).subset (Finset.mem_singleton_self _)
    obtain ⟨r, hr, hrc⟩ := Finset.mem_image.mp hsmem
    have hrs := injOn_faces_of_mem_openSimplex K
      (centroid_mem_openSimplex_of_mem_faces K) (hd.mem_faces hr) hs hrc
    exact hrs ▸ hr
  have htK := hd.mem_faces ht
  have hts : t ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, htsne⟩
    rcases hd.subset_or_subset ht hsind with h | h
    · exact h
    · exact (htsne (hmax t htK h).symm).elim
  have hCt : (D.image fun e => e.centroid ℝ id) ∈ (derivedNeighborhoodCell K t).faces := by
    apply (mem_derivedNeighborhoodCell_faces_iff_of_flag htK hD hne).mpr
    intro e he
    apply hbot e he
    rw [heq]
    exact Finset.mem_image_of_mem _ ht
  have hCs : (D.image fun e => e.centroid ℝ id) ∈ (derivedNeighborhoodCell K s).faces := by
    apply (mem_derivedNeighborhoodCell_faces_iff_of_flag hs hD hne).mpr
    intro e he
    exact (hgt e he).subset (Finset.mem_singleton_self _)
  exact ⟨(derivedNeighborhoodCell K s).convexHull_subset_space hCs hxu,
    mem_iUnion₂.mpr ⟨t, ⟨K.nonempty_of_mem_faces htK, hts⟩,
      (derivedNeighborhoodCell K t).convexHull_subset_space hCt hxu⟩⟩

theorem maximal_lowerTrace_eq_base
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → s = t) :
    lowerTrace K s = (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space :=
  Subset.antisymm (lowerTrace_subset_base K hs) (maximal_base_subset_lowerTrace K hs hmax)

variable [FiniteDimensional ℝ E]

/-- Interior-face barycenters stay interior under the actual subdivision. -/
theorem centroid_not_mem_subdivided_boundary {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex (n + 1) K).faces) :
    ({s.centroid ℝ id} : Finset E) ∉
      (boundaryComplex (n + 1) (barycentricSubdivision K)).faces := by
  classical
  intro h
  have hx := (boundaryComplex (n + 1) (barycentricSubdivision K)).subset_space h
    (Finset.mem_singleton_self _)
  rw [boundaryComplex_space_of_isSubdivision K _ hK
    (barycentricSubdivision_isSubdivision K)] at hx
  exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset (n + 1) K) hs hsB
    (centroid_mem_openSimplex_of_mem_faces K s hs) hx

/-- No ambient Schoenflies input: the actual interior dual-vertex base is a sphere. -/
theorem interior_cell_base_isPLSphere {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex (n + 1) K).faces) :
    IsPLSphere n (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space := by
  classical
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_upperLink (barycentricSubdivision K)
    (singleton_centroid_mem_barycentricSubdivision K hs)
  have h := hK.barycentricSubdivision.isPLSphere_geometricLink_of_not_mem_boundaryComplex
    (barycentricSubdivision K) (singleton_centroid_mem_barycentricSubdivision K hs)
    (centroid_not_mem_subdivided_boundary K hK hs hsB) (k := 0)
    (Finset.card_singleton _) (Nat.zero_le n)
  exact h.of_isPLHomeomorphOn hf.symm

/-- The complete actual boundary of an interior cell is its actual upper-link base. -/
theorem interior_cell_boundary_eq_base {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex (n + 1) K).faces) :
    (boundaryComplex (n + 1) (derivedNeighborhoodCell K s)).space =
      (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).space := by
  classical
  let _ : Finite (upperLink (barycentricSubdivision K) {s.centroid ℝ id}).faces :=
    (upperLink_faces_finite _ _).to_subtype
  rw [derivedNeighborhoodCell_eq_dualCell K hs]
  exact (isConeBase_upperLink (barycentricSubdivision K)
    (singleton_centroid_mem_barycentricSubdivision K hs)).boundaryComplex_space_of_isPLSphere
    (interior_cell_base_isPLSphere K hK hs hsB)

/-- Genuine maximal-face pair producer; the ambient manifold may have boundary. -/
theorem exists_maximal_interior_pair {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K)
    {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex (n + 2) K).faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → s = t) :
    ∃ g : (Fin (n + 3) → ℝ) → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 3)))
        (derivedNeighborhoodCell K s).space ∧
      g '' stdSimplexBoundary (n + 2) = lowerTrace K s := by
  classical
  let C := derivedNeighborhoodCell K s
  let _ : Finite C.faces := (derivedNeighborhoodCell_faces_finite K s).to_subtype
  obtain ⟨g, hg⟩ := hK.isPLBall_derivedNeighborhoodCell hs
  refine ⟨g, hg, ?_⟩
  have hb := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex C hg
  rw [simplexBoundary_stdVertices_space] at hb
  rw [← hb]
  exact (interior_cell_boundary_eq_base K hK hs hsB).trans
    (maximal_lowerTrace_eq_base K hs hmax).symm

end EdwardsKirbyDerivedHandlePair
