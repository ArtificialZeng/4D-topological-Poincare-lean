import Submission.P4D.Port436
import Submission.P4D.OpenProductHomeomorph

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)

include hs

theorem lower_factor_mem_open {y : E} (hy : y ∈ (lowerFactor K hs).space) :
    y ∈ lowerOpen K hs := by
  obtain ⟨hyA, hdom⟩ := (mem_dualVertex_iff_dominates _ _).mp hy
  exact ⟨hyA, coordinate_pos_of_dominates hyA hdom⟩

/-- Positive actual centroid coordinates have to occur in one actual flag. -/
theorem comparable_of_positive_centroid {x : E} (hx : x ∈ actualOpenStar K s)
    {t : Finset E} (ht : t ∈ K.faces)
    (htpos : 0 < barycentricCoordinate (barycentricSubdivision K) (t.centroid ℝ id) x) :
    s ⊆ t ∨ t ⊆ s := by
  obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hx.1
  have hse := vertex_mem_face_of_positiveCenter hx he hxe
  have hte := vertex_mem_face_of_positiveCenter ⟨hx.1, htpos⟩ he hxe
  exact subset_or_subset_of_centroid_mem_face K hs ht he hse hte

/-- The entire original open star avoids every other handle of the same index. -/
theorem openStar_avoids_other_same_index {x : E} (hx : x ∈ actualOpenStar K s)
    {t : Finset E} (ht : t ∈ K.faces) (hcard : t.card = s.card) (hts : t ≠ s) :
    x ∉ (derivedNeighborhoodCell K t).space := by
  intro hxt
  obtain ⟨hxL, hdom⟩ := (mem_dualVertex_iff_dominates _ _).mp
    ((derivedNeighborhoodCell_eq_dualCell K ht) ▸ hxt)
  have htpos := coordinate_pos_of_dominates hxL hdom
  rcases comparable_of_positive_centroid K hs hx ht htpos with hst | hts'
  · exact hts (Finset.eq_of_subset_of_card_le hst hcard.le).symm
  · exact hts (Finset.eq_of_subset_of_card_le hts' hcard.ge)

/-- Even the unbounded free carrier can meet an earlier handle only inside
the original cell. This is a barycentric comparison, not compact separation. -/
theorem earlier_cell_forces_original_cell {y z : E}
    (hy : y ∈ (lowerFactor K hs).space) (hz : z ∈ upperOpen K hs)
    {t : Finset E} (ht : t ∈ K.faces) (hcard : t.card < s.card)
    (hxt : recombine (barycentricSubdivision K) (s.centroid ℝ id) y z ∈
      (derivedNeighborhoodCell K t).space) :
    recombine (barycentricSubdivision K) (s.centroid ℝ id) y z ∈ (derivedNeighborhoodCell K s).space := by
  let L := barycentricSubdivision K
  let v := s.centroid ℝ id
  let x := recombine L v y z
  have hyopen := lower_factor_mem_open K hs hy
  obtain ⟨hd, _, hx⟩ := open_recombine_mem_and_coordinates K hs hyopen hz
  obtain ⟨hxtL, htdom⟩ := (mem_dualVertex_iff_dominates L _).mp
    ((derivedNeighborhoodCell_eq_dualCell K ht) ▸ hxt)
  have htpos := coordinate_pos_of_dominates hxtL htdom
  have hts : t ⊂ s := by
    rcases comparable_of_positive_centroid K hs hx ht htpos with hst | hts
    · have := Finset.card_le_card hst
      omega
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hts, fun h => by subst t; omega⟩
  have htB : t ∈ (simplexBoundary s (K.indep hs)).faces :=
    ⟨hts.subset, K.nonempty_of_mem_faces ht, hts.ne⟩
  have htLower : t.centroid ℝ id ∈ (lowerCone K hs).vertices :=
    (mem_cone_vertices_iff _).mpr (Or.inr (singleton_centroid_mem_barycentricSubdivision _ htB))
  obtain ⟨_, _, _, hymax⟩ := factor_dominates_in_ambient (lowerCone_faces_subset K hs)
    (center_mem_lowerCone K hs) hy
  have hb : 0 < barycentricCoordinate L v z := by
    rw [← coordinate_subcomplex_eq (upperCone_faces_subset K hs) hz.1]
    exact hz.2
  have hscale := (open_recombine_scales K hs hyopen hz).1
  have hct : barycentricCoordinate L (t.centroid ℝ id) x ≤ barycentricCoordinate L v x := by
    rw [hscale _ htLower, hscale _ (show v ∈ (lowerCone K hs).vertices from center_mem_lowerCone K hs)]
    exact mul_le_mul_of_nonneg_left (hymax _) (div_nonneg hb.le hd.le)
  rw [derivedNeighborhoodCell_eq_dualCell K hs]
  exact (mem_dualVertex_iff_dominates L _).mpr ⟨hx.1, fun w => (htdom w).trans hct⟩

/-- Exact property(4) carrier/preceding-filtration intersection, before choosing
an ambient radius. The free factor is the WHOLE actual positive cone. -/
theorem expanded_carrier_mem_preceding_iff_trace {y z : E}
    (hy : y ∈ (lowerFactor K hs).space) (hz : z ∈ upperOpen K hs) :
    recombine (barycentricSubdivision K) (s.centroid ℝ id) y z ∈
      ⋃ t ∈ {t ∈ K.faces | t.card < s.card}, (derivedNeighborhoodCell K t).space ↔
    recombine (barycentricSubdivision K) (s.centroid ℝ id) y z ∈ lowerTrace K s := by
  constructor
  · intro hprev
    obtain ⟨t, ⟨ht, hcard⟩, hxt⟩ := mem_iUnion₂.mp hprev
    rw [lowerTrace_eq_preceding_filtration K hs]
    exact ⟨earlier_cell_forces_original_cell K hs hy hz ht hcard hxt, hprev⟩
  · intro htrace
    rw [lowerTrace_eq_preceding_filtration K hs] at htrace
    exact htrace.2

end EdwardsKirbyExpandedDerivedChart
