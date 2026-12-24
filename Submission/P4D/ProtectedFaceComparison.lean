import Submission.P4D.Port436
import Submission.P4D.ExpandedCarrierSeparation

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def faceCarrier (K : Geometry.SimplicialComplex ℝ E) (F : Set (Finset E)) : Set E :=
  ⋃ t ∈ F, (derivedNeighborhoodCell K t).space

theorem openStar_fixed_faces_mem_preceding
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (F : Set (Finset E)) (hF : F ⊆ K.faces) (hno : ∀ t ∈ F, ¬s ⊆ t)
    {x : E} (hx : x ∈ actualOpenStar K s) (hxF : x ∈ faceCarrier K F) :
    x ∈ ⋃ t ∈ {t ∈ K.faces | t.card < s.card}, (derivedNeighborhoodCell K t).space := by
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxF
  have htK := hF ht
  obtain ⟨hxL, hdom⟩ := (mem_dualVertex_iff_dominates _ _).mp
    ((derivedNeighborhoodCell_eq_dualCell K htK) ▸ hxt)
  have htpos := coordinate_pos_of_dominates hxL hdom
  have hts : t ⊂ s := by
    rcases comparable_of_positive_centroid K hs hx htK htpos with hst | hts
    · exact (hno t ht hst).elim
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hts, fun h => hno t ht (h ▸ subset_rfl)⟩
  exact mem_iUnion₂.mpr ⟨t, ⟨htK, Finset.card_lt_card hts⟩, hxt⟩

theorem expanded_carrier_fixed_faces_subset_trace
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (F : Set (Finset E)) (hF : F ⊆ K.faces) (hno : ∀ t ∈ F, ¬s ⊆ t)
    {y z : E} (hy : y ∈ (lowerFactor K hs).space) (hz : z ∈ upperOpen K hs)
    (hxF : recombine (barycentricSubdivision K) (s.centroid ℝ id) y z ∈ faceCarrier K F) :
    recombine (barycentricSubdivision K) (s.centroid ℝ id) y z ∈ lowerTrace K s := by
  have hx := (open_recombine_mem_and_coordinates K hs (lower_factor_mem_open K hs hy) hz).2.2
  exact (expanded_carrier_mem_preceding_iff_trace K hs hy hz).mp
    (openStar_fixed_faces_mem_preceding K hs F hF hno hx hxF)

theorem expanded_carrier_fixed_faces_iff_trace
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (F : Set (Finset E)) (hF : F ⊆ K.faces) (hno : ∀ t ∈ F, ¬s ⊆ t)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ F)
    {y z : E} (hy : y ∈ (lowerFactor K hs).space) (hz : z ∈ upperOpen K hs) :
    recombine (barycentricSubdivision K) (s.centroid ℝ id) y z ∈ faceCarrier K F ↔
    recombine (barycentricSubdivision K) (s.centroid ℝ id) y z ∈ lowerTrace K s := by
  constructor
  · exact expanded_carrier_fixed_faces_subset_trace K hs F hF hno hy hz
  · intro hx
    obtain ⟨t, ⟨htne, hts⟩, hxt⟩ := mem_iUnion₂.mp hx.2
    exact mem_iUnion₂.mpr ⟨t, hproper t htne hts, hxt⟩

/-- The actual old subcomplex L and every other cell of index at most k form
a no-coface collection when the actual new face s is not in L. -/
theorem old_subcomplex_and_preceding_no_coface
    (K L : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hL : L.faces ⊆ K.faces) (hsL : s ∉ L.faces) :
    let F := L.faces ∪ {t ∈ K.faces | t.card ≤ s.card ∧ t ≠ s}
    F ⊆ K.faces ∧ ∀ t ∈ F, ¬s ⊆ t := by
  dsimp only
  constructor
  · rintro t (ht | ⟨ht, _⟩)
    · exact hL ht
    · exact ht
  · intro t ht hst
    rcases ht with ht | ⟨_, hcard, hne⟩
    · exact hsL (L.down_closed ht hst (K.nonempty_of_mem_faces hs))
    · exact hne (Finset.eq_of_subset_of_card_le hst hcard).symm

/-- A direct set-theoretic use of the genuine E-K property(3). The actual
cell-in-gap inclusion remains explicit until finite cell selection supplies it. -/
theorem actual_cell_disjoint_of_property_three
    (K : Geometry.SimplicialComplex ℝ E) (s : Finset E)
    (R L D : Set E) (hcell : (derivedNeighborhoodCell K s).space ⊆ closure (R \ L))
    (hthree : Disjoint (closure (R \ L)) D) : Disjoint (derivedNeighborhoodCell K s).space D :=
  hthree.mono_left hcell

end EdwardsKirbyExpandedDerivedChart
