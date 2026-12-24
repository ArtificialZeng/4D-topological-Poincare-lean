import Submission.P4D.Port436
import Submission.P4D.EuclideanProductChart
import Submission.P4D.ExpandedCarrierSeparation

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)

include hs

/-- A constructed ambient open chart for every actual 4D interior derived cell.
All cone maps and their entire boundary markings are produced from K and s. -/
theorem exists_all_index_open_chart {k : ℕ}
    (hdim : Module.finrank ℝ E = 4)
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k + 1) (hk : k ≤ 4) :
    ∃ c : OpenPartialHomeomorph (CoordinateProduct k) E,
      c.source = univ ∧ c.target = openStar (barycentricSubdivision K) (s.centroid ℝ id) ∧
      (∀ p, c p ∈ (derivedNeighborhoodCell K s).space ↔ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1) ∧
      (∀ p, c p ∈ lowerTrace K s ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1) ∧
      c '' {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1} = (derivedNeighborhoodCell K s).space ∧
      (∀ p, ‖p.1‖ ≤ 1 →
        (c p ∈ ⋃ t ∈ {t ∈ K.faces | t.card < s.card}, (derivedNeighborhoodCell K t).space ↔
          c p ∈ lowerTrace K s)) ∧
      (∀ p t, t ∈ K.faces → t.card = s.card → t ≠ s → c p ∉ (derivedNeighborhoodCell K t).space) := by
  let _ : Finite (lowerCone K hs).faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (lowerCone_faces_subset K hs)).to_subtype
  let _ : Finite (upperCone K hs).faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (upperCone_faces_subset K hs)).to_subtype
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := exists_all_sup_factor_params K hs hK hsB hcard hk
  let F := productParam K hs f g hf hg
  have hF : IsOpenEmbedding F := isOpenEmbedding_productParam K hs f g hf hg hdim hk
  let c : OpenPartialHomeomorph (CoordinateProduct k) E := hF.toOpenPartialHomeomorph F
  have hc (p : CoordinateProduct k) : c p = F p := rfl
  refine ⟨c, rfl, ?_, productParam_mem_cell_iff K hs f g hf hg,
    productParam_mem_trace_iff K hs f g hf hg, productParam_unit_image K hs f g hf hg, ?_, ?_⟩
  · simpa only [c, IsOpenEmbedding.toOpenPartialHomeomorph_target] using
      (productParam_range K hs f g hf hg).trans (actualOpenStar_eq K)
  · intro p hp
    apply expanded_carrier_mem_preceding_iff_trace K hs
    · exact (extendedFactor_mem_dual_iff _ _ f hf p.1).mpr hp
    · exact (extendedFactor _ _ g p.2).property
  · intro p t ht htc hts
    exact openStar_avoids_other_same_index K hs (productParamEquiv K hs f g hf hg p).property ht htc hts

end EdwardsKirbyExpandedDerivedChart
