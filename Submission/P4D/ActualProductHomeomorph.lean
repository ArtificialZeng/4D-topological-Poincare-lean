import Submission.P4D.Port436
import Submission.P4D.DualProductInverses

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)

/-- A genuine equivalence between the two actual dual factors and the original cell. -/
noncomputable def actualProductEquiv :
    ((lowerFactor K hs).space × (upperFactor K hs).space) ≃ (derivedNeighborhoodCell K s).space where
  toFun p := ⟨recombine (barycentricSubdivision K) (s.centroid ℝ id) p.1 p.2,
    (actual_recombine_mem_and_coordinates K hs p.1.property p.2.property).2.2⟩
  invFun x :=
    (⟨subcomplexBarycentricProjection (barycentricSubdivision K) (lowerCone K hs) x,
      (actual_projections_mem_factors K hs x.property).1.2⟩,
     ⟨subcomplexBarycentricProjection (barycentricSubdivision K) (upperCone K hs) x,
      (actual_projections_mem_factors K hs x.property).2.2⟩)
  left_inv p := by
    obtain ⟨hL, hU⟩ := actual_projections_recombine K hs p.1.property p.2.property
    exact Prod.ext (Subtype.ext hL) (Subtype.ext hU)
  right_inv x := Subtype.ext (actual_recombine_projections K hs x.property)

variable [FiniteDimensional ℝ E]

theorem continuous_actualProductEquiv : Continuous (actualProductEquiv K hs) := by
  let P := (lowerFactor K hs).space × (upperFactor K hs).space
  let L := barycentricSubdivision K
  let v := s.centroid ℝ id
  have hy : Continuous (fun p : P => (p.1 : E)) := continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun p : P => (p.2 : E)) := continuous_subtype_val.comp continuous_snd
  have ha : Continuous (fun p : P => barycentricCoordinate L v p.1) :=
    (continuousOn_barycentricCoordinate L v).comp_continuous hy fun p =>
      (factor_dominates_in_ambient (lowerCone_faces_subset K hs)
        (center_mem_lowerCone K hs) p.1.property).2.1
  have hb : Continuous (fun p : P => barycentricCoordinate L v p.2) :=
    (continuousOn_barycentricCoordinate L v).comp_continuous hz fun p =>
      (factor_dominates_in_ambient (upperCone_faces_subset K hs)
        (center_mem_upperCone K hs) p.2.property).2.1
  have hd : ∀ p : P, barycentricCoordinate L v p.1 + barycentricCoordinate L v p.2 -
      barycentricCoordinate L v p.1 * barycentricCoordinate L v p.2 ≠ 0 := fun p =>
    (actual_recombine_mem_and_coordinates K hs p.1.property p.2.property).1.ne'
  have hc : Continuous (fun p : P => recombine L v p.1 p.2) :=
    (((ha.add hb).sub (ha.mul hb)).inv₀ hd).smul
      (((hb.smul hy).add (ha.smul hz)).sub ((ha.mul hb).smul continuous_const))
  exact hc.subtype_mk _

/-- Constructed by forward continuity and compactness; no inverse-continuity input. -/
noncomputable def actualProductHomeomorph :
    ((lowerFactor K hs).space × (upperFactor K hs).space) ≃ₜ (derivedNeighborhoodCell K s).space := by
  let _ : Finite (lowerCone K hs).faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (lowerCone_faces_subset K hs)).to_subtype
  let _ : Finite (upperCone K hs).faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (upperCone_faces_subset K hs)).to_subtype
  let _ : Finite (lowerFactor K hs).faces := (dualCell_faces_finite _ _).to_subtype
  let _ : Finite (upperFactor K hs).faces := (dualCell_faces_finite _ _).to_subtype
  let _ : CompactSpace (lowerFactor K hs).space := isCompact_iff_compactSpace.mp
    (SimplicialComplex.isCompact_geometricSpace _)
  let _ : CompactSpace (upperFactor K hs).space := isCompact_iff_compactSpace.mp
    (SimplicialComplex.isCompact_geometricSpace _)
  exact (actualProductEquiv K hs).toHomeomorphOfContinuousClosed
    (continuous_actualProductEquiv K hs) (continuous_actualProductEquiv K hs).isClosedMap

theorem actualProductHomeomorph_apply
    (p : (lowerFactor K hs).space × (upperFactor K hs).space) :
    (actualProductHomeomorph K hs p : E) =
      recombine (barycentricSubdivision K) (s.centroid ℝ id) p.1 p.2 := rfl

end EdwardsKirbyDerivedHandlePair
