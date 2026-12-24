import Submission.P4D.Port436
import Submission.P4D.ActualOpenProduct
import Submission.P4D.ActualProductTrace

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)

noncomputable def openProductEquiv :
    (lowerOpen K hs × upperOpen K hs) ≃ actualOpenStar K s where
  toFun p := ⟨recombine (barycentricSubdivision K) (s.centroid ℝ id) p.1 p.2,
    (open_recombine_mem_and_coordinates K hs p.1.property p.2.property).2.2⟩
  invFun x :=
    (⟨subcomplexBarycentricProjection (barycentricSubdivision K) (lowerCone K hs) x,
      (open_projections_mem K hs x.property).1.2⟩,
     ⟨subcomplexBarycentricProjection (barycentricSubdivision K) (upperCone K hs) x,
      (open_projections_mem K hs x.property).2.2⟩)
  left_inv p := by
    obtain ⟨hL, hU⟩ := open_projections_recombine K hs p.1.property p.2.property
    exact Prod.ext (Subtype.ext hL) (Subtype.ext hU)
  right_inv x := Subtype.ext (open_recombine_projections K hs x.property)

variable [FiniteDimensional ℝ E]

theorem continuous_openProductEquiv : Continuous (openProductEquiv K hs) := by
  let P := lowerOpen K hs × upperOpen K hs
  let L := barycentricSubdivision K
  let v := s.centroid ℝ id
  have hy : Continuous (fun p : P => (p.1 : E)) := continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun p : P => (p.2 : E)) := continuous_subtype_val.comp continuous_snd
  have ha : Continuous (fun p : P => barycentricCoordinate L v p.1) :=
    (continuousOn_barycentricCoordinate L v).comp_continuous hy fun p =>
      space_mono_of_faces_subset (lowerCone_faces_subset K hs) p.1.property.1
  have hb : Continuous (fun p : P => barycentricCoordinate L v p.2) :=
    (continuousOn_barycentricCoordinate L v).comp_continuous hz fun p =>
      space_mono_of_faces_subset (upperCone_faces_subset K hs) p.2.property.1
  have hd : ∀ p : P, barycentricCoordinate L v p.1 + barycentricCoordinate L v p.2 -
      barycentricCoordinate L v p.1 * barycentricCoordinate L v p.2 ≠ 0 := fun p =>
    (open_recombine_mem_and_coordinates K hs p.1.property p.2.property).1.ne'
  have hc : Continuous (fun p : P => recombine L v p.1 p.2) :=
    (((ha.add hb).sub (ha.mul hb)).inv₀ hd).smul
      (((hb.smul hy).add (ha.smul hz)).sub ((ha.mul hb).smul continuous_const))
  exact hc.subtype_mk _

theorem continuous_open_projection
    (A : Geometry.SimplicialComplex ℝ E)
    (hm : ∀ x ∈ actualOpenStar K s, 0 < subcomplexBarycentricMass (barycentricSubdivision K) A x) :
    Continuous (fun x : actualOpenStar K s =>
      subcomplexBarycentricProjection (barycentricSubdivision K) A x) := by
  have hmcont : Continuous (fun x : actualOpenStar K s =>
      subcomplexBarycentricMass (barycentricSubdivision K) A x) :=
    (continuousOn_subcomplexBarycentricMass _ A).comp_continuous continuous_subtype_val fun x => x.property.1
  have hvcont : Continuous (fun x : actualOpenStar K s =>
      subcomplexBarycentricMoment (barycentricSubdivision K) A x) :=
    (continuousOn_subcomplexBarycentricMoment _ A).comp_continuous continuous_subtype_val fun x => x.property.1
  exact (hmcont.inv₀ (fun x => (hm x x.property).ne')).smul hvcont

/-- The whole actual open star is the product of the two genuine open cones.
This conclusion concerns subspace topologies in arbitrary finite-dimensional E. -/
noncomputable def openProductHomeomorph :
    (lowerOpen K hs × upperOpen K hs) ≃ₜ actualOpenStar K s where
  toEquiv := openProductEquiv K hs
  continuous_toFun := continuous_openProductEquiv K hs
  continuous_invFun :=
    ((continuous_open_projection K (lowerCone K hs) fun _ hx =>
      (open_projections_mem K hs hx).1.1).subtype_mk _).prodMk
    ((continuous_open_projection K (upperCone K hs) fun _ hx =>
      (open_projections_mem K hs hx).2.1).subtype_mk _)

theorem openProductHomeomorph_apply (p : lowerOpen K hs × upperOpen K hs) :
    (openProductHomeomorph K hs p : E) =
      recombine (barycentricSubdivision K) (s.centroid ℝ id) p.1 p.2 := rfl

/-- Exactly the same closed original cell is retained inside the expanded chart. -/
theorem openProduct_mem_original_cell_iff (p : lowerOpen K hs × upperOpen K hs) :
    (openProductHomeomorph K hs p : E) ∈ (derivedNeighborhoodCell K s).space ↔
      p.1.val ∈ (lowerFactor K hs).space ∧ p.2.val ∈ (upperFactor K hs).space := by
  constructor
  · intro hp
    have hproj := actual_projections_mem_factors K hs hp
    have hleft := open_projections_recombine K hs p.1.property p.2.property
    simp only [openProductHomeomorph_apply] at hproj
    rw [hleft.1] at hproj
    rw [hleft.2] at hproj
    exact ⟨hproj.1.2, hproj.2.2⟩
  · rintro ⟨hy, hz⟩
    exact (actual_recombine_mem_and_coordinates K hs hy hz).2.2

/-- On the old factors the map is literally the already constructed closed product. -/
theorem openProduct_agrees_closed (p : (lowerFactor K hs).space × (upperFactor K hs).space) :
    let y : lowerOpen K hs := ⟨p.1, by
      obtain ⟨hy, hmax⟩ := (mem_dualVertex_iff_dominates _ _).mp p.1.property
      exact ⟨hy, coordinate_pos_of_dominates hy hmax⟩⟩
    let z : upperOpen K hs := ⟨p.2, by
      obtain ⟨hz, hmax⟩ := (mem_dualVertex_iff_dominates _ _).mp p.2.property
      exact ⟨hz, coordinate_pos_of_dominates hz hmax⟩⟩
    (openProductHomeomorph K hs (y,z) : E) = (actualProductHomeomorph K hs p : E) := rfl

/-- No part of the whole original attaching trace is discarded on expansion. -/
theorem openProduct_mem_original_trace_iff (p : lowerOpen K hs × upperOpen K hs) :
    (openProductHomeomorph K hs p : E) ∈ lowerTrace K s ↔
      p.1.val ∈ (lowerFactor K hs).space ∧ p.2.val ∈ (upperFactor K hs).space ∧
        p.1.val ∈ (upperLink (lowerCone K hs) {s.centroid ℝ id}).space := by
  constructor
  · intro hp
    have hdual := (openProduct_mem_original_cell_iff K hs p).mp hp.1
    exact ⟨hdual.1, hdual.2,
      (actual_recombine_mem_lowerTrace_iff K hs hdual.1 hdual.2).mp hp⟩
  · rintro ⟨hy, hz, hyB⟩
    exact (actual_recombine_mem_lowerTrace_iff K hs hy hz).mpr hyB

end EdwardsKirbyExpandedDerivedChart
