import Submission.P4D.Port436
import Submission.P4D.ConeSplitGeometry
import Submission.P4D.DualCellRecombination

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordinate_subcomplex_eq
    {K A : Geometry.SimplicialComplex ℝ E} (hA : A.faces ⊆ K.faces)
    {x : E} (hx : x ∈ A.space) (w : E) :
    barycentricCoordinate A w x = barycentricCoordinate K w x := by
  obtain ⟨e, he, hxe⟩ := A.mem_space_iff.mp hx
  rw [barycentricCoordinate_eq A he hxe, barycentricCoordinate_eq K (hA he) hxe]

theorem coordinate_zero_of_not_vertex
    {K A : Geometry.SimplicialComplex ℝ E} (hA : A.faces ⊆ K.faces)
    {x : E} (hx : x ∈ A.space) {w : E} (hw : w ∉ A.vertices) :
    barycentricCoordinate K w x = 0 := by
  obtain ⟨e, he, hxe⟩ := A.mem_space_iff.mp hx
  rw [barycentricCoordinate_eq K (hA he) hxe, ite_eq_right]
  intro hwe
  exact hw (A.down_closed he (Finset.singleton_subset_iff.mpr hwe) (Finset.singleton_nonempty w))

theorem coordinate_projection
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {x : E} (hx : x ∈ K.space)
    (hm : 0 < subcomplexBarycentricMass K A x) (w : E) :
    barycentricCoordinate K w (subcomplexBarycentricProjection K A x) =
      if w ∈ A.vertices then
        (subcomplexBarycentricMass K A x)⁻¹ * barycentricCoordinate K w x else 0 := by
  obtain ⟨e, he, hxe⟩ := K.mem_space_iff.mp hx
  have hp : subcomplexBarycentricProjection K A x ∈ convexHull ℝ (e : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      (subcomplexBarycentricProjection_mem_convexHull_filter K A he hxe hm)
  rw [barycentricCoordinate_eq K he hp, barycentricCoordinate_eq K he hxe]
  by_cases hwe : w ∈ e
  · rw [ite_eq_left hwe, ite_eq_left hwe, weights_subcomplexBarycentricProjection K A he hxe hm hwe]
    by_cases hwA : w ∈ A.vertices
    · rw [ite_eq_left (Finset.mem_filter.mpr ⟨hwe, hwA⟩), ite_eq_left hwA]
    · rw [ite_eq_right (fun h => hwA (Finset.mem_filter.mp h).2), ite_eq_right hwA]
  · rw [ite_eq_right hwe, ite_eq_right hwe, mul_zero, ite_self]

/-- Projection is a constructed map into the actual dual factor. -/
theorem projection_mem_dualVertex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hA : A.faces ⊆ K.faces) {v x : E} (hv : {v} ∈ K.faces) (hvA : {v} ∈ A.faces)
    (hx : x ∈ (dualCell K {v} hv).space)
    (hfilter : ∀ e ∈ K.faces, v ∈ e → e.filter (· ∈ A.vertices) ∈ A.faces) :
    0 < subcomplexBarycentricMass K A x ∧
      subcomplexBarycentricProjection K A x ∈ (dualCell A {v} hvA).space := by
  obtain ⟨hxK, hmax⟩ := (mem_dualVertex_iff_dominates K hv).mp hx
  have hcpos := coordinate_pos_of_dominates hxK hmax
  obtain ⟨e, he, hxe⟩ := K.mem_space_iff.mp hxK
  have hve : v ∈ e := by
    by_contra hnot
    rw [barycentricCoordinate_eq K he hxe, ite_eq_right hnot] at hcpos
    exact lt_irrefl 0 hcpos
  have hvf : v ∈ e.filter (· ∈ A.vertices) := Finset.mem_filter.mpr ⟨hve, hvA⟩
  have hm : 0 < subcomplexBarycentricMass K A x := by
    rw [subcomplexBarycentricMass_eq_sum_filter K A he hxe]
    have hvw : 0 < weights e x v := by
      simpa only [barycentricCoordinate_eq K he hxe, ite_eq_left hve] using hcpos
    exact hvw.trans_le (Finset.single_le_sum (fun w hw => weights_nonneg hxe
      (Finset.mem_filter.mp hw).1) hvf)
  have hyp : subcomplexBarycentricProjection K A x ∈ A.space :=
    A.convexHull_subset_space (hfilter e he hve)
      (subcomplexBarycentricProjection_mem_convexHull_filter K A he hxe hm)
  have hvAv : v ∈ A.vertices := hvA
  refine ⟨hm, (mem_dualVertex_iff_dominates A hvA).mpr ⟨hyp, fun w => ?_⟩⟩
  rw [coordinate_subcomplex_eq hA hyp w, coordinate_subcomplex_eq hA hyp v,
    coordinate_projection K A hxK hm w, coordinate_projection K A hxK hm v,
    ite_eq_left hvAv]
  by_cases hwA : w ∈ A.vertices
  · rw [ite_eq_left hwA]
    exact mul_le_mul_of_nonneg_left (hmax w) (inv_nonneg.mpr hm.le)
  · rw [ite_eq_right hwA]
    exact mul_nonneg (inv_nonneg.mpr hm.le) hcpos.le

theorem coordinates_global_moment
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {x : E} (hx : x ∈ K.space) :
    ∑ w ∈ simplicialComplexVertices K, barycentricCoordinate K w x • w = x := by
  obtain ⟨e, he, hxe⟩ := K.mem_space_iff.mp hx
  have hsub : e ⊆ simplicialComplexVertices K := fun w hw =>
    (mem_simplicialComplexVertices K).mpr
      (K.down_closed he (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w))
  rw [← Finset.sum_subset hsub]
  · exact coordinates_moment_on_face K he hxe
  · intro w _ hw
    rw [barycentricCoordinate_eq K he hxe, ite_eq_right hw, zero_smul]

theorem coordinates_injective
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {x y : E}
    (hx : x ∈ K.space) (hy : y ∈ K.space)
    (hcoords : ∀ w, barycentricCoordinate K w x = barycentricCoordinate K w y) : x = y := by
  rw [← coordinates_global_moment K hx, ← coordinates_global_moment K hy]
  exact Finset.sum_congr rfl fun w _ => by rw [hcoords w]

variable (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)

theorem actual_projections_mem_factors {x : E} (hx : x ∈ (derivedNeighborhoodCell K s).space) :
    (0 < subcomplexBarycentricMass (barycentricSubdivision K) (lowerCone K hs) x ∧
      subcomplexBarycentricProjection (barycentricSubdivision K) (lowerCone K hs) x ∈
        (lowerFactor K hs).space) ∧
    (0 < subcomplexBarycentricMass (barycentricSubdivision K) (upperCone K hs) x ∧
      subcomplexBarycentricProjection (barycentricSubdivision K) (upperCone K hs) x ∈
        (upperFactor K hs).space) := by
  have hxdual : x ∈ (dualCell (barycentricSubdivision K) {s.centroid ℝ id}
      (singleton_centroid_mem_barycentricSubdivision K hs)).space :=
    (derivedNeighborhoodCell_eq_dualCell K hs) ▸ hx
  exact ⟨projection_mem_dualVertex _ _ (lowerCone_faces_subset K hs) _
      (center_mem_lowerCone K hs) hxdual (fun e he hv => actual_face_filter_lower K hs he hv),
    projection_mem_dualVertex _ _ (upperCone_faces_subset K hs) _
      (center_mem_upperCone K hs) hxdual (fun e he hv => actual_face_filter_upper K hs he hv)⟩

end EdwardsKirbyDerivedHandlePair
