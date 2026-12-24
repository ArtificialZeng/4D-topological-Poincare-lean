import Submission.P4D.Port436
import Submission.P4D.DualCellProjection

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem factor_dominates_in_ambient
    {L A : Geometry.SimplicialComplex ℝ E} (hA : A.faces ⊆ L.faces)
    {v y : E} (hvA : {v} ∈ A.faces) (hy : y ∈ (dualCell A {v} hvA).space) :
    y ∈ A.space ∧ y ∈ L.space ∧ 0 < barycentricCoordinate L v y ∧
      ∀ w, barycentricCoordinate L w y ≤ barycentricCoordinate L v y := by
  obtain ⟨hyA, hmax⟩ := (mem_dualVertex_iff_dominates A hvA).mp hy
  have hmaxL : ∀ w, barycentricCoordinate L w y ≤ barycentricCoordinate L v y := by
    intro w
    rw [← coordinate_subcomplex_eq hA hyA w, ← coordinate_subcomplex_eq hA hyA v]
    exact hmax w
  have hyL := space_mono_of_faces_subset hA hyA
  exact ⟨hyA, hyL, coordinate_pos_of_dominates hyL hmaxL, hmaxL⟩

variable (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)

theorem actual_recombine_mem_and_coordinates {y z : E}
    (hy : y ∈ (lowerFactor K hs).space) (hz : z ∈ (upperFactor K hs).space) :
    let L := barycentricSubdivision K
    let v := s.centroid ℝ id
    let a := barycentricCoordinate L v y
    let b := barycentricCoordinate L v z
    let d := a + b - a * b
    0 < d ∧
      (∀ w, barycentricCoordinate L w (recombine L v y z) =
        (b * barycentricCoordinate L w y + a * barycentricCoordinate L w z -
          if w = v then a * b else 0) / d) ∧
      recombine L v y z ∈ (derivedNeighborhoodCell K s).space := by
  dsimp only
  obtain ⟨hyA, _, hapos, hymax⟩ := factor_dominates_in_ambient
    (lowerCone_faces_subset K hs) (center_mem_lowerCone K hs) hy
  obtain ⟨hzB, _, _, hzmax⟩ := factor_dominates_in_ambient
    (upperCone_faces_subset K hs) (center_mem_upperCone K hs) hz
  obtain ⟨e, he, hye⟩ := (lowerCone K hs).mem_space_iff.mp hyA
  obtain ⟨f, hf, hzf⟩ := (upperCone K hs).mem_space_iff.mp hzB
  have hef := actual_cone_union_face K hs he hf
  have hve : s.centroid ℝ id ∈ e := by
    by_contra hnot
    rw [barycentricCoordinate_eq _ (lowerCone_faces_subset K hs he) hye,
      ite_eq_right hnot] at hapos
    exact lt_irrefl 0 hapos
  have hsep : ∀ w, w ≠ s.centroid ℝ id →
      barycentricCoordinate (barycentricSubdivision K) w y = 0 ∨
      barycentricCoordinate (barycentricSubdivision K) w z = 0 := by
    intro w hwv
    by_cases hwA : w ∈ (lowerCone K hs).vertices
    · right
      apply coordinate_zero_of_not_vertex (upperCone_faces_subset K hs) hzB
      intro hwB
      exact hwv (actual_cone_vertices_inter K hs hwA hwB)
    · exact Or.inl (coordinate_zero_of_not_vertex (lowerCone_faces_subset K hs) hyA hwA)
  obtain ⟨hd, hcoords, hx⟩ := recombine_mem_dualVertex_and_coordinates
    (barycentricSubdivision K) hef (Finset.mem_union_left _ hve)
    (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hye)
    (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) hzf)
    hymax hzmax hsep
  refine ⟨hd, hcoords, ?_⟩
  rw [derivedNeighborhoodCell_eq_dualCell K hs]
  exact hx

variable [Finite K.faces]

theorem actual_masses_add {x : E} (hx : x ∈ (derivedNeighborhoodCell K s).space) :
    subcomplexBarycentricMass (barycentricSubdivision K) (lowerCone K hs) x +
      subcomplexBarycentricMass (barycentricSubdivision K) (upperCone K hs) x =
        1 + barycentricCoordinate (barycentricSubdivision K) (s.centroid ℝ id) x := by
  have hxdual : x ∈ (dualCell (barycentricSubdivision K) {s.centroid ℝ id}
      (singleton_centroid_mem_barycentricSubdivision K hs)).space :=
    (derivedNeighborhoodCell_eq_dualCell K hs) ▸ hx
  obtain ⟨hxL, hmax⟩ := (mem_dualVertex_iff_dominates _ _).mp hxdual
  have hcpos := coordinate_pos_of_dominates hxL hmax
  obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hxL
  have hve : s.centroid ℝ id ∈ e := by
    by_contra hnot
    rw [barycentricCoordinate_eq _ he hxe, ite_eq_right hnot] at hcpos
    exact lt_irrefl 0 hcpos
  rw [subcomplexBarycentricMass_eq_sum_filter _ _ he hxe,
    subcomplexBarycentricMass_eq_sum_filter _ _ he hxe]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ w ∈ e,
      (if w ∈ (lowerCone K hs).vertices then weights e x w else 0) +
      (if w ∈ (upperCone K hs).vertices then weights e x w else 0) =
        weights e x w + (if w = s.centroid ℝ id then weights e x w else 0) := by
    intro w hw
    by_cases hwv : w = s.centroid ℝ id
    · subst w
      have hvA : s.centroid ℝ id ∈ (lowerCone K hs).vertices := center_mem_lowerCone K hs
      have hvB : s.centroid ℝ id ∈ (upperCone K hs).vertices := center_mem_upperCone K hs
      rw [ite_eq_left hvA, ite_eq_left hvB, ite_eq_left rfl]
    · by_cases hwA : w ∈ (lowerCone K hs).vertices
      · have hwB : w ∉ (upperCone K hs).vertices :=
          fun h => hwv (actual_cone_vertices_inter K hs hwA h)
        simp [hwA, hwB, hwv]
      · have hwB : w ∈ (upperCone K hs).vertices :=
          (actual_face_vertices_cover K hs he hve hw).resolve_left hwA
        simp [hwA, hwB, hwv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sum_weights hxe]
  simp only [Finset.sum_ite_eq' e (s.centroid ℝ id), hve, ite_true,
    barycentricCoordinate_eq _ he hxe]

end EdwardsKirbyDerivedHandlePair
