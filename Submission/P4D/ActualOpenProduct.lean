import Submission.P4D.Port436
import Submission.P4D.PositiveCenterGeometry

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

def lowerOpen : Set E := positiveCenter (lowerCone K hs) (s.centroid ℝ id)
def upperOpen : Set E := positiveCenter (upperCone K hs) (s.centroid ℝ id)
def actualOpenStar (s : Finset E) : Set E := positiveCenter (barycentricSubdivision K) (s.centroid ℝ id)

theorem actualOpenStar_eq : actualOpenStar K s = openStar (barycentricSubdivision K) (s.centroid ℝ id) :=
  positiveCenter_eq_openStar _ _

theorem open_recombine_mem_and_coordinates {y z : E}
    (hy : y ∈ lowerOpen K hs) (hz : z ∈ upperOpen K hs) :
    let L := barycentricSubdivision K
    let v := s.centroid ℝ id
    let a := barycentricCoordinate L v y
    let b := barycentricCoordinate L v z
    let d := a + b - a * b
    0 < d ∧
      (∀ w, barycentricCoordinate L w (recombine L v y z) =
        (b * barycentricCoordinate L w y + a * barycentricCoordinate L w z -
          if w = v then a * b else 0) / d) ∧
      recombine L v y z ∈ actualOpenStar K s := by
  have hapos : 0 < barycentricCoordinate (barycentricSubdivision K) (s.centroid ℝ id) y := by
    rw [← coordinate_subcomplex_eq (lowerCone_faces_subset K hs) hy.1]
    exact hy.2
  have hbpos : 0 < barycentricCoordinate (barycentricSubdivision K) (s.centroid ℝ id) z := by
    rw [← coordinate_subcomplex_eq (upperCone_faces_subset K hs) hz.1]
    exact hz.2
  obtain ⟨e, he, hye⟩ := (lowerCone K hs).mem_space_iff.mp hy.1
  obtain ⟨f, hf, hzf⟩ := (upperCone K hs).mem_space_iff.mp hz.1
  have hve : s.centroid ℝ id ∈ e := vertex_mem_face_of_positiveCenter hy he hye
  exact positiveCenter_recombine_coordinates (barycentricSubdivision K)
    (actual_cone_union_face K hs he hf) (Finset.mem_union_left _ hve)
    (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hye)
    (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) hzf) hapos hbpos

variable [Finite K.faces]

theorem open_projections_mem {x : E} (hx : x ∈ actualOpenStar K s) :
    (0 < subcomplexBarycentricMass (barycentricSubdivision K) (lowerCone K hs) x ∧
      subcomplexBarycentricProjection (barycentricSubdivision K) (lowerCone K hs) x ∈ lowerOpen K hs) ∧
    (0 < subcomplexBarycentricMass (barycentricSubdivision K) (upperCone K hs) x ∧
      subcomplexBarycentricProjection (barycentricSubdivision K) (upperCone K hs) x ∈ upperOpen K hs) :=
  ⟨positiveCenter_projection _ _ (lowerCone_faces_subset K hs)
      (center_mem_lowerCone K hs) hx (fun _ he hv => actual_face_filter_lower K hs he hv),
    positiveCenter_projection _ _ (upperCone_faces_subset K hs)
      (center_mem_upperCone K hs) hx (fun _ he hv => actual_face_filter_upper K hs he hv)⟩

theorem open_masses_add {x : E} (hx : x ∈ actualOpenStar K s) :
    subcomplexBarycentricMass (barycentricSubdivision K) (lowerCone K hs) x +
      subcomplexBarycentricMass (barycentricSubdivision K) (upperCone K hs) x =
        1 + barycentricCoordinate (barycentricSubdivision K) (s.centroid ℝ id) x := by
  obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hx.1
  have hve : s.centroid ℝ id ∈ e := vertex_mem_face_of_positiveCenter hx he hxe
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

omit [Finite K.faces] in
theorem open_coordinate_zero_outside_cones {x w : E}
    (hx : x ∈ actualOpenStar K s)
    (hwA : w ∉ (lowerCone K hs).vertices) (hwB : w ∉ (upperCone K hs).vertices) :
    barycentricCoordinate (barycentricSubdivision K) w x = 0 := by
  obtain ⟨e, he, hxe⟩ := (barycentricSubdivision K).mem_space_iff.mp hx.1
  have hve : s.centroid ℝ id ∈ e := vertex_mem_face_of_positiveCenter hx he hxe
  rw [barycentricCoordinate_eq _ he hxe, ite_eq_right]
  intro hwe
  exact (actual_face_vertices_cover K hs he hve hwe).elim hwA hwB

theorem open_recombine_projections {x : E} (hx : x ∈ actualOpenStar K s) :
    recombine (barycentricSubdivision K) (s.centroid ℝ id)
      (subcomplexBarycentricProjection (barycentricSubdivision K) (lowerCone K hs) x)
      (subcomplexBarycentricProjection (barycentricSubdivision K) (upperCone K hs) x) = x := by
  let L := barycentricSubdivision K
  let v := s.centroid ℝ id
  let A := lowerCone K hs
  let B := upperCone K hs
  let m := subcomplexBarycentricMass L A x
  let n := subcomplexBarycentricMass L B x
  let c := barycentricCoordinate L v x
  let p := subcomplexBarycentricProjection L A x
  let q := subcomplexBarycentricProjection L B x
  obtain ⟨⟨hm, hp⟩, hn, hq⟩ := open_projections_mem K hs hx
  have hc : 0 < c := hx.2
  have hmn : m + n = 1 + c := open_masses_add K hs hx
  have hvA : v ∈ A.vertices := center_mem_lowerCone K hs
  have hvB : v ∈ B.vertices := center_mem_upperCone K hs
  have hpc := coordinate_projection L A hx.1 hm v
  have hqc := coordinate_projection L B hx.1 hn v
  rw [ite_eq_left hvA] at hpc
  rw [ite_eq_left hvB] at hqc
  obtain ⟨_, hcoords, hr⟩ := open_recombine_mem_and_coordinates K hs hp hq
  apply coordinates_injective L hr.1 hx.1
  intro w
  rw [hcoords w, hpc, hqc, coordinate_projection L A hx.1 hm w,
    coordinate_projection L B hx.1 hn w, ratio_denominator hm.ne' hn.ne' hmn]
  by_cases hwv : w = v
  · subst w
    rw [ite_eq_left hvA, ite_eq_left hvB, ite_eq_left rfl]
    change (_ : ℝ) = c
    dsimp only [m, n, c, L, A, B, v] at hc ⊢
    field_simp [hm.ne', hn.ne', hc.ne']
    ring
  · rw [ite_eq_right hwv]
    by_cases hwA : w ∈ A.vertices
    · have hwB : w ∉ B.vertices := fun h => hwv (actual_cone_vertices_inter K hs hwA h)
      rw [ite_eq_left hwA, ite_eq_right hwB]
      dsimp only [m, n, c, L, A, B, v] at hc ⊢
      field_simp [hm.ne', hn.ne', hc.ne']
      ring
    · by_cases hwB : w ∈ B.vertices
      · rw [ite_eq_right hwA, ite_eq_left hwB]
        dsimp only [m, n, c, L, A, B, v] at hc ⊢
        field_simp [hm.ne', hn.ne', hc.ne']
        ring
      · have hwx := open_coordinate_zero_outside_cones K hs hx hwA hwB
        rw [ite_eq_right hwA, ite_eq_right hwB, hwx]
        simp

omit [Finite K.faces] in
theorem open_recombine_scales {y z : E}
    (hy : y ∈ lowerOpen K hs) (hz : z ∈ upperOpen K hs) :
    let L := barycentricSubdivision K
    let v := s.centroid ℝ id
    let a := barycentricCoordinate L v y
    let b := barycentricCoordinate L v z
    let d := a + b - a * b
    (∀ w ∈ (lowerCone K hs).vertices,
      barycentricCoordinate L w (recombine L v y z) = (b / d) * barycentricCoordinate L w y) ∧
    (∀ w ∈ (upperCone K hs).vertices,
      barycentricCoordinate L w (recombine L v y z) = (a / d) * barycentricCoordinate L w z) := by
  dsimp only
  obtain ⟨_, hcoords, _⟩ := open_recombine_mem_and_coordinates K hs hy hz
  constructor
  · intro w hwA
    rw [hcoords w]
    by_cases hwv : w = s.centroid ℝ id
    · subst w
      rw [ite_eq_left rfl]
      ring
    · have hwB : w ∉ (upperCone K hs).vertices :=
        fun h => hwv (actual_cone_vertices_inter K hs hwA h)
      rw [ite_eq_right hwv, coordinate_zero_of_not_vertex (upperCone_faces_subset K hs) hz.1 hwB]
      ring
  · intro w hwB
    rw [hcoords w]
    by_cases hwv : w = s.centroid ℝ id
    · subst w
      rw [ite_eq_left rfl]
      ring
    · have hwA : w ∉ (lowerCone K hs).vertices :=
        fun h => hwv (actual_cone_vertices_inter K hs h hwB)
      rw [ite_eq_right hwv, coordinate_zero_of_not_vertex (lowerCone_faces_subset K hs) hy.1 hwA]
      ring

theorem open_projections_recombine {y z : E}
    (hy : y ∈ lowerOpen K hs) (hz : z ∈ upperOpen K hs) :
    subcomplexBarycentricProjection (barycentricSubdivision K) (lowerCone K hs)
      (recombine (barycentricSubdivision K) (s.centroid ℝ id) y z) = y ∧
    subcomplexBarycentricProjection (barycentricSubdivision K) (upperCone K hs)
      (recombine (barycentricSubdivision K) (s.centroid ℝ id) y z) = z := by
  have ha : 0 < barycentricCoordinate (barycentricSubdivision K) (s.centroid ℝ id) y := by
    rw [← coordinate_subcomplex_eq (lowerCone_faces_subset K hs) hy.1]
    exact hy.2
  have hb : 0 < barycentricCoordinate (barycentricSubdivision K) (s.centroid ℝ id) z := by
    rw [← coordinate_subcomplex_eq (upperCone_faces_subset K hs) hz.1]
    exact hz.2
  obtain ⟨hd, _, _⟩ := open_recombine_mem_and_coordinates K hs hy hz
  obtain ⟨hscaleA, hscaleB⟩ := open_recombine_scales K hs hy hz
  exact ⟨(projection_eq_of_coordinates_scaled _ _ (div_ne_zero hb.ne' hd.ne') hscaleA).trans
      (projection_eq_self (lowerCone_faces_subset K hs) hy.1),
    (projection_eq_of_coordinates_scaled _ _ (div_ne_zero ha.ne' hd.ne') hscaleB).trans
      (projection_eq_self (upperCone_faces_subset K hs) hz.1)⟩

end EdwardsKirbyExpandedDerivedChart
