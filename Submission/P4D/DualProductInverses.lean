import Submission.P4D.Port436
import Submission.P4D.ActualDualProduct

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem projection_eq_self
    {K A : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hA : A.faces ⊆ K.faces) {x : E} (hx : x ∈ A.space) :
    subcomplexBarycentricProjection K A x = x := by
  obtain ⟨e, he, hxe⟩ := A.mem_space_iff.mp hx
  have hfilter : e.filter (· ∈ A.vertices) = e := by
    apply Finset.filter_eq_self.mpr
    exact fun w hw => A.down_closed he (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  rw [subcomplexBarycentricProjection,
    subcomplexBarycentricMass_eq_sum_filter K A (hA he) hxe,
    subcomplexBarycentricMoment_eq_sum_filter K A (hA he) hxe, hfilter, sum_weights hxe,
    inv_one, one_smul, sum_weights_smul hxe]

theorem projection_eq_of_coordinates_scaled
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {x y : E} {c : ℝ}
    (hc : c ≠ 0)
    (hscale : ∀ w ∈ A.vertices, barycentricCoordinate K w y = c * barycentricCoordinate K w x) :
    subcomplexBarycentricProjection K A y = subcomplexBarycentricProjection K A x := by
  have hmass : subcomplexBarycentricMass K A y = c * subcomplexBarycentricMass K A x := by
    rw [subcomplexBarycentricMass, subcomplexBarycentricMass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w hw => hscale w (Finset.mem_filter.mp hw).2
  have hmoment : subcomplexBarycentricMoment K A y = c • subcomplexBarycentricMoment K A x := by
    rw [subcomplexBarycentricMoment, subcomplexBarycentricMoment, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [hscale w (Finset.mem_filter.mp hw).2, mul_smul]
  rw [subcomplexBarycentricProjection, subcomplexBarycentricProjection, hmass, hmoment,
    smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc, mul_one]

theorem ratio_denominator {c m n : ℝ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m + n = 1 + c) :
    m⁻¹ * c + n⁻¹ * c - (m⁻¹ * c) * (n⁻¹ * c) = c / (m * n) := by
  field_simp [hm, hn]
  linear_combination c * hmn

variable (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)

omit [Finite K.faces] in
theorem actual_coordinate_zero_outside_cones {x w : E}
    (hx : x ∈ (derivedNeighborhoodCell K s).space)
    (hwA : w ∉ (lowerCone K hs).vertices) (hwB : w ∉ (upperCone K hs).vertices) :
    barycentricCoordinate (barycentricSubdivision K) w x = 0 := by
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
  rw [barycentricCoordinate_eq _ he hxe, ite_eq_right]
  intro hwe
  exact (actual_face_vertices_cover K hs he hve hwe).elim hwA hwB

/-- Recombination of the two constructed projections is literally the original point. -/
theorem actual_recombine_projections {x : E} (hx : x ∈ (derivedNeighborhoodCell K s).space) :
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
  obtain ⟨⟨hm, hp⟩, hn, hq⟩ := actual_projections_mem_factors K hs hx
  have hxdual : x ∈ (dualCell L {v} (singleton_centroid_mem_barycentricSubdivision K hs)).space :=
    (derivedNeighborhoodCell_eq_dualCell K hs) ▸ hx
  obtain ⟨hxL, hmax⟩ := (mem_dualVertex_iff_dominates _ _).mp hxdual
  have hc : 0 < c := coordinate_pos_of_dominates hxL hmax
  have hmn : m + n = 1 + c := actual_masses_add K hs hx
  have hvA : v ∈ A.vertices := center_mem_lowerCone K hs
  have hvB : v ∈ B.vertices := center_mem_upperCone K hs
  have hpc := coordinate_projection L A hxL hm v
  have hqc := coordinate_projection L B hxL hn v
  rw [ite_eq_left hvA] at hpc
  rw [ite_eq_left hvB] at hqc
  obtain ⟨_, hcoords, hr⟩ := actual_recombine_mem_and_coordinates K hs hp hq
  have hrL : recombine L v p q ∈ L.space :=
    ((mem_dualVertex_iff_dominates L (singleton_centroid_mem_barycentricSubdivision K hs)).mp
      ((derivedNeighborhoodCell_eq_dualCell K hs) ▸ hr)).1
  apply coordinates_injective L hrL hxL
  intro w
  rw [hcoords w, hpc, hqc, coordinate_projection L A hxL hm w,
    coordinate_projection L B hxL hn w, ratio_denominator hm.ne' hn.ne' hmn]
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
      · have hwx := actual_coordinate_zero_outside_cones K hs hx hwA hwB
        rw [ite_eq_right hwA, ite_eq_right hwB, hwx]
        simp

omit [Finite K.faces] in
theorem actual_recombine_scales {y z : E}
    (hy : y ∈ (lowerFactor K hs).space) (hz : z ∈ (upperFactor K hs).space) :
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
  obtain ⟨hyA, _, _, _⟩ := factor_dominates_in_ambient
    (lowerCone_faces_subset K hs) (center_mem_lowerCone K hs) hy
  obtain ⟨hzB, _, _, _⟩ := factor_dominates_in_ambient
    (upperCone_faces_subset K hs) (center_mem_upperCone K hs) hz
  obtain ⟨_, hcoords, _⟩ := actual_recombine_mem_and_coordinates K hs hy hz
  constructor
  · intro w hwA
    rw [hcoords w]
    by_cases hwv : w = s.centroid ℝ id
    · subst w
      rw [ite_eq_left rfl]
      ring
    · have hwB : w ∉ (upperCone K hs).vertices :=
        fun h => hwv (actual_cone_vertices_inter K hs hwA h)
      rw [ite_eq_right hwv, coordinate_zero_of_not_vertex (upperCone_faces_subset K hs) hzB hwB]
      ring
  · intro w hwB
    rw [hcoords w]
    by_cases hwv : w = s.centroid ℝ id
    · subst w
      rw [ite_eq_left rfl]
      ring
    · have hwA : w ∉ (lowerCone K hs).vertices :=
        fun h => hwv (actual_cone_vertices_inter K hs h hwB)
      rw [ite_eq_right hwv, coordinate_zero_of_not_vertex (lowerCone_faces_subset K hs) hyA hwA]
      ring

/-- Both inverse identities are proved from the constructed maps. -/
theorem actual_projections_recombine {y z : E}
    (hy : y ∈ (lowerFactor K hs).space) (hz : z ∈ (upperFactor K hs).space) :
    subcomplexBarycentricProjection (barycentricSubdivision K) (lowerCone K hs)
      (recombine (barycentricSubdivision K) (s.centroid ℝ id) y z) = y ∧
    subcomplexBarycentricProjection (barycentricSubdivision K) (upperCone K hs)
      (recombine (barycentricSubdivision K) (s.centroid ℝ id) y z) = z := by
  obtain ⟨hyA, _, hapos, _⟩ := factor_dominates_in_ambient
    (lowerCone_faces_subset K hs) (center_mem_lowerCone K hs) hy
  obtain ⟨hzB, _, hbpos, _⟩ := factor_dominates_in_ambient
    (upperCone_faces_subset K hs) (center_mem_upperCone K hs) hz
  obtain ⟨hd, _, _⟩ := actual_recombine_mem_and_coordinates K hs hy hz
  obtain ⟨hscaleA, hscaleB⟩ := actual_recombine_scales K hs hy hz
  exact ⟨(projection_eq_of_coordinates_scaled _ _ (div_ne_zero hbpos.ne' hd.ne') hscaleA).trans
      (projection_eq_self (lowerCone_faces_subset K hs) hyA),
    (projection_eq_of_coordinates_scaled _ _ (div_ne_zero hapos.ne' hd.ne') hscaleB).trans
      (projection_eq_self (upperCone_faces_subset K hs) hzB)⟩

end EdwardsKirbyDerivedHandlePair
