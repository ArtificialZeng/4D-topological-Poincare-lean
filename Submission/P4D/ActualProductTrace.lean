import Submission.P4D.Port436
import Submission.P4D.ActualProductHomeomorph

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordinate_pos_mem_vertices {L : Geometry.SimplicialComplex ℝ E} {x w : E}
    (hx : x ∈ L.space) (hw : 0 < barycentricCoordinate L w x) : w ∈ L.vertices := by
  obtain ⟨e, he, hxe⟩ := L.mem_space_iff.mp hx
  have hwe : w ∈ e := by
    by_contra hnot
    rw [barycentricCoordinate_eq L he hxe, ite_eq_right hnot] at hw
    exact lt_irrefl 0 hw
  exact L.down_closed he (Finset.singleton_subset_iff.mpr hwe) (Finset.singleton_nonempty w)

variable (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)

/-- The entire original attaching trace is the entire lower-factor base. -/
theorem actual_recombine_mem_lowerTrace_iff {y z : E}
    (hy : y ∈ (lowerFactor K hs).space) (hz : z ∈ (upperFactor K hs).space) :
    recombine (barycentricSubdivision K) (s.centroid ℝ id) y z ∈ lowerTrace K s ↔
      y ∈ (upperLink (lowerCone K hs) {s.centroid ℝ id}).space := by
  let L := barycentricSubdivision K
  let v := s.centroid ℝ id
  let A := lowerCone K hs
  obtain ⟨hyA, _, hapos, _⟩ := factor_dominates_in_ambient
    (lowerCone_faces_subset K hs) (center_mem_lowerCone K hs) hy
  obtain ⟨_, _, hbpos, _⟩ := factor_dominates_in_ambient
    (upperCone_faces_subset K hs) (center_mem_upperCone K hs) hz
  obtain ⟨hd, _, hx⟩ := actual_recombine_mem_and_coordinates K hs hy hz
  have hscale := (actual_recombine_scales K hs hy hz).1
  have hvA : v ∈ A.vertices := center_mem_lowerCone K hs
  have hscalev := hscale v hvA
  have hnz : barycentricCoordinate L v z /
      (barycentricCoordinate L v y + barycentricCoordinate L v z -
        barycentricCoordinate L v y * barycentricCoordinate L v z) ≠ 0 :=
    div_ne_zero hbpos.ne' hd.ne'
  constructor
  · intro hxt
    obtain ⟨_, t, htne, hts, htie⟩ := (mem_lowerTrace_iff_lower_tie K hs).mp hxt
    have htK := K.down_closed hs hts.subset htne
    have htB : t ∈ (simplexBoundary s (K.indep hs)).faces := ⟨hts.subset, htne, hts.ne⟩
    have hwL : t.centroid ℝ id ∈ (barycentricSubdivision (simplexBoundary s (K.indep hs))).vertices :=
      singleton_centroid_mem_barycentricSubdivision _ htB
    have hwA : t.centroid ℝ id ∈ A.vertices :=
      (mem_cone_vertices_iff _).mpr (Or.inr hwL)
    have hwv : t.centroid ℝ id ≠ v := by
      intro h
      exact hts.ne (injOn_faces_of_mem_openSimplex K
        (centroid_mem_openSimplex_of_mem_faces K) htK hs h)
    apply (mem_dualVertex_base_iff_tie A (center_mem_lowerCone K hs)).mpr
    refine ⟨hy, t.centroid ℝ id, hwv, ?_⟩
    rw [coordinate_subcomplex_eq (lowerCone_faces_subset K hs) hyA _,
      coordinate_subcomplex_eq (lowerCone_faces_subset K hs) hyA v]
    apply mul_left_cancel₀ hnz
    rw [← hscale _ hwA, ← hscalev]
    exact htie
  · intro hybase
    obtain ⟨_, w, hwv, hwtie⟩ :=
      (mem_dualVertex_base_iff_tie A (center_mem_lowerCone K hs)).mp hybase
    have hwpos : 0 < barycentricCoordinate A w y := by
      rw [hwtie, coordinate_subcomplex_eq (lowerCone_faces_subset K hs) hyA v]
      exact hapos
    have hwA := coordinate_pos_mem_vertices hyA hwpos
    have hwLower : w ∈ (barycentricSubdivision (simplexBoundary s (K.indep hs))).vertices :=
      ((mem_cone_vertices_iff _).mp hwA).resolve_left hwv
    obtain ⟨t, htB, htw⟩ := exists_eq_centroid_of_singleton_mem_barycentricSubdivision
      (simplexBoundary s (K.indep hs)) hwLower
    have hts : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨htB.1, htB.2.2⟩
    apply (mem_lowerTrace_iff_lower_tie K hs).mpr
    refine ⟨hx, t, htB.2.1, hts, ?_⟩
    rw [htw, hscale _ hwA, hscalev,
      ← coordinate_subcomplex_eq (lowerCone_faces_subset K hs) hyA w,
      ← coordinate_subcomplex_eq (lowerCone_faces_subset K hs) hyA v, hwtie]

variable [FiniteDimensional ℝ E] [Finite K.faces]

theorem lowerFactor_boundary_eq_base (hcard : s.card = 3) :
    (boundaryComplex 2 (lowerFactor K hs)).space =
      (upperLink (lowerCone K hs) {s.centroid ℝ id}).space := by
  let A := lowerCone K hs
  let v := s.centroid ℝ id
  let _ : Finite A.faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (lowerCone_faces_subset K hs)).to_subtype
  let _ : Finite (upperLink A {v}).faces := (upperLink_faces_finite _ _).to_subtype
  have hlink : SimplicialComplex.geometricLink A {v} =
      barycentricSubdivision (simplexBoundary s (K.indep hs)) := by
    apply Geometry.SimplicialComplex.ext
    exact geometricLink_coneComplex_faces _
  have hsphere : IsPLSphere 1 (SimplicialComplex.geometricLink A {v}).space := by
    rw [hlink]
    exact lowerLink_isPLSphere_one K hs hcard
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_upperLink A (center_mem_lowerCone K hs)
  exact (isConeBase_upperLink A (center_mem_lowerCone K hs)).boundaryComplex_space_of_isPLSphere
    (hsphere.of_isPLHomeomorphOn hf.symm)

theorem exists_lowerFactor_boundary_parametrization (hcard : s.card = 3) :
    ∃ g : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (lowerFactor K hs).space ∧
      g '' stdSimplexBoundary 2 = (upperLink (lowerCone K hs) {s.centroid ℝ id}).space := by
  let _ : Finite (lowerCone K hs).faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (lowerCone_faces_subset K hs)).to_subtype
  let _ : Finite (lowerFactor K hs).faces := (dualCell_faces_finite _ _).to_subtype
  obtain ⟨g, hg⟩ := lowerFactor_isPLBall_two K hs hcard
  refine ⟨g, hg, ?_⟩
  have h := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex (lowerFactor K hs) hg
  rw [simplexBoundary_stdVertices_space] at h
  exact h.symm.trans (lowerFactor_boundary_eq_base K hs hcard)

end EdwardsKirbyDerivedHandlePair
