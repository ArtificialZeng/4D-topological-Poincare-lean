import Submission.P4D.Port436
import Submission.P4D.DualCellCoordinates

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)

include hs

theorem actual_lower_faces_in_link :
    (barycentricSubdivision (simplexBoundary s (K.indep hs))).faces ⊆
      (SimplicialComplex.geometricLink (barycentricSubdivision K) {s.centroid ℝ id}).faces := by
  rw [centroid_link_eq_actualLowerUpperJoin K hs]
  intro a ha
  exact ⟨a, ∅, Or.inr ha, Or.inl rfl,
    Or.inl ((barycentricSubdivision _).nonempty_of_mem_faces ha), (Finset.union_empty a).symm⟩

theorem actual_upper_faces_in_link :
    (upperLink K s).faces ⊆
      (SimplicialComplex.geometricLink (barycentricSubdivision K) {s.centroid ℝ id}).faces := by
  rw [centroid_link_eq_actualLowerUpperJoin K hs]
  intro a ha
  exact ⟨∅, a, Or.inl rfl, Or.inr ha,
    Or.inr ((upperLink K s).nonempty_of_mem_faces ha), (Finset.empty_union a).symm⟩

noncomputable def lowerCone : Geometry.SimplicialComplex ℝ E :=
  coneComplex ((isConeBase_geometricLink (barycentricSubdivision K)).of_faces_subset
    (actual_lower_faces_in_link K hs))

noncomputable def upperCone : Geometry.SimplicialComplex ℝ E :=
  coneComplex ((isConeBase_geometricLink (barycentricSubdivision K)).of_faces_subset
    (actual_upper_faces_in_link K hs))

theorem center_mem_lowerCone : {s.centroid ℝ id} ∈ (lowerCone K hs).faces := Or.inr (Or.inl rfl)
theorem center_mem_upperCone : {s.centroid ℝ id} ∈ (upperCone K hs).faces := Or.inr (Or.inl rfl)

noncomputable def lowerFactor : Geometry.SimplicialComplex ℝ E :=
  dualCell (lowerCone K hs) {s.centroid ℝ id} (center_mem_lowerCone K hs)

noncomputable def upperFactor : Geometry.SimplicialComplex ℝ E :=
  dualCell (upperCone K hs) {s.centroid ℝ id} (center_mem_upperCone K hs)

omit hs in
theorem cone_subcomplex_of_link
    {L A : Geometry.SimplicialComplex ℝ E} {v : E}
    (hv : {v} ∈ L.faces)
    (hA : A.faces ⊆ (SimplicialComplex.geometricLink L {v}).faces) :
    (coneComplex ((isConeBase_geometricLink L).of_faces_subset hA)).faces ⊆ L.faces := by
  rintro e (he | rfl | ⟨f, hf, rfl⟩)
  · exact (SimplicialComplex.geometricLink_le _ _) (hA he)
  · exact hv
  · exact (SimplicialComplex.mem_geometricLink_singleton L v f).mp (hA hf) |>.2.2

theorem lowerCone_faces_subset :
    (lowerCone K hs).faces ⊆ (barycentricSubdivision K).faces :=
  cone_subcomplex_of_link (singleton_centroid_mem_barycentricSubdivision K hs)
    (actual_lower_faces_in_link K hs)

theorem upperCone_faces_subset :
    (upperCone K hs).faces ⊆ (barycentricSubdivision K).faces :=
  cone_subcomplex_of_link (singleton_centroid_mem_barycentricSubdivision K hs)
    (actual_upper_faces_in_link K hs)

variable [FiniteDimensional ℝ E] [Finite K.faces]

omit [Finite K.faces] in
theorem lowerLink_isPLSphere_one (hcard : s.card = 3) :
    IsPLSphere 1 (barycentricSubdivision (simplexBoundary s (K.indep hs))).space := by
  rw [(barycentricSubdivision_isSubdivision _).space_eq,
    simplexBoundary_space s (K.indep hs) (by omega)]
  exact isPLSphere_biUnion_erase s (K.indep hs) hcard

theorem upperLink_isPLSphere_one
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = 3) :
    IsPLSphere 1 (upperLink K s).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_upperLink K hs
  exact (hK.isPLSphere_geometricLink_of_not_mem_boundaryComplex K hs hsB hcard
    (by decide : 2 ≤ 3)).of_isPLHomeomorphOn hf.symm

omit [Finite K.faces] in
theorem lowerCone_isPLBall_two (hcard : s.card = 3) : IsPLBall 2 (lowerCone K hs).space := by
  let _ : Finite (simplexBoundary s (K.indep hs)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  exact ((isConeBase_geometricLink (barycentricSubdivision K)).of_faces_subset
    (actual_lower_faces_in_link K hs)).isPLBall_of_isPLSphere (lowerLink_isPLSphere_one K hs hcard)

theorem upperCone_isPLBall_two
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = 3) :
    IsPLBall 2 (upperCone K hs).space := by
  let _ : Finite (upperLink K s).faces := (upperLink_faces_finite _ _).to_subtype
  exact ((isConeBase_geometricLink (barycentricSubdivision K)).of_faces_subset
    (actual_upper_faces_in_link K hs)).isPLBall_of_isPLSphere
      (upperLink_isPLSphere_one K hs hK hsB hcard)

theorem lowerFactor_isPLBall_two (hcard : s.card = 3) : IsPLBall 2 (lowerFactor K hs).space := by
  let _ : Finite (lowerCone K hs).faces :=
    (Set.toFinite (barycentricSubdivision K).faces |>.subset (lowerCone_faces_subset K hs)).to_subtype
  exact (lowerCone_isPLBall_two K hs hcard).isCombinatorialManifoldWithBoundary.isPLBall_dualCell
    (lowerCone K hs) (center_mem_lowerCone K hs) (k := 0) (Finset.card_singleton _)
      (by decide : 0 ≤ 1)

theorem upperFactor_isPLBall_two
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = 3) :
    IsPLBall 2 (upperFactor K hs).space := by
  let _ : Finite (upperCone K hs).faces :=
    (Set.toFinite (barycentricSubdivision K).faces |>.subset (upperCone_faces_subset K hs)).to_subtype
  exact (upperCone_isPLBall_two K hs hK hsB hcard).isCombinatorialManifoldWithBoundary.isPLBall_dualCell
    (upperCone K hs) (center_mem_upperCone K hs) (k := 0) (Finset.card_singleton _)
      (by decide : 0 ≤ 1)

end EdwardsKirbyDerivedHandlePair
