import Submission.P4D.Port436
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
  [FiniteDimensional ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)

include hs

theorem lowerLink_isPLSphere {m : ℕ} (hcard : s.card = m + 2) :
    IsPLSphere m (barycentricSubdivision (simplexBoundary s (K.indep hs))).space := by
  rw [(barycentricSubdivision_isSubdivision _).space_eq,
    simplexBoundary_space s (K.indep hs) (by omega)]
  exact isPLSphere_biUnion_erase s (K.indep hs) hcard

theorem lowerCone_isPLBall {m : ℕ} (hcard : s.card = m + 2) :
    IsPLBall (m + 1) (lowerCone K hs).space := by
  let _ : Finite (simplexBoundary s (K.indep hs)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  exact ((isConeBase_geometricLink (barycentricSubdivision K)).of_faces_subset
    (actual_lower_faces_in_link K hs)).isPLBall_of_isPLSphere
      (lowerLink_isPLSphere K hs hcard)

variable [Finite K.faces]

theorem lowerFactor_isPLBall {m : ℕ} (hcard : s.card = m + 2) :
    IsPLBall (m + 1) (lowerFactor K hs).space := by
  let _ : Finite (lowerCone K hs).faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (lowerCone_faces_subset K hs)).to_subtype
  simpa only [lowerFactor, Nat.sub_zero] using
    (lowerCone_isPLBall K hs hcard).isCombinatorialManifoldWithBoundary.isPLBall_dualCell
      (lowerCone K hs) (center_mem_lowerCone K hs) (k := 0) (Finset.card_singleton _)
        (Nat.zero_le m)

theorem upperLink_isPLSphere {k : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k + 1) (hk : k ≤ 3) :
    IsPLSphere (3 - k) (upperLink K s).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_upperLink K hs
  exact (hK.isPLSphere_geometricLink_of_not_mem_boundaryComplex K hs hsB hcard hk).of_isPLHomeomorphOn hf.symm

theorem upperCone_isPLBall {k : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k + 1) (hk : k ≤ 3) :
    IsPLBall (4 - k) (upperCone K hs).space := by
  let _ : Finite (upperLink K s).faces := (upperLink_faces_finite _ _).to_subtype
  have h := ((isConeBase_geometricLink (barycentricSubdivision K)).of_faces_subset
    (actual_upper_faces_in_link K hs)).isPLBall_of_isPLSphere
      (upperLink_isPLSphere K hs hK hsB hcard hk)
  exact (show 3 - k + 1 = 4 - k by omega) ▸ h

theorem upperFactor_isPLBall {k : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k + 1) (hk : k ≤ 3) :
    IsPLBall (4 - k) (upperFactor K hs).space := by
  let _ : Finite (upperCone K hs).faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (upperCone_faces_subset K hs)).to_subtype
  have hdim : 4 - k = (3 - k) + 1 := by omega
  have hball : IsPLBall ((3 - k) + 1) (upperCone K hs).space :=
    hdim ▸ upperCone_isPLBall K hs hK hsB hcard hk
  simpa only [upperFactor, Nat.sub_zero, hdim] using
    hball.isCombinatorialManifoldWithBoundary.isPLBall_dualCell
      (upperCone K hs) (center_mem_upperCone K hs) (k := 0) (Finset.card_singleton _)
        (Nat.zero_le (3 - k))

theorem lowerFactor_boundary_eq_base {m : ℕ} (hcard : s.card = m + 2) :
    (boundaryComplex (m + 1) (lowerFactor K hs)).space =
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
  have hsphere : IsPLSphere m (SimplicialComplex.geometricLink A {v}).space := by
    rw [hlink]
    exact lowerLink_isPLSphere K hs hcard
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_upperLink A (center_mem_lowerCone K hs)
  exact (isConeBase_upperLink A (center_mem_lowerCone K hs)).boundaryComplex_space_of_isPLSphere
    (hsphere.of_isPLHomeomorphOn hf.symm)

theorem exists_lowerFactor_boundary_parametrization {m : ℕ} (hcard : s.card = m + 2) :
    ∃ g : (Fin (m + 2) → ℝ) → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) (lowerFactor K hs).space ∧
      g '' stdSimplexBoundary (m + 1) = (upperLink (lowerCone K hs) {s.centroid ℝ id}).space := by
  let _ : Finite (lowerCone K hs).faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (lowerCone_faces_subset K hs)).to_subtype
  let _ : Finite (lowerFactor K hs).faces := (dualCell_faces_finite _ _).to_subtype
  obtain ⟨g, hg⟩ := lowerFactor_isPLBall K hs hcard
  refine ⟨g, hg, ?_⟩
  have h := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex (lowerFactor K hs) hg
  rw [simplexBoundary_stdVertices_space] at h
  exact h.symm.trans (lowerFactor_boundary_eq_base K hs hcard)

end EdwardsKirbyExpandedDerivedChart
