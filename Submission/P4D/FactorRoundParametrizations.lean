import Submission.P4D.Port436
import Submission.P4D.AllIndexDerivedPair

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_round_dual_param {m : ℕ} (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {v : E} (hv : {v} ∈ L.faces)
    (hS : IsPLSphere m (SimplicialComplex.geometricLink L {v}).space) :
    ∃ f : RoundDisk (m + 1) ≃ₜ (dualCell L {v} hv).space,
      ∀ p, (f p : E) ∈ (upperLink L {v}).space ↔ ‖p.val‖ = 1 := by
  let _ : Finite (upperLink L {v}).faces := (upperLink_faces_finite _ _).to_subtype
  let _ : Finite (dualCell L {v} hv).faces := (dualCell_faces_finite _ _).to_subtype
  obtain ⟨u, hu⟩ := exists_isPLHomeomorphOn_upperLink L hv
  have hUs : IsPLSphere m (upperLink L {v}).space := hS.of_isPLHomeomorphOn hu.symm
  have hball := (isConeBase_upperLink L hv).isPLBall_of_isPLSphere hUs
  obtain ⟨g, hg⟩ := hball
  have hbd : (boundaryComplex (m + 1) (dualCell L {v} hv)).space = (upperLink L {v}).space :=
    (isConeBase_upperLink L hv).boundaryComplex_space_of_isPLSphere hUs
  have hgB : g '' stdSimplexBoundary (m + 1) = (upperLink L {v}).space := by
    have h := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex (dualCell L {v} hv) hg
    rw [simplexBoundary_stdVertices_space] at h
    exact h.symm.trans hbd
  let f := (simplexRound (m + 1)).symm.trans hg.homeomorph
  refine ⟨f, fun p => ?_⟩
  have hp : g ((simplexRound (m + 1)).symm p).val ∈ (upperLink L {v}).space ↔
      ((simplexRound (m + 1)).symm p).val ∈ stdSimplexBoundary (m + 1) := by
    constructor
    · intro h
      obtain ⟨q, hq, heq⟩ := hgB.symm ▸ h
      exact (hg.bijOn.injOn hq.1 ((simplexRound (m + 1)).symm p).property heq) ▸ hq
    · intro h
      exact hgB ▸ mem_image_of_mem g h
  exact hp.trans ((simplexRound_symm_boundary_iff p).trans (by simp only [mem_sphere, dist_zero_right]))

variable (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)

theorem exists_lower_round_param {m : ℕ} (hcard : s.card = m + 2) :
    ∃ f : RoundDisk (m + 1) ≃ₜ (lowerFactor K hs).space,
      ∀ p, (f p : E) ∈ (upperLink (lowerCone K hs) {s.centroid ℝ id}).space ↔ ‖p.val‖ = 1 := by
  let _ : Finite (lowerCone K hs).faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (lowerCone_faces_subset K hs)).to_subtype
  have hlink : SimplicialComplex.geometricLink (lowerCone K hs) {s.centroid ℝ id} =
      barycentricSubdivision (simplexBoundary s (K.indep hs)) := by
    apply Geometry.SimplicialComplex.ext
    exact geometricLink_coneComplex_faces _
  apply exists_round_dual_param (lowerCone K hs) (center_mem_lowerCone K hs)
  rw [hlink]
  exact lowerLink_isPLSphere K hs hcard

theorem exists_upper_round_param {k : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k + 1) (hk : k ≤ 3) :
    ∃ f : RoundDisk (4 - k) ≃ₜ (upperFactor K hs).space,
      ∀ p, (f p : E) ∈ (upperLink (upperCone K hs) {s.centroid ℝ id}).space ↔ ‖p.val‖ = 1 := by
  let _ : Finite (upperCone K hs).faces :=
    ((Set.toFinite (barycentricSubdivision K).faces).subset (upperCone_faces_subset K hs)).to_subtype
  have hlink : SimplicialComplex.geometricLink (upperCone K hs) {s.centroid ℝ id} = upperLink K s := by
    apply Geometry.SimplicialComplex.ext
    exact geometricLink_coneComplex_faces _
  have hS : IsPLSphere (3 - k) (SimplicialComplex.geometricLink (upperCone K hs) {s.centroid ℝ id}).space := by
    rw [hlink]
    exact upperLink_isPLSphere K hs hK hsB hcard hk
  have hh := exists_round_dual_param (upperCone K hs) (center_mem_upperCone K hs) hS
  have heq : 3 - k + 1 = 4 - k := by omega
  exact heq ▸ hh

end EdwardsKirbyExpandedDerivedChart
