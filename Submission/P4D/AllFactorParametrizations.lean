import Submission.P4D.Port436
import Submission.P4D.ZeroFactorParametrizations

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

abbrev SupDisk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1

noncomputable def roundSup (n : ℕ) : RoundDisk n ≃ₜ SupDisk n :=
  (simplexRound n).symm.trans
    (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph (ContinuousLinearEquiv.refl ℝ _))

theorem roundSup_symm_boundary_iff {n : ℕ} (p : SupDisk n) :
    ‖((roundSup n).symm p).val‖ = 1 ↔ ‖p.val‖ = 1 := by
  let J : StandardDisk n ≃ₜ SupDisk n :=
    DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph (ContinuousLinearEquiv.refl ℝ _)
  have hJ := DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
    (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)) (J.symm p)
  have hJ' : ‖p.val‖ = 1 ↔ (J.symm p).val ∈ stdSimplexBoundary n := by
    have h'' : (J (J.symm p)).val ∈ sphere (0 : Fin n → ℝ) 1 ↔
        (J.symm p).val ∈ stdSimplexBoundary n :=
      hJ.trans ⟨fun h => ⟨(J.symm p).property, h⟩, fun h => h.2⟩
    simpa only [Homeomorph.apply_symm_apply, mem_sphere, dist_zero_right] using h''
  have hR := simplexRound_symm_boundary_iff ((roundSup n).symm p)
  have heq : (simplexRound n).symm ((roundSup n).symm p) = J.symm p := by
    simp [roundSup, J]
  rw [heq] at hR
  have hR' : ‖((roundSup n).symm p).val‖ = 1 ↔ (J.symm p).val ∈ stdSimplexBoundary n := by
    simpa only [mem_sphere, dist_zero_right] using hR.symm
  exact hR'.trans hJ'.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)

theorem exists_all_round_factor_params {k : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k + 1) (hk : k ≤ 4) :
    (∃ f : RoundDisk k ≃ₜ (lowerFactor K hs).space,
      ∀ p, (f p : E) ∈ (upperLink (lowerCone K hs) {s.centroid ℝ id}).space ↔ ‖p.val‖ = 1) ∧
    (∃ g : RoundDisk (4 - k) ≃ₜ (upperFactor K hs).space,
      ∀ p, (g p : E) ∈ (upperLink (upperCone K hs) {s.centroid ℝ id}).space ↔ ‖p.val‖ = 1) := by
  constructor
  · by_cases hzero : k = 0
    · subst k
      exact exists_lower_zero_round_param K hs hcard
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    exact exists_lower_round_param K hs hcard
  · by_cases hfour : k = 4
    · subst k
      apply exists_upper_zero_round_param K hs
      intro t ht hst
      apply Finset.eq_of_subset_of_card_le hst
      have := hK.card_le K ht
      omega
    exact exists_upper_round_param K hs hK hsB hcard (by omega)

theorem exists_all_sup_factor_params {k : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k + 1) (hk : k ≤ 4) :
    (∃ f : SupDisk k ≃ₜ (lowerFactor K hs).space,
      ∀ p, (f p : E) ∈ (upperLink (lowerCone K hs) {s.centroid ℝ id}).space ↔ ‖p.val‖ = 1) ∧
    (∃ g : SupDisk (4 - k) ≃ₜ (upperFactor K hs).space,
      ∀ p, (g p : E) ∈ (upperLink (upperCone K hs) {s.centroid ℝ id}).space ↔ ‖p.val‖ = 1) := by
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := exists_all_round_factor_params K hs hK hsB hcard hk
  exact ⟨⟨(roundSup k).symm.trans f, fun p => (hf _).trans (roundSup_symm_boundary_iff p)⟩,
    ⟨(roundSup (4 - k)).symm.trans g, fun p => (hg _).trans (roundSup_symm_boundary_iff p)⟩⟩

end EdwardsKirbyExpandedDerivedChart
