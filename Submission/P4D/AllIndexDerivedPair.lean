import Submission.P4D.Port436
import Submission.P4D.AllIndexFactors
import Submission.P4D.DifferentialGeometry.Topology.Simplex.NormedBall

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

abbrev StandardDisk (n : ℕ) := Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))
abbrev RoundDisk (n : ℕ) := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

noncomputable def simplexRound (n : ℕ) : StandardDisk n ≃ₜ RoundDisk n :=
  DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
    (EuclideanSpace.equiv (Fin n) ℝ).symm

theorem simplexRound_symm_boundary_iff {n : ℕ} (p : RoundDisk n) :
    ((simplexRound n).symm p).val ∈ stdSimplexBoundary n ↔
      p.val ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  have h := DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
    (EuclideanSpace.equiv (Fin n) ℝ).symm ((simplexRound n).symm p)
  have h' : (simplexRound n ((simplexRound n).symm p)).val ∈
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
      ((simplexRound n).symm p).val ∈ stdSimplexBoundary n :=
    h.trans ⟨fun hp => ⟨((simplexRound n).symm p).property, hp⟩, fun hp => hp.2⟩
  simpa only [Homeomorph.apply_symm_apply] using h'.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]

theorem exists_middle_standard_pair {k : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary 4 K) {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k + 1)
    (hk0 : 0 < k) (hk3 : k ≤ 3) :
    ∃ H : (StandardDisk k × StandardDisk (4 - k)) ≃ₜ (derivedNeighborhoodCell K s).space,
      ∀ p, (H p : E) ∈ lowerTrace K s ↔ p.1.val ∈ stdSimplexBoundary k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
  obtain ⟨g, hg, hgB⟩ := exists_lowerFactor_boundary_parametrization K hs hcard
  obtain ⟨u, hu⟩ := upperFactor_isPLBall K hs hK hsB hcard hk3
  let H := (hg.homeomorph.prodCongr hu.homeomorph).trans (actualProductHomeomorph K hs)
  have hstd (p : StandardDisk (m + 1)) :
      g p.val ∈ (upperLink (lowerCone K hs) {s.centroid ℝ id}).space ↔
        p.val ∈ stdSimplexBoundary (m + 1) := by
    constructor
    · intro hp
      obtain ⟨q, hq, heq⟩ := hgB.symm ▸ hp
      have hqp : q = p.val := hg.bijOn.injOn hq.1 p.property heq
      exact hqp ▸ hq
    · intro hp
      exact hgB ▸ mem_image_of_mem g hp
  refine ⟨H, fun p => ?_⟩
  change recombine (barycentricSubdivision K) (s.centroid ℝ id) (g p.1.val) (u p.2.val) ∈
    lowerTrace K s ↔ p.1.val ∈ stdSimplexBoundary (m + 1)
  exact (actual_recombine_mem_lowerTrace_iff K hs
    (hg.bijOn.mapsTo p.1.property) (hu.bijOn.mapsTo p.2.property)).trans (hstd p.1)

omit [FiniteDimensional ℝ E] [Finite K.faces] in
theorem lowerTrace_eq_empty_of_card_one {s : Finset E} (hcard : s.card = 1) :
    lowerTrace K s = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨_, hx⟩
  obtain ⟨t, ⟨htne, hts⟩, _⟩ := mem_iUnion₂.mp hx
  have := Finset.card_pos.mpr htne
  have := Finset.card_lt_card hts
  omega

noncomputable instance : Unique (RoundDisk 0) where
  default := ⟨0, by simp⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

theorem exists_zero_round_pair
    (hK : IsCombinatorialManifoldWithBoundary 4 K) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = 1) :
    ∃ H : (RoundDisk 0 × RoundDisk 4) ≃ₜ (derivedNeighborhoodCell K s).space,
      ∀ p, (H p : E) ∈ lowerTrace K s ↔
        p.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
  obtain ⟨g, hg⟩ := hK.isPLBall_derivedNeighborhoodCell hs
  let H := (Homeomorph.uniqueProd (RoundDisk 0) (RoundDisk 4)).trans
    ((simplexRound 4).symm.trans hg.homeomorph)
  refine ⟨H, fun p => ?_⟩
  rw [lowerTrace_eq_empty_of_card_one K hcard]
  have hp : p.1.val = 0 := Subsingleton.elim _ _
  simp [hp]

theorem exists_four_round_pair
    (hK : IsCombinatorialManifoldWithBoundary 4 K) {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = 5) :
    ∃ H : (RoundDisk 4 × RoundDisk 0) ≃ₜ (derivedNeighborhoodCell K s).space,
      ∀ p, (H p : E) ∈ lowerTrace K s ↔
        p.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hmax : ∀ t ∈ K.faces, s ⊆ t → s = t := by
    intro t ht hst
    apply Finset.eq_of_subset_of_card_le hst
    have := hK.card_le K ht
    omega
  obtain ⟨g, hg, hgB⟩ := exists_maximal_interior_pair K hK hs hsB hmax
  let H := (Homeomorph.prodUnique (RoundDisk 4) (RoundDisk 0)).trans
    ((simplexRound 4).symm.trans hg.homeomorph)
  refine ⟨H, fun p => ?_⟩
  have hp : g ((simplexRound 4).symm p.1).val ∈ lowerTrace K s ↔
      ((simplexRound 4).symm p.1).val ∈ stdSimplexBoundary 4 := by
    constructor
    · intro h
      obtain ⟨q, hq, heq⟩ := hgB.symm ▸ h
      have hqp : q = ((simplexRound 4).symm p.1).val :=
        hg.bijOn.injOn hq.1 ((simplexRound 4).symm p.1).property heq
      exact hqp ▸ hq
    · intro h
      exact hgB ▸ mem_image_of_mem g h
  exact hp.trans (simplexRound_symm_boundary_iff p.1)

/-- All five genuine original 4D handle pairs, including both endpoints. -/
theorem exists_all_index_derived_pair {k : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary 4 K) {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k + 1) (hk : k ≤ 4) :
    ∃ H : (RoundDisk k × RoundDisk (4 - k)) ≃ₜ (derivedNeighborhoodCell K s).space,
      (∀ p, (H p : E) ∈ lowerTrace K s ↔
        p.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1) ∧
      (fun p => (H p : E)) ''
        {p | p.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1} = lowerTrace K s := by
  have hex : ∃ H : (RoundDisk k × RoundDisk (4 - k)) ≃ₜ (derivedNeighborhoodCell K s).space,
      ∀ p, (H p : E) ∈ lowerTrace K s ↔
        p.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    by_cases hk0 : k = 0
    · subst k
      exact exists_zero_round_pair K hK hs hcard
    by_cases hk4 : k = 4
    · subst k
      exact exists_four_round_pair K hK hs hsB hcard
    obtain ⟨F, hF⟩ := exists_middle_standard_pair K hK hs hsB hcard (by omega) (by omega)
    let H := ((simplexRound k).symm.prodCongr (simplexRound (4 - k)).symm).trans F
    refine ⟨H, fun p => ?_⟩
    exact (hF ((simplexRound k).symm p.1, (simplexRound (4 - k)).symm p.2)).trans
      (simplexRound_symm_boundary_iff p.1)
  obtain ⟨H, hH⟩ := hex
  refine ⟨H, hH, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨p, hp, rfl⟩
    exact (hH p).mpr hp
  · intro x hx
    let q : (derivedNeighborhoodCell K s).space := ⟨x, hx.1⟩
    refine ⟨H.symm q, (hH _).mp ?_, ?_⟩
    · simpa only [Homeomorph.apply_symm_apply] using hx
    · exact congrArg Subtype.val (H.apply_symm_apply q)

end EdwardsKirbyExpandedDerivedChart
