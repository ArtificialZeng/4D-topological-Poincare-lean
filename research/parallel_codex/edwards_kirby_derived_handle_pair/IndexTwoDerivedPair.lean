import ActualProductTrace
import DifferentialGeometry.Topology.Simplex.NormedBall

open Set Metric Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

abbrev StandardTwoDisk := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
abbrev RoundTwoDisk := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]

/-- Actual index-two pair. The same original cell and every point of the original
lower-face trace occur in the conclusion; no desired pair map is an input. -/
theorem exists_indexTwo_standard_pair
    (hK : IsCombinatorialManifoldWithBoundary 4 K) {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = 3) :
    ∃ H : (StandardTwoDisk × StandardTwoDisk) ≃ₜ (derivedNeighborhoodCell K s).space,
      ∀ p, (H p : E) ∈ lowerTrace K s ↔ p.1.val ∈ stdSimplexBoundary 2 := by
  obtain ⟨g, hg, hgB⟩ := exists_lowerFactor_boundary_parametrization K hs hcard
  obtain ⟨u, hu⟩ := upperFactor_isPLBall_two K hs hK hsB hcard
  let H := ((hg.homeomorph).prodCongr (hu.homeomorph)).trans (actualProductHomeomorph K hs)
  have hstd (p : StandardTwoDisk) :
      g p.val ∈ (upperLink (lowerCone K hs) {s.centroid ℝ id}).space ↔
        p.val ∈ stdSimplexBoundary 2 := by
    constructor
    · intro hp
      obtain ⟨q, hq, heq⟩ := hgB.symm ▸ hp
      have hqp : q = p.val := hg.bijOn.injOn hq.1 p.property heq
      exact hqp ▸ hq
    · intro hp
      exact hgB ▸ mem_image_of_mem g hp
  refine ⟨H, fun p => ?_⟩
  change recombine (barycentricSubdivision K) (s.centroid ℝ id) (g p.1.val) (u p.2.val) ∈
    lowerTrace K s ↔ p.1.val ∈ stdSimplexBoundary 2
  exact (actual_recombine_mem_lowerTrace_iff K hs
    (hg.bijOn.mapsTo p.1.property) (hu.bijOn.mapsTo p.2.property)).trans (hstd p.1)

/-- The target uses genuine round two-disks and the whole attaching cylinder. -/
theorem exists_indexTwo_derived_pair
    (hK : IsCombinatorialManifoldWithBoundary 4 K) {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = 3) :
    ∃ H : (RoundTwoDisk × RoundTwoDisk) ≃ₜ (derivedNeighborhoodCell K s).space,
      (∀ p, (H p : E) ∈ lowerTrace K s ↔ p.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (fun p => (H p : E)) ''
        {p | p.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} = lowerTrace K s := by
  obtain ⟨F, hF⟩ := exists_indexTwo_standard_pair K hK hs hsB hcard
  let J : StandardTwoDisk ≃ₜ RoundTwoDisk :=
    DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let H := (J.symm.prodCongr J.symm).trans F
  have hJ (p : RoundTwoDisk) : (J.symm p).val ∈ stdSimplexBoundary 2 ↔
      p.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    have h := DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (J.symm p)
    have h' : (J (J.symm p)).val ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
        (J.symm p).val ∈ stdSimplexBoundary 2 :=
      h.trans ⟨fun hp => ⟨(J.symm p).property, hp⟩, fun hp => hp.2⟩
    simpa only [Homeomorph.apply_symm_apply] using h'.symm
  have hpair (p : RoundTwoDisk × RoundTwoDisk) :
      (H p : E) ∈ lowerTrace K s ↔ p.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (hF (J.symm p.1, J.symm p.2)).trans (hJ p.1)
  refine ⟨H, hpair, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨p, hp, rfl⟩
    exact (hpair p).mpr hp
  · intro x hx
    let q : (derivedNeighborhoodCell K s).space := ⟨x, hx.1⟩
    refine ⟨H.symm q, (hpair _).mp ?_, ?_⟩
    · simpa only [Homeomorph.apply_symm_apply] using hx
    · exact congrArg Subtype.val (H.apply_symm_apply q)

end EdwardsKirbyDerivedHandlePair
