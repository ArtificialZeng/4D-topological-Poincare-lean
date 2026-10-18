import PhysicalProtectedChart
import NonemptyIndexTwoExample

open Set Metric Classical Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair EdwardsKirbyUniformHandle

noncomputable local instance : DecidableEq FourSpace := fun a b => Classical.propDecidable (a = b)

/-- The actual finite R4 example from the accepted closed-pair construction now
has a genuine ambient open chart with strict core margin. -/
theorem exists_nonempty_actual_open_chart :
    ∃ K : Geometry.SimplicialComplex ℝ FourSpace, K.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 4 K ∧
      ∃ s : Finset FourSpace, s ∈ K.faces ∧ s.card = 3 ∧
        s ∉ (boundaryComplex 4 K).faces ∧ (derivedNeighborhoodCell K s).space.Nonempty ∧
        ∃ c : OpenPartialHomeomorph E4 FourSpace,
          c.source = univ ∧
          ∀ v : E4, c v ∈ (derivedNeighborhoodCell K s).space ↔
            v ∈ targetSet (2 : Index) ∧ freeSize (2 : Index) v ≤ 1 / 2 := by
  obtain ⟨K, hfinite, hK, s, hs, hcard, hsB⟩ := exists_actual_indexTwo_input
  let _ : Finite K.faces := hfinite.to_subtype
  obtain ⟨c, _, _, hsource, _, _, hcell, _⟩ := exists_physical_protected_chart K hs
    (2 : Index) (by simp [FourSpace]) hK hsB hcard
    ⊤ univ ∅ isOpen_univ isClosed_empty (subset_univ _)
    (by simp) (subset_univ _) ∅ (empty_subset _) (by simp) ∅ (by simp)
  exact ⟨K, hfinite, hK, s, hs, hcard, hsB, (hK.isPLBall_derivedNeighborhoodCell hs).nonempty,
    c, hsource, hcell⟩

end EdwardsKirbyExpandedDerivedChart
