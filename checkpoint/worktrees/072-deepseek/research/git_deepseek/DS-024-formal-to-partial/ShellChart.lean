import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AllIndexDerivedPair

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyExpandedDerivedChart EdwardsKirbyDerivedHandlePair

namespace DSShellGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The index-four chart: the proved round pair, with its factor removed. -/
theorem exists_cell_chart
    (K : Geometry.SimplicialComplex ℝ E) [Finite ↑K.faces]
    (hK : DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifoldWithBoundary 4 K)
    {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (DifferentialGeometry.Topology.PiecewiseLinear.boundaryComplex 4 K).faces)
    (hcard : s.card = 5) :
    ∃ e : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ (derivedNeighborhoodCell K s).space,
      ∀ p, (e p : E) ∈ lowerTrace K s ↔ p.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  obtain ⟨H, hH⟩ := exists_four_round_pair (E := E) K hK hs hsB hcard
  exact ⟨(Homeomorph.prodUnique (RoundDisk 4) (RoundDisk 0)).symm.trans H, fun p => hH ⟨p, 0⟩⟩

end DSShellGeometry
