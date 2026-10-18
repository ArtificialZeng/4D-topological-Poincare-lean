import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ActualOpenChart

/-!
An unproved, source-faithful top-dimensional derived-cell shell contract.
This file only defines a proposition; it asserts no instance of that proposition.
The cell, whole attaching trace, and the small hole all use the same produced chart.
-/

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace LashofTopCellShellContract

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The missing supported shell producer for an actual maximal interior face.

The supplied data are the genuine finite combinatorial four-manifold, its original
five-vertex nonboundary face, an open neighborhood of its entire proper-face trace,
and a prescribed radius. The chart and ambient homeomorphism are outputs.

`B = c '' closedBall 0 ρ` is the one small hole used in the shell conclusion;
its doubled carrier is contained in the interior of the SAME original cell.
No theorem in this file claims this proposition is inhabited. -/
def TopCellShellContract (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop := by
  classical
  exact ∀ (_h4 : Module.finrank ℝ E = 4)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (_hR : IsCombinatorialManifoldWithBoundary 4 R)
    (s : Finset E) (_hs : s ∈ R.faces)
    (_hsB : s ∉ (boundaryComplex 4 R).faces) (_hcard : s.card = 5)
    (V : TopologicalSpace.Opens E)
    (_htrace : EdwardsKirbyDerivedHandlePair.lowerTrace R s ⊆ V)
    (ρ : ℝ) (_hρ : 0 < ρ) (_hρhalf : ρ < 1 / 2),
    ∃ c : OpenPartialHomeomorph E4 E,
      c.source = univ ∧
      c '' closedBall (0 : E4) 1 = (derivedNeighborhoodCell R s).space ∧
      c '' sphere (0 : E4) 1 = EdwardsKirbyDerivedHandlePair.lowerTrace R s ∧
      c '' closedBall (0 : E4) (2 * ρ) ⊆ interior (derivedNeighborhoodCell R s).space ∧
      ∃ H : E ≃ₜ E,
        H '' (derivedNeighborhoodCell R s).space = (derivedNeighborhoodCell R s).space ∧
        H '' ((derivedNeighborhoodCell R s).space \ c '' closedBall (0 : E4) ρ) ⊆ V ∧
        (∀ x : E, x ∉ interior (derivedNeighborhoodCell R s).space → H x = x) ∧
        ∃ O : TopologicalSpace.Opens E,
          EdwardsKirbyDerivedHandlePair.lowerTrace R s ⊆ O ∧
          ∀ x : E, x ∈ O → H x = x

end LashofTopCellShellContract
