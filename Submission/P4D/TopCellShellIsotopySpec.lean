import Submission.P4D.Port436
import Submission.P4D.TopCellShell
import Mathlib.Topology.UnitInterval

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair
attribute [local instance] Classical.propDecidable

namespace LashofTopCellShellIsotopyContract

/-- The existing original shell geometry, with an actual ambient isotopy and
one uniform compact support away from the whole original attaching trace. -/
def TopCellShellIsotopyContract (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (h4 : Module.finrank ℝ E = 4)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 4 R)
    (s : Finset E) (hs : s ∈ R.faces)
    (hsB : s ∉ (boundaryComplex 4 R).faces) (hcard : s.card = 5)
    (V : TopologicalSpace.Opens E) (htrace : lowerTrace R s ⊆ V)
    (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ < 1 / 2),
    ∃ c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) E,
      c.source = univ ∧
      c '' closedBall 0 1 = (derivedNeighborhoodCell R s).space ∧
      c '' sphere 0 1 = lowerTrace R s ∧
      c '' closedBall 0 (2 * ρ) ⊆ interior (derivedNeighborhoodCell R s).space ∧
      ∃ Ht : unitInterval → E ≃ₜ E,
        Continuous (fun z : unitInterval × E => Ht z.1 z.2) ∧
        Continuous (fun z : unitInterval × E => (Ht z.1).symm z.2) ∧
        Ht 0 = Homeomorph.refl E ∧
        (∀ t, Ht t '' (derivedNeighborhoodCell R s).space =
          (derivedNeighborhoodCell R s).space) ∧
        Ht 1 '' ((derivedNeighborhoodCell R s).space \ c '' closedBall 0 ρ) ⊆ V ∧
        (∃ K : Set E, IsCompact K ∧ K ⊆ interior (derivedNeighborhoodCell R s).space ∧
          ∀ t x, x ∉ K → Ht t x = x) ∧
        (∃ O : TopologicalSpace.Opens E, lowerTrace R s ⊆ O ∧
          ∀ t x, x ∈ O → Ht t x = x)

#check TopCellShellIsotopyContract
end LashofTopCellShellIsotopyContract
