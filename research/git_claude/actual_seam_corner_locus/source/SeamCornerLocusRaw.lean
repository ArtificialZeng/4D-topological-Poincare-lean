import SeamCornerLocusTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualSeamCornerLocusNext
open Set Metric Topology
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius portRadius)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : seamCornerLocusTarget) :
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    -- 1. the tube never meets another kink's corner
    (∀ j : Fin n, j ≠ k →
      Disjoint (range (ExplicitFiniteGeneratorTubes.tube sign k)) (cornerTorus sign j)) ∧
    -- 2. exact corner locus: first-half phase `t/2`, local transverse coordinate `σ = 0`
    tubeCornerParams sign k =
      {p | ∃ t : unitInterval, p.1 = ((((t:ℝ)/2 : ℝ)) : loopCircle) ∧
        (BoundaryPeriodicLocal.localCoordinates (sign k)
          (BoundaryPeriodicLocal.longitudinal (sign k) t, (p.2 : Plane).re, (p.2 : Plane).im)).1 = 0} := h

end Poincare4D.ActualSeamCornerLocusNext

#print axioms Poincare4D.ActualSeamCornerLocusNext.exactRaw
