import MultiportAnnularTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportAnnularNext
open Set Metric Topology DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open ActualStageSpineRelativeCollapse (TubeCoordinates widePositiveChart originalOpenCoordinates)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : annularCoverTarget) :
  (∀ (n : ℕ) (sign : Fin n → Bool) (W R : Fin n → ℝ)
       (_hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (_hRW : ∀ k, R k < W k)
       (hscope : ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k),
       -- 1. topology
       (∀ k, IsOpen (inner sign k) ∧ IsOpen (wideOpen sign W R hscope k) ∧
         IsCompact (annulus sign W R hscope k) ∧ IsClosed (annulus sign W R hscope k)) ∧
       IsClosed (cut sign) ∧ IsClosed (exterior sign W R hscope) ∧
       -- 2. exact closed cover of the cut positive boundary
       cut sign = exterior sign W R hscope ∪ ⋃ k, annulus sign W R hscope k ∧
       -- 3. exact intersections
       (∀ k, annulus sign W R hscope k ∩ exterior sign W R hscope = rim sign W R hscope k) ∧
       (∀ k j, k ≠ j → Disjoint (annulus sign W R hscope k) (annulus sign W R hscope j)) ∧
       -- 4. the literal annulus parameterization
       (∀ k, (∀ (θ : sphere (0 : Plane) 1) (u : unitInterval),
           ‖(ExplicitFiniteGeneratorTubes.radius sign k + (R k - ExplicitFiniteGeneratorTubes.radius sign k) * (u : ℝ)) •
             (θ : Plane)‖ < W k) ∧
         ∃ Ψ : (loopCircle × (sphere (0 : Plane) 1 × unitInterval)) ≃ₜ annulus sign W R hscope k,
           ∀ (z : loopCircle) (θ : sphere (0 : Plane) 1) (u : unitInterval)
             (h : (ExplicitFiniteGeneratorTubes.radius sign k +
                 (R k - ExplicitFiniteGeneratorTubes.radius sign k) * (u : ℝ)) • (θ : Plane) ∈ ball (0 : Plane) (W k)),
             ((Ψ (z,(θ,u)) : ActualReembeddingContract.PositiveBoundary sign)) =
               widePositiveChart sign k (W k) (hscope k)
                 (z,⟨(ExplicitFiniteGeneratorTubes.radius sign k +
                   (R k - ExplicitFiniteGeneratorTubes.radius sign k) * (u : ℝ)) • (θ : Plane),h⟩))) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool),
       ∃ W R : Fin n → ℝ,
         (∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) ∧ (∀ k, R k < W k) ∧
         ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k) := h

end Poincare4D.ActualMultiportAnnularNext

#print axioms Poincare4D.ActualMultiportAnnularNext.exactRaw
