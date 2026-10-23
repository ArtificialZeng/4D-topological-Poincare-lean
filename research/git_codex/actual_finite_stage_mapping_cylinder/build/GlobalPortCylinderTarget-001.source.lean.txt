import GlobalPortRayGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualGlobalPortRay
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualStageSpineRelativeCollapse

/-- The original all-port block, with the already constructed literal ray map.
The whole negative-face equality is a separate, non-overlapping supplier.
This is not the finite all-height induction or the full Freedman theorem. -/
def blockCylinderHomeomorphismTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (W R : Fin n → ℝ)
    (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
    (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k),
    ∃ e : MappingCylinder (globalProjection sign W R hscope hr hRW) ≃ₜ Block sign,
      (∀ x, e x = globalRealization sign W R hscope hr hRW x) ∧
      (∀ c, e (mappingCylinderOriginal (globalProjection sign W R hscope hr hRW) c) = c.val) ∧
      (∀ b, e (mappingCylinderProduct (globalProjection sign W R hscope hr hRW) (b,1)) = b.val.val)

end Poincare4D.ActualGlobalPortRay
