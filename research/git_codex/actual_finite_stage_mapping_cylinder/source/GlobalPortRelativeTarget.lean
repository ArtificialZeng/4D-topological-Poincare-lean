import GlobalPortCylinderTarget
import GlobalPortNegativeTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualGlobalPortRay
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualStageSpineRelativeCollapse
open ActualGlobalPortNegativeNext

/-- Original all-port block relative cylinder, including the WHOLE negative face.
Neither a homeomorphism nor its relative laws are assumed. All-height induction
and smooth/Kirby certification remain separate obligations. -/
def relativeBlockCylinderTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (W R : Fin n → ℝ)
    (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
    (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k),
    ∃ e : MappingCylinder (globalProjection sign W R hscope hr hRW) ≃ₜ Block sign,
      (∀ x, e x = globalRealization sign W R hscope hr hRW x) ∧
      (∀ c, e (mappingCylinderOriginal (globalProjection sign W R hscope hr hRW) c) = c.val) ∧
      (∀ b, e (mappingCylinderProduct (globalProjection sign W R hscope hr hRW) (b,1)) = b.val.val) ∧
      MapsTo (globalProjection sign W R hscope hr hRW) (expandedEdge sign) (expandedCoreEdge sign) ∧
      e '' expandedNegativeCylinder sign W R hscope hr hRW = negativeFace sign ∧
      e ⁻¹' negativeFace sign = expandedNegativeCylinder sign W R hscope hr hRW

theorem relativeBlockCylinderRaw (h : relativeBlockCylinderTarget) :
    ∀ (n : ℕ) (sign : Fin n → Bool) (W R : Fin n → ℝ)
      (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
      (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k),
      ∃ e : MappingCylinder (globalProjection sign W R hscope hr hRW) ≃ₜ Block sign,
        (∀ x, e x = globalRealization sign W R hscope hr hRW x) ∧
        (∀ c, e (mappingCylinderOriginal (globalProjection sign W R hscope hr hRW) c) = c.val) ∧
        (∀ b, e (mappingCylinderProduct (globalProjection sign W R hscope hr hRW) (b,1)) = b.val.val) ∧
        MapsTo (globalProjection sign W R hscope hr hRW) (expandedEdge sign) (expandedCoreEdge sign) ∧
        e '' expandedNegativeCylinder sign W R hscope hr hRW = negativeFace sign ∧
        e ⁻¹' negativeFace sign = expandedNegativeCylinder sign W R hscope hr hRW := h
end Poincare4D.ActualGlobalPortRay
