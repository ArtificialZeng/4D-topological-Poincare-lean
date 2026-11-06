import NativePipingEndpointSourceChartsTarget

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff Manifold

namespace Poincare4D.ActualNativePipingEndpointSourceCharts
open ManifoldRelativeImmersion (IPlane)

theorem nativePipingEndpointSourceChartsTarget_literal :
    nativePipingEndpointSourceChartsTarget ↔ (
  ∀ (y₀ : ℂ) (L : ℂ ≃L[ℝ] ℂ)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞),
    (0 : ℂ) ∈ Ψ.source →
    ∀ U₀ U₁ : Set ℂ, IsOpen U₀ → IsOpen U₁ →
    y₀ ∈ U₀ → Ψ 0 ∈ U₁ → Disjoint U₀ U₁ →
    ∃ (a b : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞),
      (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧
      a.source ⊆ U₀ ∧ b.source ⊆ U₁ ∧ Disjoint a.source b.source ∧
      b.source ⊆ Ψ.target ∧
      (∀ x : ℂ, a x = L.symm (x - y₀)) ∧
      (∀ z : ℂ, a.symm z = y₀ + L z) ∧
      (∀ x : ℂ, b x = Ψ.symm x) ∧
      (∀ z : ℂ, b.symm z = Ψ z) ∧
      a.symm 0 = y₀ ∧ b.symm 0 = Ψ 0 ∧
      (∀ x ∈ a.source, y₀ + L (a x) = x) ∧
      ∀ x ∈ b.source, Ψ (b x) = x
    ) := Iff.rfl

end Poincare4D.ActualNativePipingEndpointSourceCharts
#print axioms Poincare4D.ActualNativePipingEndpointSourceCharts.nativePipingEndpointSourceChartsTarget_literal
