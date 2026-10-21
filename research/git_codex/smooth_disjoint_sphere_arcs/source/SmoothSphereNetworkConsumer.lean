import SmoothSphereNetwork

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

theorem actualSmoothSphereNetworkConsumer (Idx : Type) [Fintype Idx]
    (e : Idx ⊕ Idx → SphereTwo) (he : Injective e) :
    ∃ γ : Idx → ℝ → SphereTwo,
      (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (γ i)) ∧
      (∀ i t, t∈Icc (0:ℝ) 1 → Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (γ i) t)) ∧
      (∀ i, InjOn (γ i) (Icc 0 1)) ∧
      (∀ i, γ i 0=e (Sum.inl i)) ∧ (∀ i, γ i 1=e (Sum.inr i)) ∧
      Pairwise (fun i j => Disjoint (γ i '' Icc 0 1) (γ j '' Icc 0 1)) :=
  smoothSphereNetworkTarget_holds Idx e he

end Poincare4D.SmoothDisjointSphereArcs

#print axioms Poincare4D.SmoothDisjointSphereArcs.actualSmoothSphereNetworkConsumer
