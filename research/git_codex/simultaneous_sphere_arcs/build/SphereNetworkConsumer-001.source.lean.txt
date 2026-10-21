import SimultaneousSphereNetwork

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval
namespace Poincare4D.SimultaneousSphereArcs
open CleanSphereArcs

/-- Raw expanded consumer: no network, ambient movement or Core success input. -/
theorem actualSphereNetworkConsumer
    (Idx : Type) [Fintype Idx] (e : Idx ⊕ Idx → SphereTwo) (he : Injective e) :
    ∃ γ : Idx → C(unitInterval,SphereTwo),
      (∀ i, Injective (γ i)) ∧
      (∀ i, γ i 0=e (Sum.inl i)) ∧ (∀ i, γ i 1=e (Sum.inr i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) :=
  simultaneousSphereArcsTarget_holds Idx e he

end Poincare4D.SimultaneousSphereArcs

#print axioms Poincare4D.SimultaneousSphereArcs.actualSphereNetworkConsumer
