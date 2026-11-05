import FiniteMixedNeighborhoods

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods
open Set Function Topology

/-- Actual protection of the FULL compact source, not just disjoint labels.
The union of all chosen physical rooms has injective full compact-source
preimage. Local source injectivity is an explicit intermediate input to be
supplied by the actual sphere/disk immersion in the final consumer. -/
def compactFiniteProtectedTarget : Prop :=
  ∀ (A X ι : Type) [TopologicalSpace A] [TopologicalSpace X] [T2Space X] [Finite ι]
    (f : A → X), Continuous f → ∀ (K : Set A), IsCompact K →
    ∀ (p : ι → A), (∀ i, p i ∈ K) → Injective (fun i => f (p i)) →
    (∀ i x, x ∈ K → f x = f (p i) → x = p i) →
    (∀ i, ∃ U : Set A, IsOpen U ∧ p i ∈ U ∧ InjOn f (K ∩ U)) →
    ∀ (O : ι → Set X), (∀ i, IsOpen (O i)) → (∀ i, f (p i) ∈ O i) →
    ∃ N : ι → Set X, (∀ i, IsOpen (N i)) ∧
      (∀ i, f (p i) ∈ N i) ∧ (∀ i, N i ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (N i) (N j)) ∧
      InjOn f (K ∩ f ⁻¹' (⋃ i, N i))

end Poincare4D.ActualSphereMixedProtectedNeighborhoods
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.compactFiniteProtectedTarget
