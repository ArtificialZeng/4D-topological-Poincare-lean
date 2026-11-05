import CompactFiniteProtectedTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods
open Set Function Topology

def compactFiniteProtectedLiteralTarget : Prop :=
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

theorem compactFiniteProtected_exact :
    compactFiniteProtectedTarget ↔ compactFiniteProtectedLiteralTarget := Iff.rfl

end Poincare4D.ActualSphereMixedProtectedNeighborhoods
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.compactFiniteProtected_exact
