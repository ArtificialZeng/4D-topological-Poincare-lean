import SphereProtectedWindowsTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning
open Set Function Topology

def sphereProtectedWindowsLiteralTarget : Prop :=
  ∀ (A X ι : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace X] [Finite ι] (S : A → X), Continuous S →
    ∀ (N : Set X), IsOpen N → InjOn S (S ⁻¹' N) →
    ∀ (p : ι → A), (∀ i, S (p i) ∈ N) → ∀ iUnit : ι,
    ∃ V K P : Set A, IsOpen V ∧ IsCompact K ∧ IsCompact P ∧
      (∀ i, p i ∈ V) ∧ closure V = K ∧ K ⊆ S ⁻¹' N ∧
      p iUnit ∈ interior P ∧ P ⊆ V ∧
      (∀ x ∈ K, ∀ y, S x = S y → x = y) ∧
      Disjoint (S '' Vᶜ) (S '' P)

theorem sphereProtectedWindows_exact :
    sphereProtectedWindowsTarget ↔ sphereProtectedWindowsLiteralTarget := Iff.rfl

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.sphereProtectedWindows_exact
