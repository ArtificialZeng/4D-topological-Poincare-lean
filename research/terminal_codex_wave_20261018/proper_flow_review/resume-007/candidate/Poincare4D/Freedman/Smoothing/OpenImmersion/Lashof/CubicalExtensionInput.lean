import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.CubeParameters
import Mathlib.Topology.Sets.Opens

/-! A precisely named unproved input for the separate cubical induction.
This definition is not a theorem asserting extension for an arbitrary space. -/

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofCubeAdapter

/-- Uniform cubical ambient extension on the original Euclidean open domains.
Only the parameter zero vertex is normalized. This is explicitly an INPUT;
the final adapter proves an implication from it, not this proposition itself. -/
def CubicalExtensionInput (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ (k : ℕ) (Ω U : TopologicalSpace.Opens E) (hUΩ : U ≤ Ω)
    (f : C(Cube k × U,E))
    (_hinj : ∀ p, Injective (fun x : U => f (p,x)))
    (_hvalues : ∀ p x, f (p,x) ∈ Ω)
    (_hzero : ∀ x : U, f (0,x) = x.val) (C : Set E),
    IsCompact C → C ⊆ U →
    ∃ S : Set Ω, IsCompact S ∧
      ∃ R : Cube k → Ω ≃ₜ Ω,
        Continuous (fun z : Cube k × Ω => R z.1 z.2) ∧
        Continuous (fun z : Cube k × Ω => (R z.1).symm z.2) ∧
        R 0 = Homeomorph.refl Ω ∧
        (∀ p x, x ∉ S → R p x = x) ∧
        ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧
          ∃ hNU : (N : Set E) ⊆ U,
            ∀ p (x : N), (R p ⟨x.val,hUΩ (hNU x.property)⟩).val =
              f (p,⟨x.val,hNU x.property⟩)

end LashofCubeAdapter
