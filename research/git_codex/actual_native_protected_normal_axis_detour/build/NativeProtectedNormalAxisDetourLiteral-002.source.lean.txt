import NativeProtectedNormalAxisDetourTarget

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Manifold

namespace Poincare4D.ActualNativeProtectedNormalAxisDetour

/-- The exact real coordinate ordering, complex axis and simultaneous ambient
conditions written independently of the coordinate and target definitions. -/
def nativeProtectedNormalAxisDetourLiteral : Prop :=
  ∀ (O U V : Set (ℂ × ℂ)),
    IsOpen O → IsOpen U → IsOpen V → U ⊆ O → V ⊆ O →
    (fun s : ℝ => ((s : ℂ),(0 : ℂ))) '' Icc (0 : ℝ) 1 ⊆ O →
    (∀ s ∈ Icc (0 : ℝ) 1, ((s : ℂ),(0 : ℂ)) ∉ V → ((s : ℂ),(0 : ℂ)) ∈ U) →
    (∀ ε : ℝ, 0 < ε → ∃ n : Fin 3 → ℝ, ‖((⟨0,n 0⟩ : ℂ),(⟨n 1,n 2⟩ : ℂ))‖ < ε ∧
      ∀ x ∈ O, ![x.1.im,x.2.re,x.2.im] = n → x ∈ V) →
    ∃ (K : Set (ℂ × ℂ))
      (Φ : ℝ → Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) ∞),
      IsCompact K ∧ K ⊆ U ∧
      ContDiff ℝ ∞ (fun z : ℝ × (ℂ × ℂ) => Φ z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × (ℂ × ℂ) => (Φ z.1).symm z.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ∞ ∧
      (∀ (t : ℝ) (x : ℂ × ℂ), x ∉ K → Φ t x = x ∧ (Φ t).symm x = x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Φ 1 ((s : ℂ),(0 : ℂ)) ∈ V) ∧
      (∀ (t : ℝ) (x : ℂ × ℂ), (Φ t x).1.re = x.1.re) ∧
      (∀ t : ℝ, (∀ ⦃x : ℂ × ℂ⦄, x ∈ O → Φ t x ∈ O) ∧
        (∀ ⦃x : ℂ × ℂ⦄, x ∈ O → (Φ t).symm x ∈ O))

theorem nativeProtectedNormalAxisDetourTarget_eq_literal :
    nativeProtectedNormalAxisDetourTarget = nativeProtectedNormalAxisDetourLiteral :=
  rfl

end Poincare4D.ActualNativeProtectedNormalAxisDetour

#print axioms Poincare4D.ActualNativeProtectedNormalAxisDetour.nativeProtectedNormalAxisDetourTarget_eq_literal
