import ManifoldArcEuclideanCoordinates

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Manifold

namespace Poincare4D.ActualNativeProtectedNormalAxisDetour
open CleanArcRealization (axis)
open ManifoldArcRealization (arcSplitLinear)

abbrev AxisSpace := ℂ × ℂ

/-- Move the whole closed coordinate axis into V through an actual smooth
normal-only ambient isotopy supported in U and preserving the original O. -/
def nativeProtectedNormalAxisDetourTarget : Prop :=
  ∀ (O U V : Set AxisSpace),
    IsOpen O → IsOpen U → IsOpen V → U ⊆ O → V ⊆ O →
    axis '' Icc (0 : ℝ) 1 ⊆ O →
    (∀ s ∈ Icc (0 : ℝ) 1, axis s ∉ V → axis s ∈ U) →
    (∀ ε : ℝ, 0 < ε → ∃ n : Fin 3 → ℝ, ‖arcSplitLinear.symm (0,n)‖ < ε ∧
      ∀ x ∈ O, (arcSplitLinear x).2 = n → x ∈ V) →
    ∃ (K : Set AxisSpace)
      (Φ : ℝ → Diffeomorph 𝓘(ℝ, AxisSpace) 𝓘(ℝ, AxisSpace) AxisSpace AxisSpace ∞),
      IsCompact K ∧ K ⊆ U ∧
      ContDiff ℝ ∞ (fun z : ℝ × AxisSpace => Φ z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × AxisSpace => (Φ z.1).symm z.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, AxisSpace) AxisSpace ∞ ∧
      (∀ (t : ℝ) (x : AxisSpace), x ∉ K → Φ t x = x ∧ (Φ t).symm x = x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Φ 1 (axis s) ∈ V) ∧
      (∀ (t : ℝ) (x : AxisSpace), (arcSplitLinear (Φ t x)).1 = (arcSplitLinear x).1) ∧
      (∀ t : ℝ, MapsTo (Φ t) O O ∧ MapsTo (Φ t).symm O O)

end Poincare4D.ActualNativeProtectedNormalAxisDetour

#print axioms Poincare4D.ActualNativeProtectedNormalAxisDetour.nativeProtectedNormalAxisDetourTarget
