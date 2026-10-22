import RadialHomotopy
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.RectangleExcisionTakeover
open RectangleRadialExcision ActualIntegerFramingObstruction

theorem scalarToFullTarget_expanded
    (hscalar : ∀ τ : ℝ, 0<τ → τ<1 → ScalarInput τ) :
  ∀ (τ : ℝ), 0<τ → τ<1 →
    (∀ z : Circle, 0<gauge τ z) ∧
    ∃ b : Circle ≃ₜ frontier rectangle,
      (∀ z : Circle, (b z).val=boundaryPoint τ z) ∧
      ∀ (f : ℂ→ℂ) (r : ℝ), ContinuousOn f rectangle →
        (∀ q∈rectangle, f q=0 ↔ q=center τ) →
        0<r → r<τ → r<1-τ → r<(1/4 : ℝ) →
        ∃ c d : C(Circle,Punctured),
          (∀ z : Circle, (c z).val=f (center τ+(r:ℂ)*(z:ℂ))) ∧
          (∀ z : Circle, (d z).val=f (b z).val) ∧
          (∃ H : c.Homotopy d, ∀ (t : I) (z : Circle),
            (H (t,z)).val=f (center τ+(((1-(t:ℝ))*r+(t:ℝ)*radius τ z : ℝ):ℂ)*(z:ℂ))) ∧
          integerWinding d=integerWinding c := by
  exact scalarToFullTarget_holds hscalar

#print axioms scalarToFullTarget_expanded
end Poincare4D.RectangleExcisionTakeover
