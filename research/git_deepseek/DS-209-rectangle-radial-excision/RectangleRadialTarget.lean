import WindingTwists
import Mathlib.Topology.Homotopy.Basic
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.RectangleRadialExcision
open ActualIntegerFramingObstruction

def rectangle : Set ℂ := {q | 0 ≤ q.re ∧ q.re ≤ 1 ∧ 0 ≤ q.im ∧ q.im ≤ 2}
def center (τ : ℝ) : ℂ := ⟨τ,1/4⟩
def gauge (τ : ℝ) (z : Circle) : ℝ :=
  max (max ((z : ℂ).re / (1-τ)) (-((z : ℂ).re) / τ))
    (max ((4/7 : ℝ)*(z : ℂ).im) (-4*(z : ℂ).im))
def radius (τ : ℝ) (z : Circle) : ℝ := (gauge τ z)⁻¹
def boundaryPoint (τ : ℝ) (z : Circle) : ℂ := center τ + (radius τ z : ℂ)*(z : ℂ)

def rectangleRadialExcisionTarget : Prop :=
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
          integerWinding d=integerWinding c

#check @rectangleRadialExcisionTarget
#print axioms rectangleRadialExcisionTarget
end Poincare4D.RectangleRadialExcision
