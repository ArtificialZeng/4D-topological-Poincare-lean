import NativePipingSelectedCapRoomsTarget

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology

namespace Poincare4D.ActualNativePipingSelectedCapRooms
open ActualWholeWhitneyBoundarySection (complexLens)

theorem nativePipingSelectedCapRoomsTarget_literal : nativePipingSelectedCapRoomsTarget ↔ (
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (R : ℝ) (β g : ℂ → X) (p y₀ y₁ : ℂ),
    Continuous β → Continuous g →
    p ∈ interior complexLens → y₀ ∈ ball (0 : ℂ) R → y₁ ∈ ball (0 : ℂ) R →
    y₀ ≠ y₁ → β p = g y₀ →
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧
      β q.1 = g q.2}.Finite →
    (∀ z ∈ complexLens, β z = β p → z = p) →
    ∃ U₀ U₁ : Set ℂ,
      IsOpen U₀ ∧ IsOpen U₁ ∧ y₀ ∈ U₀ ∧ y₁ ∈ U₁ ∧
      U₀ ⊆ ball (0 : ℂ) R ∧ U₁ ⊆ ball (0 : ℂ) R ∧ Disjoint U₀ U₁ ∧
      Disjoint U₀ (g ⁻¹' (β '' frontier complexLens)) ∧
      ∀ z ∈ interior complexLens, ∀ x ∈ U₀ ∩ closedBall (0 : ℂ) R,
        β z = g x → z = p ∧ x = y₀) := Iff.rfl

end Poincare4D.ActualNativePipingSelectedCapRooms

#print axioms Poincare4D.ActualNativePipingSelectedCapRooms.nativePipingSelectedCapRoomsTarget_literal
