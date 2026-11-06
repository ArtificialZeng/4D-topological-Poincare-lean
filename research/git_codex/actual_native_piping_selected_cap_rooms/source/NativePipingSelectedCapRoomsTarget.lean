import WholeBoundaryTarget

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology

namespace Poincare4D.ActualNativePipingSelectedCapRooms
open ActualWholeWhitneyBoundarySection (complexLens)

/-- The original cap start and exit admit disjoint source rooms, with an exact isolated start incidence. -/
def nativePipingSelectedCapRoomsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (R : ℝ) (β g : ℂ → X) (p y₀ y₁ : ℂ),
    Continuous β → Continuous g →
    p ∈ interior complexLens → y₀ ∈ ball (0 : ℂ) R → y₁ ∈ ball (0 : ℂ) R →
    y₀ ≠ y₁ → β p = g y₀ →
    let K := closedBall (0 : ℂ) R
    let M : Set (ℂ × ℂ) :=
      {q | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2}
    M.Finite →
    (∀ z ∈ complexLens, β z = β p → z = p) →
    ∃ U₀ U₁ : Set ℂ,
      IsOpen U₀ ∧ IsOpen U₁ ∧ y₀ ∈ U₀ ∧ y₁ ∈ U₁ ∧
      U₀ ⊆ ball (0 : ℂ) R ∧ U₁ ⊆ ball (0 : ℂ) R ∧ Disjoint U₀ U₁ ∧
      Disjoint U₀ (g ⁻¹' (β '' frontier complexLens)) ∧
      ∀ z ∈ interior complexLens, ∀ x ∈ U₀ ∩ K, β z = g x → z = p ∧ x = y₀

end Poincare4D.ActualNativePipingSelectedCapRooms

#print axioms Poincare4D.ActualNativePipingSelectedCapRooms.nativePipingSelectedCapRoomsTarget
