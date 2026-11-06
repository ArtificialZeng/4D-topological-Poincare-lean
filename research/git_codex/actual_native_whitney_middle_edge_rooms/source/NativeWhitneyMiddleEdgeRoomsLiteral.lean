import NativeWhitneyMiddleEdgeRoomsTarget

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyMiddleEdgeRooms
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualImmersionSelfPairs (doublePointImages)

/-- Exact expansion of the original raw telescope. -/
theorem nativeWhitneyMiddleEdgeRooms_exact : nativeWhitneyMiddleEdgeRoomsTarget ↔
  (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
    Continuous S → Continuous g → Continuous Γ → Continuous Δ →
    (spherePairs S).Finite → (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    Γ 0 = (E i).val.1 → Γ 1 = (E j).val.1 →
    Δ 0 = (E i).val.2.val → Δ 1 = (E j).val.2.val →
    Injective Γ → Injective Δ →
    (∀ t ∈ Icc (0 : ℝ) 1,
      Γ t ∉ Prod.fst '' spherePairs S ∪
        (fun k : ι => (E k).val.1) '' {k | k ≠ i ∧ k ≠ j} ∧
      Δ t ∈ ball (0 : ℂ) R ∧
      Δ t ∉ Subtype.val '' (Prod.fst '' {z : closedBall (0 : ℂ) R × closedBall (0 : ℂ) R |
        z.1 ≠ z.2 ∧ g (z.1 : ℂ) = g (z.2 : ℂ)} ∪
        (fun k : ι => (E k).val.2) '' {k | k ≠ i ∧ k ≠ j})) →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → middleEdgeRoomsProperty S g R δ Γ Δ) := Iff.rfl

end Poincare4D.ActualNativeWhitneyMiddleEdgeRooms
#print axioms Poincare4D.ActualNativeWhitneyMiddleEdgeRooms.nativeWhitneyMiddleEdgeRooms_exact
