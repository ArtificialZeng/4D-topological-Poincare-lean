import CutTubeTarget
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactTubeIsolation
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalBall E2)

/-- Compact parameter spaces force uniform isolation near the two zero sections.
The zero-section input is explicit; this theorem does not produce geometric singleton incidence. -/
def compactTubeIsolationTarget : Prop :=
  ∀ {E F Y Z X : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Y] [CompactSpace Z]
    [TopologicalSpace X] [T2Space X] (r₂ r₃ : ℝ) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (T₂ : {n : E // ‖n‖ < r₂} × Y → X)
    (T₃ : {n : F // ‖n‖ < r₃} × Z → X),
    Continuous T₂ → Continuous T₃ →
    ∀ (V₂ : Set Y) (V₃ : Set Z), IsOpen V₂ → IsOpen V₃ →
    (∀ y m, T₂ (⟨0, by simpa using hr₂⟩, y) = T₃ (⟨0, by simpa using hr₃⟩, m) →
      y ∈ V₂ ∧ m ∈ V₃) →
    ∃ e₂ e₃ : ℝ, 0 < e₂ ∧ e₂ < r₂ ∧ 0 < e₃ ∧ e₃ < r₃ ∧
      ∀ (n₂ : {n : E // ‖n‖ < r₂}) (y : Y) (n₃ : {n : F // ‖n‖ < r₃}) (m : Z),
        ‖n₂.val‖ ≤ e₂ → ‖n₃.val‖ ≤ e₃ → T₂ (n₂,y) = T₃ (n₃,m) → y ∈ V₂ ∧ m ∈ V₃

/-- The native two-sphere tube specialization; no transversality, framing, or success-isolation premise. -/
def nativeTubeIsolationTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X]
    (r₂ r₃ : ℝ) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (T₂ : NormalSphereProduct r₂ → X) (T₃ : NormalSphereProduct r₃ → X),
    Continuous T₂ → Continuous T₃ →
    ∀ (y₀ m₀ : DifferentialGeometry.Topology.CellBoundary 3)
      (V₂ V₃ : Set (DifferentialGeometry.Topology.CellBoundary 3)),
    IsOpen V₂ → IsOpen V₃ → y₀ ∈ V₂ → m₀ ∈ V₃ →
    (∀ y m, T₂ (⟨0, by simpa using hr₂⟩,y) = T₃ (⟨0, by simpa using hr₃⟩,m) →
      y = y₀ ∧ m = m₀) →
    ∃ e₂ e₃ : ℝ, 0 < e₂ ∧ e₂ < r₂ ∧ 0 < e₃ ∧ e₃ < r₃ ∧
      ∀ (n₂ : NormalBall r₂) y (n₃ : NormalBall r₃) m,
        ‖n₂.val‖ ≤ e₂ → ‖n₃.val‖ ≤ e₃ → T₂ (n₂,y) = T₃ (n₃,m) → y ∈ V₂ ∧ m ∈ V₃

end Poincare4D.ActualCompactTubeIsolation
#print Poincare4D.ActualCompactTubeIsolation.compactTubeIsolationTarget
#print Poincare4D.ActualCompactTubeIsolation.nativeTubeIsolationTarget
