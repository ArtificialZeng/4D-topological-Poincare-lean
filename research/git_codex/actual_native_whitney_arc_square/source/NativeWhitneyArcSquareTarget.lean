import IsolatedNativeWhitneyChartCore
import RawIntervalLocalPatch

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology Function
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyArcSquare
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour)
open ActualSmoothMorseNormalProducts (E2)

/-- Actual local square from the two original arc germs in the same isolated
chart. The first parameter follows the sphere and the second follows the disk. -/
def nativeWhitneyArcSquareTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
    (c : PartialDiffeomorph JFour 𝓘(ℝ,E2 × E2) X (E2 × E2) ∞) (r : ℝ),
    let A := S ∘ Γ
    let B := g ∘ Δ
    Continuous Δ → Δ 0 ∈ ball (0 : ℂ) R →
    ContMDiff 𝓘(ℝ,ℝ) JFour ∞ A → ContMDiff 𝓘(ℝ,ℝ) JFour ∞ B →
    A 0 = B 0 → A 0 ∈ c.source → c (A 0) = 0 →
    c.target = ball (0 : E2) r ×ˢ ball (0 : E2) r →
    (∀ x ∈ c.source, (x ∈ range S ↔ (c x).1 = 0) ∧
      (x ∈ g '' closedBall (0 : ℂ) R ↔ (c x).2 = 0)) →
    mfderiv 𝓘(ℝ,ℝ) JFour A 0 (1:ℝ) ≠ 0 →
    mfderiv 𝓘(ℝ,ℝ) JFour B 0 (1:ℝ) ≠ 0 →
    let α : ℝ → E2 := fun s => (c (A s)).2
    let β : ℝ → E2 := fun t => (c (B t)).1
    let H : ℝ × ℝ → X := fun z => c.symm (β z.2, α z.1)
    ∃ ε : ℝ, 0 < ε ∧
      let I := ball (0:ℝ) ε
      α 0 = 0 ∧ β 0 = 0 ∧
      ContDiffOn ℝ ∞ α I ∧ ContDiffOn ℝ ∞ β I ∧
      InjOn α I ∧ InjOn β I ∧
      (∀ t ∈ I, fderiv ℝ α t (1:ℝ) ≠ 0 ∧ fderiv ℝ β t (1:ℝ) ≠ 0) ∧
      (∀ t ∈ I, A t ∈ c.source ∧ B t ∈ c.source ∧ Δ t ∈ ball (0:ℂ) R ∧
        c (A t) = (0,α t) ∧ c (B t) = (β t,0)) ∧
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ H (I ×ˢ I) ∧
      InjOn H (I ×ˢ I) ∧
      (∀ t ∈ I, H (t,0) = A t ∧ H (0,t) = B t) ∧
      ∀ z ∈ I ×ˢ I,
        H z ∈ c.source ∧ c (H z) = (β z.2,α z.1) ∧
        (H z ∈ range S ↔ z.2 = 0) ∧
        (H z ∈ g '' closedBall (0 : ℂ) R ↔ z.1 = 0)

end Poincare4D.ActualNativeWhitneyArcSquare
#print axioms Poincare4D.ActualNativeWhitneyArcSquare.nativeWhitneyArcSquareTarget
