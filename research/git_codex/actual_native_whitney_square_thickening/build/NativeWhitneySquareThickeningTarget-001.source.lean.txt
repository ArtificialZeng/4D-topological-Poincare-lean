import NativeWhitneyArcSquareCore
import MixedCornerThickening

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySquareThickening
open ManifoldRelativeImmersion (JFour)
open ActualSmoothMorseNormalProducts (E2)
open CornerThickeningChart (D4 thickening)

/-- The actual ambient thickening has the same square as its zero-normal slice,
pointwise in the original two arc parameters. -/
def nativeWhitneySquareThickeningTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour 𝓘(ℝ,E2 × E2) X (E2 × E2) ∞)
    (α β : ℝ → E2) (ε : ℝ),
    0 < ε →
    let I := ball (0:ℝ) ε
    let M : ℝ × ℝ → E2 × E2 := fun z => (β z.2,α z.1)
    let H : ℝ × ℝ → X := fun z => c.symm (M z)
    ContDiffOn ℝ ∞ α I → ContDiffOn ℝ ∞ β I →
    (∀ t ∈ I, fderiv ℝ α t (1:ℝ) ≠ 0 ∧ fderiv ℝ β t (1:ℝ) ≠ 0) →
    (∀ z ∈ I ×ˢ I, H z ∈ c.source ∧ c (H z) = M z) →
    ∀ z ∈ I ×ˢ I,
      ∃ P : PartialDiffeomorph 𝓘(ℝ,D4) 𝓘(ℝ,E2 × E2) D4 (E2 × E2) ∞,
        (z,0) ∈ P.source ∧ P.source ⊆ Prod.fst ⁻¹' (I ×ˢ I) ∧
        (P : D4 → E2 × E2) = thickening α β z ∧
        (∀ y : ℝ × ℝ, P (y,0) = M y) ∧
        let Ψ := c.trans P.symm
        H z ∈ Ψ.source ∧ Ψ (H z) = (z,0) ∧ (z,0) ∈ Ψ.target ∧ Ψ.symm (z,0) = H z ∧
        (∀ y, (y,0) ∈ P.source →
          H y ∈ Ψ.source ∧ Ψ (H y) = (y,0) ∧ (y,0) ∈ Ψ.target ∧ Ψ.symm (y,0) = H y) ∧
        ∀ x ∈ Ψ.source, (Ψ x).2 = 0 ↔ ∃ y, (y,0) ∈ P.source ∧ x = H y

end Poincare4D.ActualNativeWhitneySquareThickening
#print axioms Poincare4D.ActualNativeWhitneySquareThickening.nativeWhitneySquareThickeningTarget
