import NativeWhitneyPipingCompatiblePhysicalTubeCore
import ManifoldArcWholeMove

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativePipingCompactCapCharts
open ManifoldRelativeImmersion (JFour)
open CleanArcRealization
open CoreReembedding
open CoreReembedding.ActualArcCassonTransport
open CoreReembedding.ActualArcWholeMove
open ManifoldArcRealization

/-- Full original compact cap isolation in the SAME matched ambient chart. -/
def nativePipingCompactCapChartsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (R : ℝ) (g : ℂ → X),
    ContMDiff 𝓘(ℝ,ℂ) JFour ∞ g →
    ∀ (a₀ b₀ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞),
    (0 : ℂ) ∈ a₀.target → (0 : ℂ) ∈ b₀.target →
    a₀.source ⊆ ball (0 : ℂ) R → b₀.source ⊆ ball (0 : ℂ) R →
    Disjoint a₀.source b₀.source →
    ∀ (D : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ D.source) →
    ∀ (g₀ g₁ : ℂ → X),
    (∀ x ∈ a₀.source, g x = g₀ (a₀ x)) →
    (∀ x ∈ b₀.source, g x = g₁ (b₀ x)) →
    ((fun w => D (startAxis w)) =ᶠ[𝓝 0] g₀) →
    ((fun z => D (exitAxis z)) =ᶠ[𝓝 0] g₁) →
    (∀ x ∈ closedBall (0 : ℂ) R, g x = D (axis 0) → x = a₀.symm 0) →
    (∀ x ∈ closedBall (0 : ℂ) R, g x = D (axis 1) → x = b₀.symm 0) →
    (∀ t ∈ Ioo (0 : ℝ) 1, D (axis t) ∉ g '' closedBall (0 : ℂ) R) →
    ∃ (a b : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞)
      (E : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
      E.source ⊆ D.source ∧ E.target ⊆ D.target ∧
      (a : ℂ → ℂ) = a₀ ∧ (b : ℂ → ℂ) = b₀ ∧
      (a.symm : ℂ → ℂ) = a₀.symm ∧ (b.symm : ℂ → ℂ) = b₀.symm ∧
      (E : ℂ × ℂ → X) = D ∧ (E.symm : X → ℂ × ℂ) = D.symm ∧
      (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧
      a.source ⊆ a₀.source ∧ b.source ⊆ b₀.source ∧
      a.source ⊆ ball (0 : ℂ) R ∧ b.source ⊆ ball (0 : ℂ) R ∧
      Disjoint a.source b.source ∧
      (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ E.source) ∧
      closedBall (0 : ℂ) R ∩ g ⁻¹' E.target ⊆ a.source ∪ b.source ∧
      (∀ x ∈ a.source, startAxis (a x) ∈ E.source ∧ g x = E (startAxis (a x))) ∧
      (∀ x ∈ b.source, exitAxis (b x) ∈ E.source ∧ g x = E (exitAxis (b x)))

end Poincare4D.ActualNativePipingCompactCapCharts
#print axioms Poincare4D.ActualNativePipingCompactCapCharts.nativePipingCompactCapChartsTarget
