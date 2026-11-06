import NativePipingFullLensWindowCore
import NativePipingCompactCapChartsCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativePipingSimultaneousWindows
open ManifoldRelativeImmersion (JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open CleanArcRealization
open CoreReembedding
open CoreReembedding.ActualArcCassonTransport
open CoreReembedding.ActualArcWholeMove
open ManifoldArcRealization

/-- Simultaneous complete original cap and lens isolation with same coordinate maps. -/
def nativePipingSimultaneousWindowsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X), ContMDiff 𝓘(ℝ,ℂ) JFour ∞ β →
    ∀ (γ : ℝ → ℂ) (σ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞)
      (V : Set ℂ) (d : OpenPartialHomeomorph complexLens {z : ℂ // z.re ≤ 1}),
    IsOpen V → V ⊆ σ.source → Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ V →
    (∀ t : ℝ, σ (t : ℂ) = γ t) →
    d.source = Subtype.val ⁻¹' (σ '' V) → d.target = Subtype.val ⁻¹' V →
    (∀ x ∈ d.source, (d x).val = σ.symm x.val ∧ σ (d x).val = x.val) →
    (∀ z ∈ complexLens, ∀ t ∈ Icc (0 : ℝ) 1, β z = β (γ t) → z = γ t) →
    ∀ (D : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ D.source) →
    ((fun z : ℂ => D (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] (β ∘ σ)) →
    ∀ (R : ℝ) (g : ℂ → X), ContMDiff 𝓘(ℝ,ℂ) JFour ∞ g →
    ∀ (a₀ b₀ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞),
    (0 : ℂ) ∈ a₀.target → (0 : ℂ) ∈ b₀.target →
    a₀.source ⊆ ball (0 : ℂ) R → b₀.source ⊆ ball (0 : ℂ) R →
    Disjoint a₀.source b₀.source →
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
      (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ E.source ∧ E (axis t) = β (γ t) ∧
        E.symm (β (γ t)) = axis t) ∧
      closedBall (0 : ℂ) R ∩ g ⁻¹' E.target ⊆ a.source ∪ b.source ∧
      (∀ x ∈ a.source, startAxis (a x) ∈ E.source ∧ g x = E (startAxis (a x))) ∧
      (∀ x ∈ b.source, exitAxis (b x) ∈ E.source ∧ g x = E (exitAxis (b x))) ∧
      ((fun z : ℂ => E (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] (β ∘ σ)) ∧
      ∀ z ∈ complexLens, β z ∈ E.target →
        z ∈ σ '' V ∧ ∃ v ∈ V, v.re ≤ 1 ∧ σ v = z ∧
          (v,0) ∈ E.source ∧ β z = E (v,0)

end Poincare4D.ActualNativePipingSimultaneousWindows
#print axioms Poincare4D.ActualNativePipingSimultaneousWindows.nativePipingSimultaneousWindowsTarget
