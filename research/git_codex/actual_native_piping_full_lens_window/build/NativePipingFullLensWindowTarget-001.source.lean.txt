import NativePipingLensHalfPlaneStripCore
import ManifoldArcDiskClearing

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativePipingFullLensWindow
open ManifoldRelativeImmersion (JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open CleanArcRealization
open CoreReembedding
open CoreReembedding.ActualArcCassonTransport
open CoreReembedding.ActualArcWholeMove
open ManifoldArcRealization

/-- Exact entire original lens isolation, retaining the same physical chart maps. -/
def nativePipingFullLensWindowTarget : Prop :=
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
    ∃ E : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞,
      E.source ⊆ D.source ∧ E.target ⊆ D.target ∧
      (E : ℂ × ℂ → X) = D ∧ (E.symm : X → ℂ × ℂ) = D.symm ∧
      ((fun z : ℂ => E (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] (β ∘ σ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        axis t ∈ E.source ∧ E (axis t) = β (γ t) ∧ E.symm (β (γ t)) = axis t) ∧
      ∀ z ∈ complexLens, β z ∈ E.target →
        z ∈ σ '' V ∧ ∃ v ∈ V, v.re ≤ 1 ∧ σ v = z ∧
          (v,0) ∈ E.source ∧ β z = E (v,0)

end Poincare4D.ActualNativePipingFullLensWindow
#print axioms Poincare4D.ActualNativePipingFullLensWindow.nativePipingFullLensWindowTarget
