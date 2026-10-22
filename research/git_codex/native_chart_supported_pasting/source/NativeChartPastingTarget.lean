import CurvePatchRelative

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeChartSupportedPasting
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition

variable {M X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The actual pasted map, retaining the original target and source. -/
def chartSupportedPatch (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (f : M→X) (g : M→Ambient) (U : Set M) : M→X :=
  fun p=>if p∈U then c.symm (g p) else f p

/-- Original geometric/chart hypotheses, with smoothness and local germs as
OUTPUTS. No continuity or smoothness of the desired paste is assumed. -/
def nativeChartSupportedPastingTarget : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (f : M→X) (g : M→Ambient) (V U K : Set M)
    (hV : IsOpen V) (hU : IsOpen U) (hUV : U⊆V)
    (hK : IsClosed K) (hKU : K⊆U)
    (hf : ContMDiffOn I JFour ∞ f V)
    (hg : ContMDiffOn I ICoord ∞ g U)
    (hsource : MapsTo f U c.source) (htarget : MapsTo g U c.target)
    (hmatch : EqOn g (c ∘ f) (U \ K)),
    ContMDiffOn I JFour ∞ (chartSupportedPatch c f g U) V ∧
    EqOn (chartSupportedPatch c f g U) (c.symm ∘ g) U ∧
    EqOn (chartSupportedPatch c f g U) f Uᶜ ∧
    EqOn (chartSupportedPatch c f g U) f Kᶜ ∧
    (∀ p∈U, chartSupportedPatch c f g U =ᶠ[𝓝 p] (c.symm ∘ g)) ∧
    (∀ p∉K, chartSupportedPatch c f g U =ᶠ[𝓝 p] f)

end Poincare4D.NativeChartSupportedPasting
