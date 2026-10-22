import NativeChartPasting

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeChartSupportedPasting
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition

/-- Full literal raw target, with no desired smoothness input for the paste. -/
theorem raw_native_chart_pasting_consumer :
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
    (∀ p∉K, chartSupportedPatch c f g U =ᶠ[𝓝 p] f) := nativeChartSupportedPastingTarget_holds

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- Actual plumbing source: the ORIGINAL two-complex-factor product model,
not a silently changed source atlas or a boundaryless target model. -/
theorem actual_product_native_chart_paste
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (f : ℂ × ℂ→X) (g : ℂ × ℂ→Ambient) (V U K : Set (ℂ × ℂ))
    (hV : IsOpen V) (hU : IsOpen U) (hUV : U⊆V)
    (hK : IsClosed K) (hKU : K⊆U)
    (hf : ContMDiffOn (IPlane.prod IPlane) JFour ∞ f V)
    (hg : ContMDiffOn (IPlane.prod IPlane) ICoord ∞ g U)
    (hsource : MapsTo f U c.source) (htarget : MapsTo g U c.target)
    (hmatch : EqOn g (c ∘ f) (U \ K)) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ (chartSupportedPatch c f g U) V ∧
    EqOn (chartSupportedPatch c f g U) f Kᶜ ∧
    (∀ p∈U, chartSupportedPatch c f g U =ᶠ[𝓝 p] (c.symm ∘ g)) ∧
    (∀ p∉K, chartSupportedPatch c f g U =ᶠ[𝓝 p] f) := by
  exact ⟨chart_supported_paste_smooth c f g U (IPlane.prod IPlane) V K
    hV hU hUV hK hKU hf hg hsource htarget hmatch,
    chart_supported_paste_eqOff c f g U K hsource hmatch,
    (fun p hp=>chart_supported_paste_inside_germ c f g U hU hp),
    (fun p hp=>chart_supported_paste_outside_germ c f g U K hK hsource hmatch hp)⟩

end Poincare4D.NativeChartSupportedPasting
#print axioms Poincare4D.NativeChartSupportedPasting.raw_native_chart_pasting_consumer
#print axioms Poincare4D.NativeChartSupportedPasting.actual_product_native_chart_paste
