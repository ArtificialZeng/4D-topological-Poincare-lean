import NativeChartPastingTarget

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
  (c : PartialDiffeomorph JFour ICoord X Ambient ∞) (f : M→X) (g : M→Ambient) (U : Set M)

@[simp] theorem chart_supported_paste_inside {p : M} (hp : p∈U) :
    chartSupportedPatch c f g U p=c.symm (g p) := by simp [chartSupportedPatch,hp]

@[simp] theorem chart_supported_paste_outside {p : M} (hp : p∉U) :
    chartSupportedPatch c f g U p=f p := by simp [chartSupportedPatch,hp]

theorem chart_supported_paste_eqOff (K : Set M)
    (hsource : MapsTo f U c.source) (hmatch : EqOn g (c ∘ f) (U \ K)) :
    EqOn (chartSupportedPatch c f g U) f Kᶜ := by
  intro p hp
  by_cases hpu : p∈U
  · rw [chart_supported_paste_inside c f g U hpu,hmatch ⟨hpu,hp⟩]
    exact c.left_inv (hsource hpu)
  · exact chart_supported_paste_outside c f g U hpu

variable [TopologicalSpace M]

theorem chart_supported_paste_inside_germ (hU : IsOpen U) {p : M} (hp : p∈U) :
    chartSupportedPatch c f g U =ᶠ[𝓝 p] (c.symm ∘ g) := by
  filter_upwards [hU.mem_nhds hp] with q hq
  exact chart_supported_paste_inside c f g U hq

theorem chart_supported_paste_outside_germ (K : Set M) (hK : IsClosed K)
    (hsource : MapsTo f U c.source) (hmatch : EqOn g (c ∘ f) (U \ K))
    {p : M} (hp : p∉K) : chartSupportedPatch c f g U =ᶠ[𝓝 p] f := by
  filter_upwards [hK.isOpen_compl.mem_nhds hp] with q hq
  exact chart_supported_paste_eqOff c f g U K hsource hmatch hq

/-- A genuine OPEN plateau of the input coordinates gives the exact local
native patch formula, without assuming any smoothness of the pasted map. -/
theorem chart_supported_paste_plateau_germ (R : Set M) (hR : IsOpen R)
    (hRU : R⊆U) (h : M→Ambient) (hgh : EqOn g h R) {p : M} (hp : p∈R) :
    chartSupportedPatch c f g U =ᶠ[𝓝 p] (c.symm ∘ h) := by
  filter_upwards [hR.mem_nhds hp] with q hq
  rw [chart_supported_paste_inside c f g U (hRU hq),hgh hq]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [IsManifold JFour ∞ X]

/-- Smoothness follows from the actual inverse-chart composition inside U,
and from the original map on an OPEN complement of the closed support. -/
theorem chart_supported_paste_smooth (V K : Set M)
    (hV : IsOpen V) (hU : IsOpen U) (hUV : U⊆V)
    (hK : IsClosed K) (hKU : K⊆U)
    (hf : ContMDiffOn I JFour ∞ f V)
    (hg : ContMDiffOn I ICoord ∞ g U)
    (hsource : MapsTo f U c.source) (htarget : MapsTo g U c.target)
    (hmatch : EqOn g (c ∘ f) (U \ K)) :
    ContMDiffOn I JFour ∞ (chartSupportedPatch c f g U) V := by
  intro p hp
  by_cases hpu : p∈U
  · have hin : ContMDiffAt I JFour ∞ (c.symm ∘ g) p :=
      (c.symm.contMDiffOn.comp hg htarget).contMDiffAt (hU.mem_nhds hpu)
    exact (hin.congr_of_eventuallyEq
      (chart_supported_paste_inside_germ c f g U hU hpu)).contMDiffWithinAt
  · have hpK : p∉K := fun hk=>hpu (hKU hk)
    exact ((hf.contMDiffAt (hV.mem_nhds hp)).congr_of_eventuallyEq
      (chart_supported_paste_outside_germ c f g U K hK hsource hmatch hpK)).contMDiffWithinAt

theorem nativeChartSupportedPastingTarget_holds : nativeChartSupportedPastingTarget := by
  intro E _ _ H _ I M _ _ X _ _ _ c f g V U K hV hU hUV hK hKU hf hg hsource htarget hmatch
  exact ⟨chart_supported_paste_smooth c f g U I V K hV hU hUV hK hKU hf hg hsource htarget hmatch,
    (fun p hp=>chart_supported_paste_inside c f g U hp),
    (fun p hp=>chart_supported_paste_outside c f g U hp),
    chart_supported_paste_eqOff c f g U K hsource hmatch,
    (fun p hp=>chart_supported_paste_inside_germ c f g U hU hp),
    (fun p hp=>chart_supported_paste_outside_germ c f g U K hK hsource hmatch hp)⟩

end Poincare4D.NativeChartSupportedPasting
#print axioms Poincare4D.NativeChartSupportedPasting.nativeChartSupportedPastingTarget_holds
