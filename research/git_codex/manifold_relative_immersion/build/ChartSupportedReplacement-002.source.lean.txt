import ChartRelativePasting
import CompactImmersionStability

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
open CoreReembedding.WhitneyGeneralPosition
open CoreReembedding.RelativeWhitneyFilling CoreReembedding.ContinuousWhitneyFilling
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Both nested support and coordinate range control are actually chosen.
No coordinate extension, successful approximation or desired map is input. -/
theorem prepare_chart_coordinates
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) (hδ : Continuous δ)
    {V B : Set ℂ} (hV : IsOpen V) (hB : IsCompact B) (hBV : B⊆V)
    (hchart : MapsTo δ V e.source) :
    ∃ θ : ℂ→ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ⊆V ∧
      (∀ z∈B, θ=ᶠ[𝓝 z] (fun _=>1)) ∧ Continuous (coordinateExtension e δ θ) ∧
      ∃ ε : ℝ, 0<ε ∧ ∀ z∈B, ∀ v : Ambient,
        ‖v-coordinateExtension e δ θ z‖<ε → v∈e.target := by
  obtain ⟨θ,hθ,hθc,hθV,_,hone⟩ := exists_interior_cutoff hB hV hBV
  have hc := coordinateExtension_continuous e δ hδ θ hθ.continuous hθV hchart
  refine ⟨θ,hθ,hθc,hθV,hone,hc,?_⟩
  apply exists_chart_margin e δ (coordinateExtension e δ θ) hc hB (hchart.mono hBV Subset.rfl)
  intro z hz
  exact (coordinateExtension_chart_germ e δ θ (hone z hz)).self_of_nhds

theorem chartSupportedSmoothTarget_holds : chartSupportedSmoothTarget (X:=X) := by
  intro e δ hδ V U B N hV hU hB hN hNU hUB hBV hchart hsmooth
  obtain ⟨θ,hθ,_,hθV,hone,hc,ε,hε,hmargin⟩ := prepare_chart_coordinates e δ hδ hV hB hBV hchart
  let c := coordinateExtension e δ θ
  have hcs : ContDiffOn ℝ ∞ c Nᶜ := by
    intro z hz
    exact (coordinateExtension_smooth_at e δ θ hθ hθV hchart (fun hzV=>hsmooth z hzV hz)).contDiffWithinAt
  obtain ⟨g,hg,hsmall,C,hC,hCU,hfixed⟩ :=
    exists_smooth_relative_filling c hc hN hU hNU hcs hε
  have heq : EqOn c (e ∘ δ) U := fun z hz=>
    (coordinateExtension_chart_germ e δ θ (hone z (hUB hz))).self_of_nhds
  have hrange : MapsTo g U e.target := fun z hz=>hmargin z (hUB hz) (g z) (hsmall z)
  have hpath : ∀ t z, z∈U → coordinateSegment c g (t,z)∈e.target := by
    intro t z hz
    exact hmargin z (hUB hz) _ ((segment_norm_bound c g t z).trans_lt (hsmall z))
  refine ⟨chartPaste e δ g U,?_,chartPaste_replacement e δ hδ c g hc hg.continuous hU hC hCU
    (hchart.mono (hUB.trans hBV) Subset.rfl) heq hpath hfixed⟩
  intro z hz
  exact chartPaste_smooth_at e δ c g hg hU (hchart.mono (hUB.trans hBV) Subset.rfl) heq hrange
    (fun hn=>hfixed z (fun hc=>hn (hCU hc)))
    (fun hn=>hsmooth z hz (fun hN=>hn (hNU hN)))

/-- A true local manifold immersion repair, with arbitrary previously
immersed compact A. Only A∩B enters this chart; all other A germs are fixed. -/
theorem chartSupportedImmersionTarget_holds : chartSupportedImmersionTarget (X:=X) := by
  intro e δ hδ V U B K A hV hU hB hK hA hKU hUB hBV hchart himmA
  obtain ⟨θ,hθ,_,hθV,hone,hc,ε,hε,hmargin⟩ :=
    prepare_chart_coordinates e δ hδ.continuous hV hB hBV hchart
  let c := coordinateExtension e δ θ
  have hcs : ContDiff ℝ ∞ c := coordinateExtension_smooth e δ θ hθ hθV hchart (fun z _=>hδ z)
  have himmAB : ∀ z∈A∩B, Injective (fderiv ℝ c z) := by
    intro z hz
    rw [(coordinateExtension_chart_germ e δ θ (hone z hz.2)).fderiv_eq]
    exact chart_injective_derivative e δ (hchart (hBV hz.2)) (himmA z hz.1)
  obtain ⟨g,hg,himm,hsmall,C,hC,hCU,hfixed⟩ := euclidean_repair_preserving_compact c hcs hK
    (hA.inter_right hB.isClosed) hU hKU himmAB hε
  have heq : EqOn c (e ∘ δ) U := fun z hz=>
    (coordinateExtension_chart_germ e δ θ (hone z (hUB hz))).self_of_nhds
  have hrange : MapsTo g U e.target := fun z hz=>hmargin z (hUB hz) (g z) (hsmall z)
  have hpath : ∀ t z, z∈U → coordinateSegment c g (t,z)∈e.target := by
    intro t z hz
    exact hmargin z (hUB hz) _ ((segment_norm_bound c g t z).trans_lt (hsmall z))
  have hrep := chartPaste_replacement e δ hδ.continuous c g hc hg.continuous hU hC hCU
    (hchart.mono (hUB.trans hBV) Subset.rfl) heq hpath hfixed
  refine ⟨chartPaste e δ g U,?_,?_,hrep⟩
  · intro z
    exact chartPaste_smooth_at e δ c g hg hU (hchart.mono (hUB.trans hBV) Subset.rfl) heq hrange
      (fun hn=>hfixed z (fun hc=>hn (hCU hc))) (fun _=>hδ z)
  · intro z hz
    by_cases hzU : z∈U
    · apply chartPaste_injective_at e δ g hU hzU (hrange hzU)
      apply himm z
      rcases hz with hzK|hzA
      · exact Or.inl hzK
      · exact Or.inr ⟨hzA,hUB hzU⟩
    · have hzA : z∈A := hz.resolve_left (fun hzK=>hzU (hKU hzK))
      rw [(chartPaste_fixed_germ e δ c g (hchart.mono (hUB.trans hBV) Subset.rfl) heq
        (hfixed z (fun hc=>hzU (hCU hc)))).mfderiv_eq]
      exact himmA z hzA

end Poincare4D.ManifoldRelativeImmersion
