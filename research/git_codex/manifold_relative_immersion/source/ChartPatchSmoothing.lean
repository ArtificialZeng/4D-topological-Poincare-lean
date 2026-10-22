import FiniteNativeChartCover

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
open CoreReembedding.WhitneyGeneralPosition CoreReembedding.RelativeWhitneyFilling
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Smooth only one source core of a merely continuous manifold-valued map,
while preserving EVERY point where the old map was smooth. This avoids the
false assumption that the rest of the unsmoothed compact core lies in this
chart. The output need not yet be smooth on the intervening support annulus. -/
theorem chart_patch_smoothing
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (hδ : Continuous δ) {V U B K : Set ℂ}
    (hV : IsOpen V) (hU : IsOpen U) (hB : IsCompact B) (hK : IsCompact K)
    (hKU : K⊆U) (hUB : U⊆B) (hBV : B⊆V) (hchart : MapsTo δ V e.source) :
    ∃ d : ℂ→X, (∀ z∈K, ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ z, ContMDiffAt IPlane JFour ∞ δ z → ContMDiffAt IPlane JFour ∞ d z) ∧
      RelativeReplacement δ d U := by
  obtain ⟨θ,hθ,_,hθV,hone,hc,ε,hε,hmargin⟩ :=
    prepare_chart_coordinates e δ hδ hV hB hBV hchart
  let c := coordinateExtension e δ θ
  obtain ⟨a,ha,hasmall,_⟩ := hc.exists_contDiff_approx (⊤:ℕ∞)
    (continuous_const : Continuous (fun _ : ℂ=>ε)) (fun _=>hε)
  have hsmall : ∀ z, ‖a z-c z‖<ε := by
    intro z
    simpa only [dist_eq_norm] using hasmall z
  obtain ⟨ρ,hρ,hρc,hρU,hρ01,hρone⟩ := exists_interior_cutoff hK hU hKU
  let g : ℂ→Ambient := fun z=>c z+ρ z • (a z-c z)
  have hg : Continuous g := hc.add (hρ.continuous.smul (ha.continuous.sub hc))
  have hgsmall : ∀ z, ‖g z-c z‖<ε := by
    intro z
    change ‖c z+ρ z • (a z-c z)-c z‖<ε
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hρ01 z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρ01 z).2).trans_lt (hsmall z)
  have hfixed : ∀ z, z∉tsupport ρ → g=ᶠ[𝓝 z] c := by
    intro z hz
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hz] with y hy
    change c y+ρ y • (a y-c y)=c y
    simp only [image_eq_zero_of_notMem_tsupport hy,zero_smul,add_zero]
  have heq : EqOn c (e ∘ δ) U := fun z hz=>
    (coordinateExtension_chart_germ e δ θ (hone z (hUB hz))).self_of_nhds
  have hrange : MapsTo g U e.target := fun z hz=>hmargin z (hUB hz) (g z) (hgsmall z)
  have hpath : ∀ t z, z∈U → coordinateSegment c g (t,z)∈e.target := by
    intro t z hz
    exact hmargin z (hUB hz) _ ((segment_norm_bound c g t z).trans_lt (hgsmall z))
  have hchartU : MapsTo δ U e.source := hchart.mono (hUB.trans hBV) Subset.rfl
  have hgK : ∀ z∈K, g=ᶠ[𝓝 z] a := by
    intro z hz
    filter_upwards [hρone z hz] with y hy
    change c y+ρ y • (a y-c y)=a y
    simp only [hy,one_smul,add_sub_cancel]
  have hsmooth : ∀ z, (z∈K ∨ ContMDiffAt IPlane JFour ∞ δ z) →
      ContMDiffAt IPlane JFour ∞ (chartPaste e δ g U) z := by
    intro z hz
    by_cases hzU : z∈U
    · have hgAt : ContDiffAt ℝ ∞ g z := by
        rcases hz with hzK|hzold
        · exact ha.contDiffAt.congr_of_eventuallyEq (hgK z hzK)
        · have hcAt : ContDiffAt ℝ ∞ c z := coordinateExtension_smooth_at e δ θ hθ hθV hchart (fun _=>hzold)
          exact hcAt.add (hρ.contDiffAt.smul (ha.contDiffAt.sub hcAt))
      exact ((e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds (hrange hzU))).comp z
        hgAt.contMDiffAt).congr_of_eventuallyEq (chartPaste_inside_germ e δ g hU hzU)
    · have hold : ContMDiffAt IPlane JFour ∞ δ z := hz.resolve_left (fun hzK=>hzU (hKU hzK))
      exact hold.congr_of_eventuallyEq (chartPaste_fixed_germ e δ c g hchartU heq
        (hfixed z (fun hzC=>hzU (hρU hzC))))
  exact ⟨chartPaste e δ g U,fun z hz=>hsmooth z (Or.inl hz),
    fun z hz=>hsmooth z (Or.inr hz),
    chartPaste_replacement e δ hδ c g hc hg hU hρc.isCompact hρU hchartU heq hpath hfixed⟩

end Poincare4D.ManifoldRelativeImmersion
