import NativeInteriorCharts

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Rank equivalence in a genuine local interior chart. No varying-fibre
continuity of the global native derivative is asserted. -/
theorem native_rank_iff_chart (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (hδ : Continuous δ) {z : ℂ} (hz : δ z∈e.source) :
    Injective (mfderiv IPlane JFour δ z) ↔ Injective (fderiv ℝ (e ∘ δ) z) := by
  constructor
  · exact chart_injective_derivative e δ hz
  · intro h
    have hg : IsDiffImmersionAt IPlane ICoord (e ∘ δ) z :=
      IsDiffImmersionAt.of_injective_of_finiteDimensional ((self_mfderiv_injective_iff _ z).mpr h)
    have he := (e.symm.isLocalDiffeomorphAt ICoord JFour ∞ (e.map_source hz)).isDiffImmersionAt
      (by simp : (∞:ℕ∞ω)≠0)
    have hf : (e.symm ∘ (e ∘ δ))=ᶠ[𝓝 z] δ := by
      filter_upwards [(e.open_source.preimage hδ).mem_nhds hz] with y hy
      exact e.left_inv hy
    exact ((he.comp (f:=e ∘ δ) (x:=z) hg).congr hf.symm).mfderiv_injective

/-- Native rank is open on the actual interior working region. The proof
uses a genuine interior chart, a smooth coordinate zero extension near each
point, and openness of injectivity for its continuous Euclidean derivative. -/
theorem isOpen_interior_immersed (δ : ℂ→X) (hδ : ContMDiff IPlane JFour ∞ δ) :
    IsOpen {z | JFour.IsInteriorPoint (δ z) ∧ Injective (mfderiv IPlane JFour δ z)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let e := nativeInteriorChart (δ z)
  let V := δ ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage hδ.continuous
  have hzV : z∈V := mem_nativeInteriorChart_source (δ z) hz.1
  obtain ⟨θ,hθ,_,hθV,hone,_,_,_,_⟩ := prepare_chart_coordinates e δ hδ.continuous hV
    (isCompact_singleton : IsCompact ({z}:Set ℂ)) (singleton_subset_iff.mpr hzV) (fun _ hy=>hy)
  let c := coordinateExtension e δ θ
  have hc : ContDiff ℝ ∞ c := coordinateExtension_smooth e δ θ hθ hθV (fun _ hy=>hy) (fun y _=>hδ y)
  have hgerm : c=ᶠ[𝓝 z] (e ∘ δ) := coordinateExtension_chart_germ e δ θ (hone z (mem_singleton z))
  have hcz : Injective (fderiv ℝ c z) := by
    rw [hgerm.fderiv_eq]
    exact chart_injective_derivative e δ hzV hz.2
  have hD := hc.fderiv_right (by simp : ∞+1≤(∞:ℕ∞ω))
  have hopen := ContinuousLinearMap.isOpen_injective.preimage hD.continuous
  filter_upwards [hopen.mem_nhds hcz,hgerm.eventuallyEq_nhds,hV.mem_nhds hzV] with y hy hyc hyV
  refine ⟨nativeInteriorChart_source_interior (δ z) hyV,?_⟩
  apply (native_rank_iff_chart e δ hδ.continuous hyV).mpr
  rw [←hyc.fderiv_eq]
  exact hy

/-- The true native rank-failure set in compact S is compact and lies inside
U. Interior membership is used only on the original working image. -/
theorem compact_native_bad_rank (δ : ℂ→X) (hδ : ContMDiff IPlane JFour ∞ δ)
    {S U : Set ℂ} (hS : IsCompact S)
    (himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    IsCompact {z∈S | ¬Injective (mfderiv IPlane JFour δ z)} ∧
      {z∈S | ¬Injective (mfderiv IPlane JFour δ z)}⊆U := by
  have heq : {z∈S | ¬Injective (mfderiv IPlane JFour δ z)} =
      S \ {z | JFour.IsInteriorPoint (δ z) ∧ Injective (mfderiv IPlane JFour δ z)} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_sdiff]
    constructor
    · rintro ⟨hz,hn⟩
      exact ⟨hz,fun h=>hn h.2⟩
    · rintro ⟨hz,hn⟩
      exact ⟨hz,fun h=>hn ⟨hinterior z hz,h⟩⟩
  refine ⟨?_,?_⟩
  · rw [heq]
    exact hS.diff (isOpen_interior_immersed δ hδ)
  · intro z hz
    by_contra hn
    exact hz.2 (himm z hz.1 hn)

end Poincare4D.ManifoldRelativeCompletion
