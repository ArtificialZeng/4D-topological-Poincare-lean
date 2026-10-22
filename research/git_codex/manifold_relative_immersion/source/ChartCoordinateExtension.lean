import ManifoldRelativeTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
open CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The partial chart is used only on δ⁻¹(source). The actual cutoff makes
this a genuine zero extension even though the chart is total as a function. -/
def coordinateExtension (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (θ : ℂ→ℝ) (z : ℂ) : Ambient := θ z • e (δ z)

theorem coordinateExtension_zero_germ
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) (θ : ℂ→ℝ)
    {z : ℂ} (hz : z∉tsupport θ) : coordinateExtension e δ θ=ᶠ[𝓝 z] (fun _=>0) := by
  filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hz] with y hy
  simp only [coordinateExtension,image_eq_zero_of_notMem_tsupport hy,zero_smul]

theorem coordinateExtension_chart_germ
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) (θ : ℂ→ℝ)
    {z : ℂ} (hz : θ=ᶠ[𝓝 z] (fun _=>1)) :
    coordinateExtension e δ θ=ᶠ[𝓝 z] (e ∘ δ) := by
  filter_upwards [hz] with y hy
  simp only [coordinateExtension,hy,one_smul,Function.comp_apply]

theorem coordinateExtension_continuous
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) (hδ : Continuous δ)
    (θ : ℂ→ℝ) (hθ : Continuous θ) {V : Set ℂ}
    (hsupp : tsupport θ⊆V) (hchart : MapsTo δ V e.source) :
    Continuous (coordinateExtension e δ θ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z∈tsupport θ
  · exact hθ.continuousAt.smul
      ((e.contMDiffOn.continuousOn.continuousAt (e.open_source.mem_nhds (hchart (hsupp hz)))).comp hδ.continuousAt)
  · exact ContinuousAt.congr_of_eventuallyEq continuousAt_const (coordinateExtension_zero_germ e δ θ hz)

theorem coordinateExtension_smooth_at
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X)
    (θ : ℂ→ℝ) (hθ : ContDiff ℝ ∞ θ) {V : Set ℂ}
    (hsupp : tsupport θ⊆V) (hchart : MapsTo δ V e.source)
    {z : ℂ} (hδ : z∈V → ContMDiffAt IPlane JFour ∞ δ z) :
    ContDiffAt ℝ ∞ (coordinateExtension e δ θ) z := by
  by_cases hz : z∈tsupport θ
  · have he := (e.contMDiffOn.contMDiffAt
      (e.open_source.mem_nhds (hchart (hsupp hz)))).comp z (hδ (hsupp hz))
    exact ((hθ.contMDiff.contMDiffAt).smul he).contDiffAt
  · exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const (coordinateExtension_zero_germ e δ θ hz)

theorem coordinateExtension_smooth
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X)
    (θ : ℂ→ℝ) (hθ : ContDiff ℝ ∞ θ) {V : Set ℂ}
    (hsupp : tsupport θ⊆V) (hchart : MapsTo δ V e.source)
    (hδ : ∀ z∈V, ContMDiffAt IPlane JFour ∞ δ z) :
    ContDiff ℝ ∞ (coordinateExtension e δ θ) :=
  contDiff_iff_contDiffAt.mpr (fun z=>coordinateExtension_smooth_at e δ θ hθ hsupp hchart (hδ z))

/-- Positive uniform coordinate range control is DERIVED from the actual
compact chart image. Every short straight segment below stays in e.target. -/
theorem exists_chart_margin
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X)
    (c : ℂ→Ambient) (hc : Continuous c) {B : Set ℂ} (hB : IsCompact B)
    (hchart : MapsTo δ B e.source) (heq : EqOn c (e ∘ δ) B) :
    ∃ ε : ℝ, 0<ε ∧ ∀ z∈B, ∀ v : Ambient, ‖v-c z‖<ε → v∈e.target := by
  have hK : IsCompact (c '' B) := hB.image hc
  have hKt : c '' B⊆e.target := by
    rintro _ ⟨z,hz,rfl⟩
    rw [heq hz]
    exact e.map_source (hchart hz)
  obtain ⟨ε,hε,hsub⟩ := hK.exists_cthickening_subset_open e.open_target hKt
  refine ⟨ε,hε,?_⟩
  intro z hz v hv
  apply hsub
  exact mem_cthickening_of_dist_le v (c z) ε (c '' B) ⟨z,hz,rfl⟩
    (by simpa only [dist_eq_norm] using hv.le)

theorem segment_norm_bound (c g : ℂ→Ambient) (t : unitInterval) (z : ℂ) :
    ‖(c z+(t:ℝ) • (g z-c z))-c z‖≤‖g z-c z‖ := by
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.property.2

/-- The forward chart transports actual rank, rather than treating an
arbitrary chart-valued expression as automatically immersed. -/
theorem self_mfderiv_injective_iff (f : ℂ→Ambient) (z : ℂ) :
    Injective (mfderiv IPlane ICoord f z) ↔ Injective (fderiv ℝ f z) := by
  rw [mfderiv_eq_fderiv]
  let A : TangentSpace IPlane z ≃L[ℝ] ℂ := NormedSpace.fromTangentSpace z
  let B : TangentSpace ICoord (f z) ≃L[ℝ] Ambient := NormedSpace.fromTangentSpace (f z)
  change Injective (fun v=>B.symm (fderiv ℝ f z (A v))) ↔ Injective (fderiv ℝ f z)
  constructor
  · intro h v w hvw
    apply A.symm.injective
    apply h
    simp only [ContinuousLinearEquiv.apply_symm_apply,hvw]
  · intro h v w hvw
    exact A.injective (h (B.symm.injective hvw))

theorem chart_injective_derivative
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) {z : ℂ}
    (hz : δ z∈e.source) (himm : Injective (mfderiv IPlane JFour δ z)) :
    Injective (fderiv ℝ (e ∘ δ) z) := by
  have hi : IsDiffImmersionAt IPlane JFour δ z :=
    IsDiffImmersionAt.of_injective_of_finiteDimensional himm
  have he := (e.isLocalDiffeomorphAt JFour ICoord ∞ hz).isDiffImmersionAt (by simp : (∞:ℕ∞ω)≠0)
  exact (self_mfderiv_injective_iff (e ∘ δ) z).mp (he.comp hi).mfderiv_injective

end Poincare4D.ManifoldRelativeImmersion
