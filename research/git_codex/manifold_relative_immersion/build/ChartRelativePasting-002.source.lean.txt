import ChartCoordinateExtension

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
open CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def chartPaste (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (g : ℂ→Ambient) (U : Set ℂ) (z : ℂ) : X :=
  if z∈U then e.symm (g z) else δ z

def coordinateSegment (c g : ℂ→Ambient) (p : unitInterval × ℂ) : Ambient :=
  c p.2+(p.1:ℝ) • (g p.2-c p.2)

def chartPath (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (c g : ℂ→Ambient) (U : Set ℂ) (p : unitInterval × ℂ) : X :=
  if p.2∈U then e.symm (coordinateSegment c g p) else δ p.2

theorem chartPaste_inside_germ
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (g : ℂ→Ambient) {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z∈U) :
    chartPaste e δ g U=ᶠ[𝓝 z] (e.symm ∘ g) := by
  filter_upwards [hU.mem_nhds hz] with y hy
  simp only [chartPaste,ite_eq_left hy,Function.comp_apply]

theorem chartPaste_fixed_germ
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (c g : ℂ→Ambient) {U : Set ℂ}
    (hchart : MapsTo δ U e.source) (heq : EqOn c (e ∘ δ) U)
    {z : ℂ} (hfixed : g=ᶠ[𝓝 z] c) : chartPaste e δ g U=ᶠ[𝓝 z] δ := by
  filter_upwards [hfixed] with y hy
  by_cases hu : y∈U
  · rw [chartPaste,ite_eq_left hu,hy,heq hu]
    exact e.left_inv (hchart hu)
  · exact ite_eq_right hu

/-- The path is continuous across the actual source seam because the
coordinate perturbation agrees in genuine germs, uniformly in time. -/
theorem chartPath_continuous
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (hδ : Continuous δ) (c g : ℂ→Ambient) (hc : Continuous c) (hg : Continuous g)
    {U C : Set ℂ} (hU : IsOpen U) (hCU : C⊆U)
    (hchart : MapsTo δ U e.source) (heq : EqOn c (e ∘ δ) U)
    (hrange : ∀ t z, z∈U → coordinateSegment c g (t,z)∈e.target)
    (hfixed : ∀ z, z∉C → g=ᶠ[𝓝 z] c) : Continuous (chartPath e δ c g U) := by
  have hseg : Continuous (coordinateSegment c g) :=
    (hc.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      ((hg.comp continuous_snd).sub (hc.comp continuous_snd)))
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.2∈U
  · have hcAt := (e.symm.contMDiffOn.continuousOn.continuousAt
      (e.open_target.mem_nhds (hrange p.1 p.2 hp))).comp hseg.continuousAt
    apply hcAt.congr_of_eventuallyEq
    filter_upwards [(hU.preimage continuous_snd).mem_nhds hp] with q hq
    change q.2∈U at hq
    simp only [chartPath,ite_eq_left hq,Function.comp_apply]
  · have hpC : p.2∉C := fun h=>hp (hCU h)
    have hf : ∀ᶠ q : unitInterval × ℂ in 𝓝 p, g q.2=c q.2 :=
      continuous_snd.continuousAt.tendsto.eventually (hfixed p.2 hpC)
    apply (hδ.continuousAt.comp continuous_snd.continuousAt).congr_of_eventuallyEq
    filter_upwards [hf] with q hq
    by_cases hu : q.2∈U
    · rw [chartPath,ite_eq_left hu,coordinateSegment,hq,sub_self,smul_zero,add_zero,heq hu]
      exact e.left_inv (hchart hu)
    · exact ite_eq_right hu

theorem chartPath_endpoints
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (c g : ℂ→Ambient) {U : Set ℂ}
    (hchart : MapsTo δ U e.source) (heq : EqOn c (e ∘ δ) U) (z : ℂ) :
    chartPath e δ c g U (0,z)=δ z ∧ chartPath e δ c g U (1,z)=chartPaste e δ g U z := by
  by_cases hz : z∈U
  · constructor
    · simp only [chartPath,ite_eq_left hz,coordinateSegment,Set.Icc.coe_zero,zero_smul,add_zero]
      rw [heq hz]
      exact e.left_inv (hchart hz)
    · simp [chartPath,chartPaste,hz,coordinateSegment]
  · simp [chartPath,chartPaste,hz]

/-- Genuine globally continuous manifold-valued paste, compact support,
source germs and a relative continuous homotopy, with range control proved. -/
theorem chartPaste_replacement
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (hδ : Continuous δ) (c g : ℂ→Ambient) (hc : Continuous c) (hg : Continuous g)
    {U C : Set ℂ} (hU : IsOpen U) (hC : IsCompact C) (hCU : C⊆U)
    (hchart : MapsTo δ U e.source) (heq : EqOn c (e ∘ δ) U)
    (hrange : ∀ t z, z∈U → coordinateSegment c g (t,z)∈e.target)
    (hfixed : ∀ z, z∉C → g=ᶠ[𝓝 z] c) : RelativeReplacement δ (chartPaste e δ g U) U := by
  have hcont := chartPath_continuous e δ hδ c g hc hg hU hCU hchart heq hrange hfixed
  have hend := chartPath_endpoints e δ c g hchart heq
  have he : (fun z=>chartPath e δ c g U (1,z))=chartPaste e δ g U := funext (fun z=>(hend z).2)
  refine ⟨?_,C,hC,hCU,?_,⟨chartPath e δ c g U,hcont⟩,hend,?_⟩
  · rw [←he]
    exact hcont.comp (continuous_const.prodMk continuous_id)
  · intro z hz
    exact chartPaste_fixed_germ e δ c g hchart heq (hfixed z hz)
  · intro t z hz
    exact ite_eq_right hz

theorem chartPaste_smooth_at
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) (c g : ℂ→Ambient)
    (hg : ContDiff ℝ ∞ g) {U : Set ℂ} (hU : IsOpen U) {z : ℂ}
    (hchart : MapsTo δ U e.source) (heq : EqOn c (e ∘ δ) U)
    (hrange : MapsTo g U e.target)
    (hfixed : z∉U → g=ᶠ[𝓝 z] c)
    (hδ : z∉U → ContMDiffAt IPlane JFour ∞ δ z) :
    ContMDiffAt IPlane JFour ∞ (chartPaste e δ g U) z := by
  by_cases hz : z∈U
  · exact ((e.symm.contMDiffOn.contMDiffAt
      (e.open_target.mem_nhds (hrange hz))).comp z hg.contMDiff.contMDiffAt).congr_of_eventuallyEq
      (chartPaste_inside_germ e δ g hU hz)
  · exact (hδ hz).congr_of_eventuallyEq (chartPaste_fixed_germ e δ c g hchart heq (hfixed hz))

theorem chartPaste_injective_at
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) (g : ℂ→Ambient)
    {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z∈U)
    (hrange : g z∈e.target) (himm : Injective (fderiv ℝ g z)) :
    Injective (mfderiv IPlane JFour (chartPaste e δ g U) z) := by
  have hg : IsDiffImmersionAt IPlane ICoord g z :=
    IsDiffImmersionAt.of_injective_of_finiteDimensional ((self_mfderiv_injective_iff g z).mpr himm)
  have he := (e.symm.isLocalDiffeomorphAt ICoord JFour ∞ hrange).isDiffImmersionAt (by simp : (∞:ℕ∞ω)≠0)
  exact ((he.comp hg).congr (chartPaste_inside_germ e δ g hU hz)).mfderiv_injective

end Poincare4D.ManifoldRelativeImmersion
