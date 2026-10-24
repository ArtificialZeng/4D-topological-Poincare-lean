import CornerNativeTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3CornerSourceChart
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualC3CornerRadiusHomeomorph
open ActualThirdCoreTrack (crossingAngles normalColumns angularColumns angular_normal_kernel)
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (ICoord JFour)
open ActualC3NativeRadiusReadout (readoutRect physical)

lemma cornerAffine_hasFDerivAt (c : ℂ × ℂ) (y : ℝ × ℝ) :
    HasFDerivAt (cornerAffine c)
      (normalColumns (crossingAngles false).1 (crossingAngles false).2) y :=
  (normalColumns (crossingAngles false).1 (crossingAngles false).2).hasFDerivAt.add_const c
lemma cornerAffine_smooth (c : ℂ × ℂ) : ContDiff ℝ ∞ (cornerAffine c) :=
  (normalColumns (crossingAngles false).1 (crossingAngles false).2).contDiff.add contDiff_const
lemma normalColumns_injective (u v : Circle) : Injective (normalColumns u v) := by
  apply (injective_iff_map_eq_zero (normalColumns u v)).mpr
  intro b hb
  exact (angular_normal_kernel u v 0 b (by rw [map_zero,zero_add]; exact hb)).2
lemma physical_inverse {y : ℝ × ℝ} (hy : y∈radiusTarget) :
    physical (radiusInverse y)=normalColumns (crossingAngles false).1 (crossingAngles false).2 y := by
  unfold physical
  rw [cornerRadii_radiusInverse hy]
  rfl

def nativeCornerDomain : Set (ℝ × ℝ) := radiusTarget ∩ radiusInverse ⁻¹' readoutRect
lemma nativeCornerDomain_open : IsOpen nativeCornerDomain :=
  continuousOn_radiusInverse.isOpen_inter_preimage radiusTarget_isOpen
    ActualC3NativeRadiusReadout.isOpen_readoutRect
lemma nativeCornerDomain_center : ((7/64:ℝ),(7/64:ℝ))∈nativeCornerDomain := by
  constructor
  · norm_num [radiusTarget]
  · change radiusInverse (7/64,7/64)∈readoutRect
    norm_num [radiusInverse,readoutRect]

/-- The same original glued disk and original map, in radius coordinates,
read through ONE native chart on an open neighborhood crossing the corner. -/
theorem cornerNativeTarget_holds : cornerNativeTarget := by
  intro T w hs
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨f,ψ,hcont,hf,hsrc,_,hψ,hread⟩ := sourceChartTarget_holds T w hs
  obtain ⟨i,c,hnative⟩ := ActualC3NativeRadiusReadout.nativeRadiusReadoutTarget_holds.2.2 T w hs
  have hO : nativeCornerDomain⊆ψ.source := fun y hy => hsrc.symm ▸ hy.1
  have hform : ∀ y∈nativeCornerDomain,
      ∃ h : cornerAffine c y∈fSrc T (T.children 1 w).1 i,
        f (ψ y)=fMap T (T.children 1 w).1 i ⟨cornerAffine c y,h⟩ := by
    intro y hy
    obtain ⟨h0,h1,he⟩ := hread y (hO hy)
    obtain ⟨h0',h1',hq,he'⟩ := hnative (radiusInverse y) hy.2
    rw [hs] at he'
    have hp : physical (radiusInverse y)+c=cornerAffine c y := by
      rw [physical_inverse hy.1]; rfl
    refine ⟨hp ▸ hq,?_⟩
    rw [he,he']
    congr 1
    exact Subtype.ext hp
  refine ⟨f,ψ,nativeCornerDomain,i,c,hcont,hf,hsrc,nativeCornerDomain_open,
    nativeCornerDomain_center,hO,hψ,hform,?_⟩
  intro y hy
  let χ := lChartDiffeo (ieFamily T (T.children 1 w).1) i
  have hχsrc : χ.source=fSrc T (T.children 1 w).1 i := lChartDiffeo_source _ _
  have hχ : ∀ z (hz : z∈fSrc T (T.children 1 w).1 i), χ.toPartialEquiv z=fMap T (T.children 1 w).1 i ⟨z,hz⟩ :=
    fun z hz => lChartDiffeo_apply _ _ z hz
  have hgerm : (f ∘ ψ)=ᶠ[𝓝 y] (χ.toPartialEquiv ∘ cornerAffine c) := by
    filter_upwards [nativeCornerDomain_open.mem_nhds hy] with z hz
    obtain ⟨hq,he⟩ := hform z hz
    exact he.trans (hχ _ hq).symm
  have hz : cornerAffine c y∈χ.source := hχsrc.symm ▸ (hform y hy).choose
  have ha : MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) ICoord (cornerAffine c) y :=
    (cornerAffine_smooth c).contMDiff.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt ICoord JFour χ (cornerAffine c y) := χ.mdifferentiableAt (by simp) hz
  have hd := hc.comp y ha
  refine ⟨hd.congr_of_eventuallyEq hgerm,?_⟩
  rw [hgerm.mfderiv_eq,mfderiv_comp y hc ha,mfderiv_eq_fderiv,(cornerAffine_hasFDerivAt c y).fderiv]
  exact (ActualThirdCoreTrack.chart_derivative_injective χ hz).comp
    (normalColumns_injective (crossingAngles false).1 (crossingAngles false).2)

end Poincare4D.ActualC3CornerSourceChart
#print axioms Poincare4D.ActualC3CornerSourceChart.cornerNativeTarget_holds
