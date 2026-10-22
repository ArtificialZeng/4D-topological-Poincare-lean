import InsertionTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalBoundaryTwistInsertion
open WholeWhitneyCollar ActualMatchedWhitneyCollar ActualCollarImmersionBridge ManifoldRelativeImmersion
open ActualBoundaryTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistFitting ActualPositiveBoundaryTwist

theorem sourceMap_smooth (τ ε : ℝ) : ContDiff ℝ ∞ (sourceMap τ ε) := by
  have h : ContDiff ℝ ∞ (fun q : ActualBoundaryTwistStrip.Plane=>(ε*q.2,time τ ε q)) := by unfold time; fun_prop
  exact planeCoordinates.symm.contDiff.comp (ribbon_sources_smooth.1.comp h)
theorem inverseSource_smooth (τ ε : ℝ) : ContDiff ℝ ∞ (inverseSource τ ε) := by
  have h := ribbon_sources_smooth.2.1.comp planeCoordinates.contDiff
  change ContDiff ℝ ∞ (fun z=>(((lowerRibbonSource.symm (planeCoordinates z)).2-1/2)/ε+τ,
    (lowerRibbonSource.symm (planeCoordinates z)).1/ε))
  fun_prop

theorem inverse_source {τ ε : ℝ} (he : 0<ε) (q : ActualBoundaryTwistStrip.Plane) : inverseSource τ ε (sourceMap τ ε q)=q := by
  simp only [inverseSource,sourceMap,oldSource,planeCoordinates.apply_symm_apply,lowerRibbonSource.symm_apply_apply]
  ext <;> simp [time] <;> field_simp <;> ring

theorem source_inverse {τ ε : ℝ} (he : 0<ε) (z : ℂ) : sourceMap τ ε (inverseSource τ ε z)=z := by
  apply planeCoordinates.injective
  simp only [sourceMap,planeCoordinates.apply_symm_apply,oldSource,inverseSource]
  have h : (ε*((lowerRibbonSource.symm (planeCoordinates z)).1/ε),
      time τ ε (((lowerRibbonSource.symm (planeCoordinates z)).2-1/2)/ε+τ,
        (lowerRibbonSource.symm (planeCoordinates z)).1/ε))=lowerRibbonSource.symm (planeCoordinates z) := by
    ext <;> simp [time,he.ne'] <;> field_simp <;> ring
  rw [h,lowerRibbonSource.apply_symm_apply]

def sourceHomeomorph (τ ε : ℝ) (he : 0<ε) : ActualBoundaryTwistStrip.Plane ≃ₜ ℂ where
  toFun := sourceMap τ ε
  invFun := inverseSource τ ε
  left_inv := inverse_source he
  right_inv := source_inverse he
  continuous_toFun := (sourceMap_smooth τ ε).continuous
  continuous_invFun := (inverseSource_smooth τ ε).continuous

theorem source_lens_side {τ ε : ℝ} (he : 0<ε) (q : ActualBoundaryTwistStrip.Plane)
    (hq : planeCoordinates (sourceMap τ ε q)∈lens) : 0≤q.2 := by
  have hy : 0≤edgeScale (time τ ε q)*(ε*q.2) := by
    exact hq.2.1
  have hh := edge_scale_pos (time τ ε q)
  have hp := mul_pos hh he
  have hz : 0≤(edgeScale (time τ ε q)*ε)*q.2 := by nlinarith [hy]
  exact (mul_nonneg_iff_of_pos_left hp).mp hz

theorem sourceMap_rank {τ ε : ℝ} (he : 0<ε) (q : ActualBoundaryTwistStrip.Plane) : Injective (fderiv ℝ (sourceMap τ ε) q) := by
  have hd := fderiv_comp q ((inverseSource_smooth τ ε).differentiable (by simp) (x:=sourceMap τ ε q))
    ((sourceMap_smooth τ ε).differentiable (by simp) (x:=q))
  have hid : inverseSource τ ε ∘ sourceMap τ ε=id := funext (inverse_source he)
  rw [hid,fderiv_id] at hd
  have hl : LeftInverse (fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q)) (fderiv ℝ (sourceMap τ ε) q) :=
    fun v=>(DFunLike.congr_fun hd v).symm
  exact hl.injective

theorem negativeCutoff_smooth (η : ℝ) : ContDiff ℝ ∞ (negativeCutoff η) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)
theorem negativeCutoff_bounds (η v : ℝ) : 0≤negativeCutoff η v ∧ negativeCutoff η v≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem negativeCutoff_one {η : ℝ} (hη : 0<η) {v : ℝ} (hv : -η/2≤v) : negativeCutoff η v=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hη).mpr
  linarith
theorem negativeCutoff_zero {η : ℝ} (hη : 0<η) {v : ℝ} (hv : v≤-η) : negativeCutoff η v=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le

theorem cutPatch_smooth (χ : ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ) (sg : Bool) : ContDiff ℝ ∞ (cutPatch χ sg) := by
  unfold cutPatch
  exact baseline_smooth.add ((hχ.comp contDiff_snd).smul ((ActualNativeTwistFitting.patch_smooth sg).sub baseline_smooth))
theorem cutPatch_bottom (χ : ℝ→ℝ) (sg : Bool) (u : ℝ) : cutPatch χ sg (u,0)=straightBaseline (u,0) := by
  simp [cutPatch,ActualNativeTwistFitting.patch_bottom]
theorem cutPatch_positive {η : ℝ} (hη : 0<η) (sg : Bool) (q : ActualBoundaryTwistStrip.Plane) (hq : 0≤q.2) :
    cutPatch (negativeCutoff η) sg q=patch sg q := by
  rw [cutPatch,negativeCutoff_one hη (by linarith : -η/2≤q.2)]
  simp

theorem cutPatch_off_support {η : ℝ} (hη : 0<η) (sg : Bool) (q : ActualBoundaryTwistStrip.Plane)
    (hq : q∉sourceSupport η) : cutPatch (negativeCutoff η) sg q=straightBaseline q := by
  by_cases hg : q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2
  · simp [cutPatch,patch_germ sg q hg]
  · have hu : 1/4≤q.1 ∧ q.1≤3/4 ∧ q.2≤1 := by push_neg at hg; exact hg
    have hv : q.2 < -η := by
      by_contra hn
      exact hq ⟨⟨hu.1,hu.2.1⟩,⟨le_of_not_gt hn,hu.2.2⟩⟩
    simp [cutPatch,negativeCutoff_zero hη hv.le]
end Poincare4D.ActualGlobalBoundaryTwistInsertion
