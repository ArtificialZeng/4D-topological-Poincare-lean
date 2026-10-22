import MiddleRibbonSheetLine

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOpenEdgeWhitney
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar PrescribedCornerImmersion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

private theorem smooth_homeo_derivative_surjective
    (e : WholeWhitneyCollar.Plane ≃ₜ WholeWhitneyCollar.Plane)
    (hs : ContDiff ℝ ∞ (e : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane))
    (hi : ContDiff ℝ ∞ (e.symm : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane))
    (z : WholeWhitneyCollar.Plane) :
    Surjective (mfderiv planeModel planeModel e z) := by
  have hdi : Injective (mfderiv planeModel planeModel e z) := by
    apply normed_mfderiv_injective_of_fderiv_injective
    have hd := fderiv_comp z (hi.differentiable (by simp) (x:=e z))
      (hs.differentiable (by simp) (x:=z))
    have he : (e.symm : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane) ∘ e = id :=
      funext e.symm_apply_apply
    rw [he,fderiv_id] at hd
    have hleft : LeftInverse (fderiv ℝ e.symm (e z)) (fderiv ℝ e z) := by
      intro v
      exact (DFunLike.congr_fun hd v).symm
    exact hleft.injective
  exact LinearMap.surjective_of_injective (f:=(mfderiv planeModel planeModel e z).toLinearMap) hdi

/-- A genuine smooth source coordinate change preserves the actual native
image tangent plane. This uses surjectivity, not only openness of rank. -/
theorem source_homeo_derivative_range
    (e : WholeWhitneyCollar.Plane ≃ₜ WholeWhitneyCollar.Plane)
    (hs : ContDiff ℝ ∞ (e : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane))
    (hi : ContDiff ℝ ∞ (e.symm : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane))
    (f : WholeWhitneyCollar.Plane → X) (z : WholeWhitneyCollar.Plane)
    (hf : ContMDiffAt planeModel (𝓡∂ 4) ∞ f z) :
    (mfderiv planeModel (𝓡∂ 4) (f ∘ e.symm) (e z)).range =
      (mfderiv planeModel (𝓡∂ 4) f z).range := by
  have hez : e.symm (e z) = z := e.symm_apply_apply z
  have hc := mfderiv_comp (e z) (by simpa only [hez] using hf.mdifferentiableAt (by simp))
    ((hi.contMDiff).mdifferentiableAt (by simp))
  rw [hez] at hc
  rw [hc]
  have hsurj := smooth_homeo_derivative_surjective e.symm hi hs (e z)
  ext w
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨(mfderiv planeModel planeModel e.symm (e z)) q,rfl⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨v,hv⟩ := hsurj q
    exact ⟨v,congrArg (mfderiv planeModel (𝓡∂ 4) f z) hv⟩

theorem lower_source_derivative_range
    (f : WholeWhitneyCollar.Plane → X) (z : WholeWhitneyCollar.Plane)
    (hf : ContMDiffAt planeModel (𝓡∂ 4) ∞ f z) :
    (mfderiv planeModel (𝓡∂ 4) (f ∘ lowerRibbonSource.symm) (lowerRibbonSource z)).range =
      (mfderiv planeModel (𝓡∂ 4) f z).range :=
  source_homeo_derivative_range lowerRibbonSource ribbon_sources_smooth.1
    ribbon_sources_smooth.2.1 f z hf

theorem upper_source_derivative_range
    (f : WholeWhitneyCollar.Plane → X) (z : WholeWhitneyCollar.Plane)
    (hf : ContMDiffAt planeModel (𝓡∂ 4) ∞ f z) :
    (mfderiv planeModel (𝓡∂ 4) (f ∘ upperRibbonSource.symm) (upperRibbonSource z)).range =
      (mfderiv planeModel (𝓡∂ 4) f z).range :=
  source_homeo_derivative_range upperRibbonSource ribbon_sources_smooth.2.2.1
    ribbon_sources_smooth.2.2.2 f z hf

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.source_homeo_derivative_range
