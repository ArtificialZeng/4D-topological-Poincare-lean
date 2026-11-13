import HLFGlueClocks

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Smooth finite-sum normalization; no countability hypothesis. -/
theorem hlf_scalar_normalization (D : W U → ℝ)
    (hD : ContMDiff nativeModel 𝓘(ℝ) ∞ D) (hD0 : ∀ w, 0 ≤ D w) :
    ∃ g : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ) ∞ g ∧
      ∀ w, 1 / 2 < D w → g w * D w = 1 := by
  let θ : W U → ℝ := fun w => Real.smoothTransition (4 * D w - 1)
  have hθ : ContMDiff nativeModel 𝓘(ℝ) ∞ θ :=
    Real.smoothTransition.contDiff.contMDiff.comp ((contMDiff_const.mul hD).sub contMDiff_const)
  have hp : ∀ w, 0 < D w + 1 - θ w := by
    intro w
    by_cases hd : D w = 0
    · have hz : θ w = 0 := Real.smoothTransition.zero_of_nonpos (by rw [hd]; norm_num)
      rw [hd,hz]; norm_num
    · have hdp : 0 < D w := lt_of_le_of_ne (hD0 w) (Ne.symm hd)
      have ht : θ w ≤ 1 := Real.smoothTransition.le_one _
      linarith
  refine ⟨fun w => θ w / (D w + 1 - θ w),
    hθ.div₀ ((hD.add contMDiff_const).sub hθ) (fun w => ne_of_gt (hp w)),?_⟩
  intro w hw
  have ht : θ w = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  change θ w / (D w + 1 - θ w) * D w = 1
  rw [ht]
  have hn : D w ≠ 0 := by linarith
  simpa only [add_sub_cancel_right] using one_div_mul_cancel hn
end Poincare4D.H1.Handle
