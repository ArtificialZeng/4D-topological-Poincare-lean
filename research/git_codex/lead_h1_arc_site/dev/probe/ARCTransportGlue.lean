import ARCTransportStatements
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Smooth gluing with a common straight model on the two relevant half-germs.
The branch extensions need not agree on the unused halves. -/
theorem smooth_glue {f g h : ℝ → W U} {a r : ℝ} (hr : 0 < r)
    (hf : ContMDiff 𝓘(ℝ) nativeModel ∞ f) (hg : ContMDiff 𝓘(ℝ) nativeModel ∞ g)
    (hh : ContMDiffAt 𝓘(ℝ) nativeModel ∞ h a)
    (hleft : ∀ t ∈ ball a r, t ≤ a → f t = h t)
    (hright : ∀ t ∈ ball a r, a ≤ t → g t = h t) :
    ContMDiff 𝓘(ℝ) nativeModel ∞ ((Iic a).piecewise f g) := by
  intro x
  rcases lt_trichotomy x a with hx | rfl | hx
  · have heq : (Iic a).piecewise f g =ᶠ[nhds x] f := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [piecewise, mem_Iic, ite_eq_left (le_of_lt (mem_Iio.mp hy))]
    exact hf.contMDiffAt.congr_of_eventuallyEq heq
  · have heq : (Iic x).piecewise f g =ᶠ[nhds x] h := by
      filter_upwards [ball_mem_nhds x hr] with y hy
      by_cases hyx : y ≤ x
      · simp only [piecewise, mem_Iic, ite_eq_left hyx]
        exact hleft y hy hyx
      · simp only [piecewise, mem_Iic, ite_eq_right hyx]
        exact hright y hy (le_of_not_ge hyx)
    exact hh.congr_of_eventuallyEq heq
  · have heq : (Iic a).piecewise f g =ᶠ[nhds x] g := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp only [piecewise, mem_Iic, ite_eq_right (not_le.mpr (mem_Ioi.mp hy))]
    exact hg.contMDiffAt.congr_of_eventuallyEq heq

/-- Injective gluing is independent of smoothness; the only cross-branch
geometric hypothesis is the exact one-point image intersection. -/
theorem injective_glue {F : Type*} {f g : ℝ → F} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hf : InjOn f (Icc 0 a)) (hg : InjOn g (Icc a 1)) (hfg : f a = g a)
    (hinter : (f '' Icc 0 a) ∩ (g '' Icc a 1) = {f a}) :
    InjOn ((Iic a).piecewise f g) (Icc 0 1) := by
  have hcross : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc a 1, f s = g t → s = t := by
    intro s hs t ht heq
    have hmem : f s ∈ (f '' Icc 0 a) ∩ (g '' Icc a 1) :=
      ⟨⟨s,hs,rfl⟩,⟨t,ht,heq.symm⟩⟩
    rw [hinter] at hmem
    have hsf : f s = f a := hmem
    have hsa := hf hs ⟨ha0.le,le_rfl⟩ hsf
    have hta := hg ht ⟨le_rfl,ha1.le⟩ (heq.symm.trans (hsf.trans hfg))
    exact hsa.trans hta.symm
  intro s hs t ht heq
  by_cases hsa : s ≤ a <;> by_cases hta : t ≤ a
  · simp only [piecewise, mem_Iic, ite_eq_left hsa, ite_eq_left hta] at heq
    exact hf ⟨hs.1,hsa⟩ ⟨ht.1,hta⟩ heq
  · simp only [piecewise, mem_Iic, ite_eq_left hsa, ite_eq_right hta] at heq
    exact hcross s ⟨hs.1,hsa⟩ t ⟨le_of_not_ge hta,ht.2⟩ heq
  · simp only [piecewise, mem_Iic, ite_eq_right hsa, ite_eq_left hta] at heq
    exact (hcross t ⟨ht.1,hta⟩ s ⟨le_of_not_ge hsa,hs.2⟩ heq.symm).symm
  · simp only [piecewise, mem_Iic, ite_eq_right hsa, ite_eq_right hta] at heq
    exact hg ⟨le_of_not_ge hsa,hs.2⟩ ⟨le_of_not_ge hta,ht.2⟩ heq
end Poincare4D.H1.Handle.H1I2.ARCTransport
