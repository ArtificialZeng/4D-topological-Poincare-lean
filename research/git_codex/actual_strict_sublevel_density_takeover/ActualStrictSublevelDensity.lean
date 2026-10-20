import OriginalRegularTailPush
import DifferentialGeometry.Analysis.ODE.Flow.IntegralCurveTransport
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Poincare4D.StrictSublevelDensity
open ProperCobordism NativeComparisonTransport NativeBoundaryFlow
  NativeRegularSlabProduct ActualNativeRegularSlabProducts
  OriginalCountableMorseDecomposition

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem eventually_lt_of_hasDerivAt_neg_one
    (f : ℝ → ℝ) (hd : HasDerivAt f (-1) 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f t < f 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f t-f 0)<0 := by
    simpa only [zero_add, smul_eq_mul] using
      hd.tendsto_slope_zero_right.eventually_lt_const (show (-1 : ℝ)<0 by norm_num)
  filter_upwards [he, eventually_mem_nhdsWithin] with t hn (ht : 0<t)
  have hm := mul_neg_of_pos_of_neg ht hn
  rw [←mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul] at hm
  exact sub_neg.mp hm

/-- At an actual three-stratum regular band endpoint, every point of the
closed sublevel is approximated from the strict sublevel inside the SAME
capped cylinder, including its physical ends. The compact end-tangent field
and its genuine complete integral curves are constructed internally. -/
theorem closed_sublevel_eq_closure_strict_of_actual_regular_band
    (U : Opens P)
    (g : CappedCylinder (U:Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤c})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (a b : ℝ) (hab : a<b)
    (hreg : ∀x, g x∈Icc a b →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x, f₀ x∈Icc a b →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x, f₁ x∈Icc a b →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    {x : CappedCylinder (U:Set P) | g x≤a} =
      closure {x : CappedCylinder (U:Set P) | g x<a} := by
  obtain ⟨V,hV,hcompact,hrate,_hbounds,htangent,_hnonzero⟩ :=
    exists_actual_native_regular_slab_field U g f₀ f₁ hg hsub hbottom htop
      a b hreg hBreg hTreg
  have hfamily := exists_capped_complete_solution_family U V hV htangent hcompact
  obtain ⟨Φ,hzero,hcurve,_hadd,hcont,_hends,_hstationary⟩ :=
    exists_continuous_native_complete_family U V hcompact hfamily
  apply Subset.antisymm
  · intro x hx
    change g x≤a at hx
    rcases lt_or_eq_of_le hx with hlt | hxeq
    · exact subset_closure hlt
    · have hratex : (NormedSpace.fromTangentSpace (g (Φ x 0)))
          ((mfderiv nativeModel 𝓘(ℝ,ℝ) g (Φ x 0)) (V (Φ x 0)))=(-1 : ℝ) := by
        rw [hzero]
        exact hrate x (show g x∈Icc a b by rw [hxeq]; exact ⟨le_rfl,hab.le⟩)
      have hdx : HasDerivAt (g ∘ Φ x) (-1) 0 := by
        have hd := DifferentialGeometry.Analysis.ODE.hasDerivAt_df_comp_integralCurve
          g hg V (hcurve x) 0
        change HasDerivAt (g ∘ Φ x)
          ((NormedSpace.fromTangentSpace (g (Φ x 0)))
            ((mfderiv nativeModel 𝓘(ℝ,ℝ) g (Φ x 0)) (V (Φ x 0)))) 0 at hd
        rw [hratex] at hd
        exact hd
      have hdec := eventually_lt_of_hasDerivAt_neg_one (g ∘ Φ x) hdx
      have hgamma : Continuous (fun t : ℝ => Φ x t) :=
        hcont.comp (continuous_id.prodMk continuous_const)
      have hlim : Tendsto (fun t : ℝ => Φ x t) (𝓝[>] 0) (𝓝 x) := by
        have hlim0 : Tendsto (fun t : ℝ => Φ x t) (𝓝 0) (𝓝 (Φ x 0)) :=
          hgamma.continuousAt.tendsto
        simpa only [hzero x] using hlim0.mono_left nhdsWithin_le_nhds
      have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0,
          Φ x t∈{y : CappedCylinder (U:Set P) | g y<a} := by
        filter_upwards [hdec] with t ht
        simpa only [Function.comp_apply,hzero x,hxeq] using ht
      exact mem_closure_of_tendsto hlim hmem
  · apply closure_minimal ?_ (isClosed_le hg.continuous continuous_const)
    intro x hx
    exact (show g x<a from hx).le

/-- The SAME original R supplies every regularity and field hypothesis.
Neither the original function nor its exhaustion is replaced. -/
theorem original_closed_sublevel_eq_closure_strict
    {U : Opens P} (R : OriginalRealization U) (n : ℕ) :
    {x : CappedCylinder (U:Set P) | R.function x≤R.inputs.level n} =
      closure {x : CappedCylinder (U:Set P) | R.function x<R.inputs.level n} :=
  closed_sublevel_eq_closure_strict_of_actual_regular_band U
    R.function R.bottom_function R.top_function R.data.smooth R.data.sublevels
    R.bottom_baseline R.top_baseline (R.inputs.level n) (R.inputs.buffer n)
    (R.inputs.lower n) (R.inputs.regular n) (R.inputs.bottom_regular n)
    (R.inputs.top_regular n)

end Poincare4D.StrictSublevelDensity
