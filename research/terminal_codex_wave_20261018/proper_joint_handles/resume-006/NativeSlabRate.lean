import CompactFlowContinuity
import DifferentialGeometry.Analysis.ODE.Flow.IntegralCurveTransport

noncomputable section
set_option autoImplicit false
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeRegularSlabProduct
open DifferentialGeometry.Analysis.ODE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {M:Type*} [TopologicalSpace M] [ChartedSpace H M]
  {I:ModelWithCorners ℝ E H}

/-- The true native scalar rate and confinement. No trajectory staying in
the slab is assumed: both time directions are bounded by the original
GLOBAL derivative inequalities before the original slab normalization is used. -/
theorem native_integralCurve_slab_rate
    (g:M→ℝ) (hg:ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (V:(x:M)→TangentSpace I x) {a b:ℝ}
    (hrate:∀x,g x∈Icc a b→NormedSpace.fromTangentSpace (g x)
      (mfderiv I 𝓘(ℝ,ℝ) g x (V x))=-1)
    (hbounds:∀x,-1≤NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ,ℝ) g x (V x)) ∧
      NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ,ℝ) g x (V x))≤0)
    {γ:ℝ→M} (hγ:IsMIntegralCurve γ V) (t:ℝ)
    (h0:g (γ 0)∈Icc a b) (ht:g (γ 0)-t∈Icc a b) :
    g (γ t)=g (γ 0)-t ∧ ∀s∈uIcc 0 t,g (γ s)∈Icc a b := by
  by_cases hpos:0≤t
  · have hstay:∀s∈Icc (0:ℝ) t,γ s∈g ⁻¹' Icc a b := by
      intro s hs
      have hb:=f_rate_bounds_of_integralCurve g hg V hbounds hγ hs.1
      exact ⟨by linarith [ht.1,hs.2,hb.1],hb.2.trans h0.2⟩
    refine ⟨f_eq_sub_of_integralCurve_on_strip g hg V hrate hγ hpos hstay,?_⟩
    simpa only [uIcc_of_le hpos,Set.mem_preimage] using hstay
  · have hneg:t≤0 := le_of_not_ge hpos
    have hstay:∀s∈Icc (0:ℝ) (-t),γ (-s)∈g ⁻¹' Icc a b := by
      intro s hs
      have hb:=f_rate_bounds_of_integralCurve_back g hg V hbounds hγ hs.1
      exact ⟨h0.1.trans hb.1,by linarith [ht.2,hs.2,hb.2]⟩
    have hv:=f_add_of_integralCurve_back g hg V hrate hγ (neg_nonneg.mpr hneg) hstay
    refine ⟨by simpa only [neg_neg,sub_eq_add_neg] using hv,?_⟩
    intro s hs
    rw [uIcc_of_ge hneg] at hs
    have hh:=hstay (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
    simpa only [neg_neg,Set.mem_preimage] using hh
end Poincare4D.NativeRegularSlabProduct
