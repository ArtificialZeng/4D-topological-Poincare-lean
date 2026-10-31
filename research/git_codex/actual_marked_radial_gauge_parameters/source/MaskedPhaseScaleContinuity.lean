import MarkedRadialParametersScalar

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMarkedRadialGaugeParameters
open Set Function Filter Metric Topology
open ActualParametricRadialShell

/-- The phase singularity is removed by a genuinely locally-zero bump. This
generic continuity proof has no original manifold/plumbing data in its type. -/
theorem continuous_masked_phase_scale (N : Circle × Circle → ℝ) (hN : Continuous N)
    (b : C(ℂ,ℝ)) (hzero : ∀ᶠ z : ℂ in 𝓝 0,b z=0) :
    Continuous (fun q : (ℝ × ℂ) × Circle =>
      1+clippedTime q.1.1*b q.1.2*(N (direction q.1.2,q.2)-1)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hZ : Continuous (fun q : (ℝ × ℂ) × Circle => q.1.2) :=
    continuous_snd.comp continuous_fst
  have hZp : ContinuousAt (fun q : (ℝ × ℂ) × Circle => q.1.2) p :=
    hZ.continuousAt
  by_cases hz : p.1.2=0
  · have htend : Tendsto (fun q : (ℝ × ℂ) × Circle => q.1.2) (𝓝 p) (𝓝 0) := by
      have hh := hZ.tendsto p
      rw [hz] at hh
      exact hh
    have heq : (fun q : (ℝ × ℂ) × Circle =>
        1+clippedTime q.1.1*b q.1.2*(N (direction q.1.2,q.2)-1)) =ᶠ[𝓝 p]
        (fun _ : (ℝ × ℂ) × Circle => (1:ℝ)) := by
      filter_upwards [htend.eventually hzero] with q hq
      simp only [hq,mul_zero,zero_mul,add_zero]
    exact (continuousAt_const : ContinuousAt
      (fun _ : (ℝ × ℂ) × Circle => (1:ℝ)) p).congr_of_eventuallyEq heq
  · have hDir : ContinuousAt (fun q : (ℝ × ℂ) × Circle => direction q.1.2) p :=
      (direction_continuousAt hz).comp' (x := p) hZp
    have hNormal : ContinuousAt
        (fun q : (ℝ × ℂ) × Circle => N (direction q.1.2,q.2)) p :=
      hN.continuousAt.comp' (x := p) (hDir.prodMk continuous_snd.continuousAt)
    have hTime : ContinuousAt (fun q : (ℝ × ℂ) × Circle => clippedTime q.1.1) p :=
      clippedTime_continuous.continuousAt.comp' (x := p)
        (continuous_fst.comp continuous_fst).continuousAt
    have hBump : ContinuousAt (fun q : (ℝ × ℂ) × Circle => b q.1.2) p :=
      b.continuous.continuousAt.comp' (x := p) hZp
    have hOne : ContinuousAt (fun _ : (ℝ × ℂ) × Circle => (1:ℝ)) p := continuousAt_const
    exact hOne.add ((hTime.mul hBump).mul (hNormal.sub hOne))

end Poincare4D.ActualMarkedRadialGaugeParameters
#print axioms Poincare4D.ActualMarkedRadialGaugeParameters.continuous_masked_phase_scale
