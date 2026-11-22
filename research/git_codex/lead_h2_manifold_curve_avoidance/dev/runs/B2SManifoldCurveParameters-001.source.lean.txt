import B2SDiskCurveShift
import DifferentialGeometry.Topology.Manifold.MapPerturbation

noncomputable section
open Set Function Metric MeasureTheory
open scoped ContDiff Manifold Topology

namespace Poincare4D.B2S

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]

private abbrev curveMeasure : Measure E4 := (Module.finBasis ℝ E4).addHaar

private def tileParameters : E4 →L[ℝ] ℂ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- The local chart version of the Euclidean Jacobian argument. Only parameters
whose disk and curve values lie in the chart are used. -/
private theorem chart_difference_null
    (e : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) L E4 ∞)
    (f : ℂ → L) (c : ℝ → L)
    (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ f)
    (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) ∞ c) :
    curveMeasure ((fun p : E4 => e (f p.1) - e (c p.2.re)) ''
      {p : E4 | f p.1 ∈ e.source ∧ c p.2.re ∈ e.source}) = 0 := by
  let F : ℂ × ℝ → E4 := fun q => e (f q.1) - e (c q.2)
  let d (p : E4) : E4 →L[ℝ] E4 := (fderiv ℝ F (tileParameters p)).comp tileParameters
  have hF : ContDiffOn ℝ ∞ (fun z => e (f z)) (f ⁻¹' e.source) :=
    (e.contMDiffOn.comp hf.contMDiffOn (fun _ h => h)).contDiffOn
  have hC : ContDiffOn ℝ ∞ (fun t => e (c t)) (c ⁻¹' e.source) :=
    (e.contMDiffOn.comp hc.contMDiffOn (fun _ h => h)).contDiffOn
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero curveMeasure (f' := d)
  · intro p hp
    have h₁ : ContDiffAt ℝ ∞ (fun z => e (f z)) (tileParameters p).1 :=
      hF.contDiffAt ((e.open_source.preimage hf.continuous).mem_nhds hp.1)
    have h₂ : ContDiffAt ℝ ∞ (fun t => e (c t)) (tileParameters p).2 :=
      hC.contDiffAt ((e.open_source.preimage hc.continuous).mem_nhds hp.2)
    have hdiff : DifferentiableAt ℝ F (tileParameters p) :=
      ((h₁.differentiableAt (by simp)).comp _ differentiableAt_fst).sub
        ((h₂.differentiableAt (by simp)).comp _ differentiableAt_snd)
    exact (hdiff.hasFDerivAt.comp p tileParameters.hasFDerivAt).hasFDerivWithinAt
  · intro p _
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hker
    have hparam : tileParameters (0, Complex.I) = 0 := by
      apply Prod.ext <;> simp [tileParameters]
    have hzero : d p (0, Complex.I) = 0 := by simp [d,hparam]
    have hm : (0, Complex.I) ∈ (d p).toLinearMap.ker := hzero
    rw [hker] at hm
    simp at hm

/-- A single arbitrarily small vector avoids the original countable curves on the
part of each curve that is actually in the chart. -/
theorem exists_small_chart_curve_avoiding_vector
    (e : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) L E4 ∞)
    (f : ℂ → L) (c : ℕ → ℝ → L)
    (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ f)
    (hc : ∀ i, ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) ∞ (c i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E4, ‖v‖ < ε ∧ ∀ i z t, f z ∈ e.source → c i t ∈ e.source →
      e (f z) - e (c i t) ≠ v := by
  let Bad (i : ℕ) : Set E4 :=
    (fun p : E4 => e (f p.1) - e (c i p.2.re)) ''
      {p : E4 | f p.1 ∈ e.source ∧ c i p.2.re ∈ e.source}
  have hnull : curveMeasure (⋃ i, Bad i) = 0 :=
    measure_iUnion_null (fun i => chart_difference_null e f (c i) hf (hc i))
  have hchoose : ∃ v ∈ ball (0 : E4) ε, v ∉ ⋃ i, Bad i := by
    by_contra! hn
    have hz : curveMeasure (ball (0 : E4) ε) = 0 := measure_mono_null
      (fun v hv => hn v hv) hnull
    exact (ne_of_gt (isOpen_ball.measure_pos curveMeasure ⟨0,mem_ball_self hε⟩)) hz
  obtain ⟨v,hv,hgood⟩ := hchoose
  refine ⟨v,mem_ball_zero_iff.mp hv,?_⟩
  intro i z t hz ht he
  apply hgood
  exact mem_iUnion.mpr ⟨i,(z,(t : ℂ)),⟨hz,by simpa using ht⟩,by simpa using he⟩

end Poincare4D.B2S
