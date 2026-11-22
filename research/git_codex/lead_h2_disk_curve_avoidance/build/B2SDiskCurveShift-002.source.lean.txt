import B2SLocalStatements
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Manifold

namespace Poincare4D.B2S

private abbrev diskHaar : Measure E4 := (Module.finBasis ℝ E4).addHaar

/-- The second complex coordinate contributes only its real part. -/
private def curveParameters : E4 →L[ℝ] ℂ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

private def badShift (F : ℂ → E4) (χ : ℂ → ℝ) (c : ℝ → E4) (p : ℂ × ℝ) : E4 :=
  (χ p.1)⁻¹ • (c p.2 - F p.1)

private def activeShiftDomain (χ : ℂ → ℝ) : Set E4 := {p | 0 < χ p.1}

private theorem curve_bad_shifts_null {F : ℂ → E4} {χ : ℂ → ℝ} {c : ℝ → E4}
    (hF : Differentiable ℝ F) (hχ : Differentiable ℝ χ) (hc : Differentiable ℝ c) :
    diskHaar ((badShift F χ c ∘ curveParameters) '' activeShiftDomain χ) = 0 := by
  let f := badShift F χ c
  let d (p : E4) : E4 →L[ℝ] E4 := (fderiv ℝ f (curveParameters p)).comp curveParameters
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero diskHaar (f' := d)
  · intro p hp
    have hp' : χ (curveParameters p).1 ≠ 0 := ne_of_gt hp
    have hdiff : DifferentiableAt ℝ f (curveParameters p) :=
      (((hχ.comp differentiable_fst) _).inv hp').smul
        (((hc.comp differentiable_snd).sub (hF.comp differentiable_fst)) _)
    exact (hdiff.hasFDerivAt.comp p curveParameters.hasFDerivAt).hasFDerivWithinAt
  · intro p _
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hker
    have hparam : curveParameters (0, Complex.I) = 0 := by
      apply Prod.ext <;> simp [curveParameters]
    have hzero : d p (0, Complex.I) = 0 := by
      simp [d,hparam]
    have hm : (0, Complex.I) ∈ (d p).toLinearMap.ker := hzero
    rw [hker] at hm
    simp at hm

/-- A small constant shift times a chosen cutoff avoids the actual curve cover. -/
theorem exists_disk_avoiding_shift (D : DiskInput E4) (F : ℂ → E4) (χ : ℂ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hχ : ContDiff ℝ ∞ χ)
    (htrack : F '' closedBall 0 1 ⊆ D.V)
    (hrange : ∀ z, χ z ∈ Icc 0 1)
    (hfixed : ∀ z ∈ closedBall 0 1, χ z = 0 → F z ∈ D.V \ D.A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E4, ‖v‖ < ε ∧ (fun z => F z + χ z • v) '' closedBall 0 1 ⊆ D.V \ D.A := by
  obtain ⟨c,hc,hcover⟩ := D.curve_cover
  obtain ⟨δ,hδ,hmargin⟩ :=
    ((isCompact_closedBall 0 1).image hF.continuous).exists_thickening_subset_open D.open_V htrack
  let Bad (i : ℕ) : Set E4 := (badShift F χ (c i) ∘ curveParameters) '' activeShiftDomain χ
  have hnull : diskHaar (⋃ i, Bad i) = 0 := measure_iUnion_null (fun i =>
    curve_bad_shifts_null (hF.differentiable (by simp)) (hχ.differentiable (by simp))
      ((hc i).contDiff.differentiable (by simp)))
  let ρ := min ε δ
  have hρ : 0 < ρ := lt_min hε hδ
  have hchoose : ∃ v ∈ ball (0 : E4) ρ, v ∉ ⋃ i, Bad i := by
    by_contra! h
    have hn : diskHaar (ball (0 : E4) ρ) = 0 :=
      measure_mono_null (fun v hv => h v hv) hnull
    exact (ne_of_gt (isOpen_ball.measure_pos diskHaar ⟨0,mem_ball_self hρ⟩)) hn
  obtain ⟨v,hv,hgood⟩ := hchoose
  have hvnorm := mem_ball_zero_iff.mp hv
  refine ⟨v,hvnorm.trans_le (min_le_left ε δ),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  by_cases hzero : χ z = 0
  · simpa [hzero] using hfixed z hz hzero
  have hdist : dist (F z + χ z • v) (F z) < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hrange z).1]
    exact (mul_le_of_le_one_left (norm_nonneg v) (hrange z).2).trans_lt
      (hvnorm.trans_le (min_le_right ε δ))
  have hV : F z + χ z • v ∈ D.V :=
    hmargin (mem_thickening_iff.mpr ⟨F z,mem_image_of_mem F hz,hdist⟩)
  refine ⟨hV, ?_⟩
  intro hA
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ⟨hA,hV⟩)
  obtain ⟨t,ht⟩ := hi
  have hv' : χ z • v = c i t - F z := by rw [ht, add_sub_cancel_left]
  have hbad : (χ z)⁻¹ • (c i t - F z) = v := by
    rw [← hv', smul_smul, inv_mul_cancel₀ hzero, one_smul]
  apply hgood
  apply mem_iUnion.mpr
  refine ⟨i, (z, (t : ℂ)), lt_of_le_of_ne (hrange z).1 (Ne.symm hzero), ?_⟩
  simpa [Function.comp_def, badShift, curveParameters] using hbad

end Poincare4D.B2S
