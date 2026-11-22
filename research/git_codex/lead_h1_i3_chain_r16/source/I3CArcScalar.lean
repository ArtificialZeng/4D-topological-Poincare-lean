import I3CScalarRegular

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric MeasureTheory
open scoped ContDiff Topology

namespace Poincare4D.H1.Handle.I3C

abbrev ArcParameter := ℝ × ℝ

def arcAffine (p : ArcParameter) (t : ℝ) : ℝ := p.1 + p.2 * t

def arcPerturb (f χ : ℝ → ℝ) (p : ArcParameter) (t : ℝ) : ℝ :=
  f t + χ t * arcAffine p t

theorem arcAffine_deriv (p : ArcParameter) (t : ℝ) :
    HasDerivAt (arcAffine p) p.2 t := by
  have h := (hasDerivAt_const t p.1).add ((hasDerivAt_id t).const_mul p.2)
  rw [mul_one,zero_add] at h
  exact h

private def badJet (g : ℝ → ℝ) (t : ℝ) : ArcParameter :=
  (g t - t * deriv g t,deriv g t)

private theorem badJet_smooth {g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hg : ContDiffOn ℝ 2 g V) : ContDiffOn ℝ 1 (badJet g) V := by
  have hD : ContDiffOn ℝ 1 (deriv g) V := by
    have h := hg.fderiv_of_isOpen hV (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (contDiffOn_const (c := (1 : ℝ)))
  exact ((hg.of_le (by norm_num)).sub (contDiffOn_id.mul hD)).prodMk hD

private theorem badJet_of_singular {f χ : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (hχ : DifferentiableAt ℝ χ t) (hn : χ t ≠ 0) (p : ArcParameter)
    (hzero : arcPerturb f χ p t = 0) (hD : deriv (arcPerturb f χ p) t = 0) :
    badJet (fun w => -(f w) / χ w) t = p := by
  let g (w : ℝ) := -(f w) / χ w
  have hg := hf.neg.div hχ hn
  have hp := hf.add (hχ.mul (arcAffine_deriv p t).differentiableAt)
  have hp' : DifferentiableAt ℝ (arcPerturb f χ p) t := hp
  have hZ : HasDerivAt (arcPerturb f χ p) 0 t := hD ▸ hp'.hasDerivAt
  have hRel : (fun w => g w - arcAffine p w) =ᶠ[𝓝 t]
      (fun w => -(arcPerturb f χ p w) / χ w) := by
    filter_upwards [hχ.continuousAt.eventually_ne hn] with w hw
    dsimp [g,arcPerturb]
    field_simp
    ring
  have hNull : HasDerivAt (fun w => -(arcPerturb f χ p w) / χ w) 0 t := by
    change HasDerivAt (-(arcPerturb f χ p) / χ) 0 t
    simpa [hzero] using hZ.neg.div hχ.hasDerivAt hn
  have hEq := (hg.hasDerivAt.sub (arcAffine_deriv p t)).unique
    (hNull.congr_of_eventuallyEq hRel)
  have hVal : g t = arcAffine p t := by
    apply (div_eq_iff hn).mpr
    unfold arcPerturb at hzero
    linarith only [hzero,mul_comm (χ t) (arcAffine p t)]
  have hDer : deriv g t = p.2 := sub_eq_zero.mp hEq
  change badJet g t = p
  rw [badJet,hVal,hDer]
  apply Prod.ext
  · dsimp [arcAffine]
    ring
  · rfl

/-- Small affine time profiles make the scalar read regular on the source
interval while preserving the given cutoff. -/
theorem small_arc_parameter_regular {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hχ : ContDiff ℝ 2 χ) {S : Set ℝ} (hFixed : ∀ t ∈ S, χ t = 0 → f t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ArcParameter, ‖p‖ < ε ∧ ∀ t ∈ S,
      arcPerturb f χ p t = 0 → deriv (arcPerturb f χ p) t ≠ 0 := by
  let V := {t | χ t ≠ 0}
  let g (t : ℝ) := -(f t) / χ t
  have hV : IsOpen V := isOpen_ne_fun hχ.continuous continuous_const
  have hg : ContDiffOn ℝ 2 g V := hf.neg.contDiffOn.div hχ.contDiffOn (fun _ ht => ht)
  let μ := (Module.finBasis ℝ ArcParameter).addHaar
  have hnull : μ (badJet g '' V) = 0 :=
    ContDiffOn.addHaar_image_eq_zero_of_finrank_lt μ hV (badJet_smooth hV hg)
      (by simp [Module.finrank_prod])
  have hChoice : ∃ p ∈ ball (0 : ArcParameter) ε, p ∉ badJet g '' V := by
    by_contra! H
    have hle : μ (ball (0 : ArcParameter) ε) ≤ μ (badJet g '' V) := measure_mono H
    exact (ne_of_gt (isOpen_ball.measure_pos μ ⟨0,mem_ball_self hε⟩))
      (le_zero_iff.mp (hnull ▸ hle))
  obtain ⟨p,hp,hgood⟩ := hChoice
  refine ⟨p,mem_ball_zero_iff.mp hp,?_⟩
  intro t ht hzero hD
  by_cases h : χ t = 0
  · exact hFixed t ht h (by simpa [arcPerturb,h] using hzero)
  · exact hgood ⟨t,h,badJet_of_singular (hf.differentiable (by norm_num) t)
      (hχ.differentiable (by norm_num) t) h p hzero hD⟩

end Poincare4D.H1.Handle.I3C
