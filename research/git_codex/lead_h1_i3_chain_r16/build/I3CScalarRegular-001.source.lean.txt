import I3CChartParameters
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric MeasureTheory
open scoped ContDiff Topology

namespace Poincare4D.H1.Handle.I3C

abbrev ScalarParameter := ℝ × ℝ × ℝ

def affineParameter (p : ScalarParameter) (z : ℂ) : ℝ :=
  p.1 + z.re * p.2.1 + z.im * p.2.2

def scalarPerturb (f b : ℂ → ℝ) (p : ScalarParameter) (z : ℂ) : ℝ :=
  f z + b z * affineParameter p z

private def criticalParameter (g : ℂ → ℝ) (z : ℂ) : ScalarParameter :=
  let L := fderiv ℝ g z
  (g z - z.re * L 1 - z.im * L Complex.I,L 1,L Complex.I)

private theorem criticalParameter_smooth {g : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    ContDiffOn ℝ 1 (criticalParameter g) Ω := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ g) Ω :=
    hg.fderiv_of_isOpen hΩ (by norm_num)
  have h₁ : ContDiffOn ℝ 1 (fun z => fderiv ℝ g z 1) Ω :=
    hD.clm_apply contDiffOn_const
  have h₂ : ContDiffOn ℝ 1 (fun z => fderiv ℝ g z Complex.I) Ω :=
    hD.clm_apply contDiffOn_const
  have hre := Complex.reCLM.contDiff.contDiffOn (s := Ω) (n := (1 : ℕ∞ω))
  have him := Complex.imCLM.contDiff.contDiffOn (s := Ω) (n := (1 : ℕ∞ω))
  exact (((hg.of_le (by norm_num)).sub (hre.mul h₁)).sub (him.mul h₂)).prodMk (h₁.prodMk h₂)

private theorem affineParameter_hasFDerivAt (p : ScalarParameter) (z : ℂ) :
    HasFDerivAt (affineParameter p) (p.2.1 • Complex.reCLM + p.2.2 • Complex.imCLM) z := by
  have h := (((hasFDerivAt_const (p.1 : ℝ) z).add
    (Complex.reCLM.hasFDerivAt.const_smul p.2.1)).add
    (Complex.imCLM.hasFDerivAt.const_smul p.2.2))
  rw [zero_add] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with w
  change affineParameter p w = p.1 + p.2.1 * w.re + p.2.2 * w.im
  unfold affineParameter
  ring

private theorem criticalParameter_of_bad {f b : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hb : DifferentiableAt ℝ b z) (hn : b z ≠ 0)
    (p : ScalarParameter) (h0 : scalarPerturb f b p z = 0)
    (hD : fderiv ℝ (scalarPerturb f b p) z = 0) :
    criticalParameter (fun w => -(f w) / b w) z = p := by
  let g : ℂ → ℝ := fun w => -(f w) / b w
  have hg : DifferentiableAt ℝ g z := by
    have he : g = (-f) * b⁻¹ := funext fun w => div_eq_mul_inv _ _
    rw [he]
    exact hf.neg.mul (hb.inv hn)
  have ha := affineParameter_hasFDerivAt p z
  have hp := hf.add (hb.mul ha.differentiableAt)
  have hdp : HasFDerivAt (scalarPerturb f b p) 0 z :=
    hD ▸ (show HasFDerivAt (scalarPerturb f b p) (fderiv ℝ (scalarPerturb f b p) z) z from
      hp.hasFDerivAt)
  have hRel : (fun w => g w - affineParameter p w) =ᶠ[𝓝 z]
      (fun w => -(scalarPerturb f b p w) / b w) := by
    filter_upwards [hb.continuousAt.eventually_ne hn] with w hw
    dsimp [g,scalarPerturb]
    field_simp
    ring
  have hZero : HasFDerivAt (fun w => -(scalarPerturb f b p w) / b w)
      (0 : ℂ →L[ℝ] ℝ) z := by
    have h := hdp.neg.mul (hb.inv hn).hasFDerivAt
    have he : (fun w => -(scalarPerturb f b p w) / b w) = (-scalarPerturb f b p) * b⁻¹ :=
      funext fun w => div_eq_mul_inv _ _
    rw [he]
    simpa [h0] using h
  have hEq := (hg.hasFDerivAt.sub ha).unique (hZero.congr_of_eventuallyEq hRel)
  have hL : fderiv ℝ g z = p.2.1 • Complex.reCLM + p.2.2 • Complex.imCLM :=
    sub_eq_zero.mp hEq
  have hVal : g z = affineParameter p z := by
    dsimp [g]
    apply (div_eq_iff hn).mpr
    unfold scalarPerturb at h0
    linarith only [h0, mul_comm (b z) (affineParameter p z)]
  change criticalParameter g z = p
  rw [criticalParameter,hL,hVal]
  simp [affineParameter]
  ring

/-- A relative scalar regularization for a two-dimensional source. On the
active set the bad first jets are the image of a two-dimensional map into a
three-dimensional parameter space. A nonnegative cutoff has zero derivative
where it vanishes, so the already regular part stays regular. -/
theorem exists_small_scalar_regularPerturb {f b : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hb : ContDiff ℝ 2 b)
    (hb₀ : ∀ z, 0 ≤ b z) {ε : ℝ} (hε : 0 < ε)
    (hFixed : ∀ z ∈ Ω, b z = 0 → f z = 0 → fderiv ℝ f z ≠ 0) :
    ∃ p : ScalarParameter, ‖p‖ < ε ∧ ∀ z ∈ Ω,
      scalarPerturb f b p z = 0 → fderiv ℝ (scalarPerturb f b p) z ≠ 0 := by
  let A := Ω ∩ {z | b z ≠ 0}
  let g : ℂ → ℝ := fun z => -(f z) / b z
  have hA : IsOpen A := hΩ.inter (isOpen_ne_fun hb.continuous continuous_const)
  have hg : ContDiffOn ℝ 2 g A :=
    ((hf.mono inter_subset_left).neg).div hb.contDiffOn (fun _ hz => hz.2)
  let μ := (Module.finBasis ℝ ScalarParameter).addHaar
  have hnull : μ (criticalParameter g '' A) = 0 :=
    ContDiffOn.addHaar_image_eq_zero_of_finrank_lt μ hA (criticalParameter_smooth hA hg)
      (by simp [Module.finrank_prod])
  have hChoice : ∃ p ∈ ball (0 : ScalarParameter) ε, p ∉ criticalParameter g '' A := by
    by_contra! H
    have hle : μ (ball (0 : ScalarParameter) ε) ≤ μ (criticalParameter g '' A) :=
      measure_mono H
    exact (ne_of_gt (isOpen_ball.measure_pos μ ⟨0,mem_ball_self hε⟩))
      (le_zero_iff.mp (hnull ▸ hle))
  obtain ⟨p,hp,hpBad⟩ := hChoice
  refine ⟨p,mem_ball_zero_iff.mp hp,?_⟩
  intro z hz h0 hD
  have hdf := ((hf z hz).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
  have hdb := hb.differentiable (by norm_num) z
  by_cases h : b z = 0
  · have hMin : IsLocalMin b z := Filter.Eventually.of_forall fun w => h ▸ hb₀ w
    have hDeriv : fderiv ℝ b z = 0 := hMin.fderiv_eq_zero
    have ha := (affineParameter_hasFDerivAt p z).differentiableAt
    change fderiv ℝ (f + b * affineParameter p) z = 0 at hD
    rw [fderiv_add hdf (hdb.mul ha), fderiv_mul hdb ha, h, hDeriv] at hD
    simp only [zero_smul, smul_zero, add_zero] at hD
    exact hFixed z hz h (by simpa [scalarPerturb,h] using h0) hD
  · exact hpBad ⟨z,⟨hz,h⟩,criticalParameter_of_bad hdf hdb h p h0 hD⟩

end Poincare4D.H1.Handle.I3C
