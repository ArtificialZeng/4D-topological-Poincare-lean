import B2SManifoldRankTarget

noncomputable section
open Set Metric MeasureTheory Function Filter
open scoped ContDiff Manifold Topology

namespace Poincare4D.B2S.ManifoldRank

/-- The weight fixes the whole rim for every cutoff and parameter. -/
def rimWeight (ρ : ℂ → ℝ) (z : ℂ) : ℝ := (Complex.normSq z - 1) * ρ z

def rimMove (c : ℂ → E4) (ρ : ℂ → ℝ) (v : E4) (z : ℂ) : E4 :=
  c z + rimWeight ρ z • v

theorem normSq_smooth : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
  simp only [Complex.normSq_apply]
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact (hr.mul hr).add (hi.mul hi)

theorem rimWeight_smooth {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (rimWeight ρ) :=
  (normSq_smooth.sub contDiff_const).mul hρ

theorem rimMove_smooth {c : ℂ → E4} (hc : ContDiff ℝ ∞ c) {ρ : ℂ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (v : E4) : ContDiff ℝ ∞ (rimMove c ρ v) :=
  hc.add ((rimWeight_smooth hρ).smul contDiff_const)

theorem rimMove_fderiv {c : ℂ → E4} (hc : ContDiff ℝ ∞ c) {ρ : ℂ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (v : E4) (z : ℂ) :
    fderiv ℝ (rimMove c ρ v) z =
      fderiv ℝ c z + (fderiv ℝ (rimWeight ρ) z).smulRight v :=
  (((hc.differentiable (by simp) z).hasFDerivAt).add
    (((rimWeight_smooth hρ).differentiable (by simp) z).hasFDerivAt.smul_const v)).fderiv

theorem rimMove_at_circle (c : ℂ → E4) (ρ : ℂ → ℝ) (v : E4)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : rimMove c ρ v z = c z := by
  rw [rimMove, rimWeight, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hz]
  simp

/-- The cutoff contributes only its value to the derivative on the rim. -/
theorem rimMove_fderiv_circle {c : ℂ → E4} (hc : ContDiff ℝ ∞ c) {ρ : ℂ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (v : E4) {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    fderiv ℝ (rimMove c ρ v) z w =
      fderiv ℝ c z w + (2 * ρ z * (star z * w).re) • v := by
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have hd := (hr.mul hr).add (hi.mul hi)
  change HasFDerivAt (fun z : ℂ => Complex.normSq z) _ z at hd
  have h := (hd.sub_const 1).mul ((hρ.differentiable (by simp) z).hasFDerivAt)
  have h' : HasFDerivAt (rimWeight ρ) _ z := h
  rw [rimMove_fderiv hc hρ, h'.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.normSq_eq_norm_sq, hz, one_pow, sub_self, zero_smul, zero_add,
    smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  congr 2
  ring

private def uncutMove (c : ℂ → E4) (v : E4) : ℂ → E4 := rimMove c (fun _ => 1) v

private theorem uncutMove_fderiv (c : ℂ → E4) (hc : ContDiff ℝ ∞ c) (v : E4)
    (z w : ℂ) (hz : ‖z‖ = 1) :
    fderiv ℝ (uncutMove c v) z w =
      fderiv ℝ c z w + (2 * (star z * w).re) • v := by
  simpa [uncutMove] using rimMove_fderiv_circle (ρ := fun _ => (1:ℝ)) hc contDiff_const v hz w

private theorem radial_tangent_decomposition (z w : ℂ) (hz : ‖z‖ = 1) :
    (star z * w).re • z + (star z * w).im • (Complex.I * z) = w := by
  have hz' : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]
    norm_num
  calc
    _ = ((↑(star z * w).re : ℂ) + ↑(star z * w).im * Complex.I) * z := by
      simp only [Complex.real_smul]
      ring
    _ = w := by
      rw [Complex.re_add_im]
      calc
        (star z * w) * z = (star z * z) * w := by ring
        _ = w := by rw [hz', one_mul]

theorem tangent_re_zero (z : ℂ) (hz : ‖z‖ = 1) :
    (star z * (Complex.I * z)).re = 0 := by
  have he : star z * (Complex.I * z) = (star z * z) * Complex.I := by ring
  rw [he, Complex.star_def, Complex.conj_mul', hz]
  norm_num

private theorem radial_re_one (z : ℂ) (hz : ‖z‖ = 1) : (star z * z).re = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz]
  norm_num

private theorem exists_bad_radial_coefficient (c : ℂ → E4) (hc : ContDiff ℝ ∞ c) (v : E4)
    (z : ℂ) (hz : ‖z‖ = 1)
    (htan : fderiv ℝ c z (Complex.I*z) ≠ 0)
    (hbad : ¬ Injective (fderiv ℝ (uncutMove c v) z)) :
    ∃ coefficient : ℝ, v = (2 : ℝ)⁻¹ •
      (coefficient • fderiv ℝ c z (Complex.I * z) - fderiv ℝ c z z) := by
  let L := fderiv ℝ (uncutMove c v) z
  have ht : L (Complex.I * z) = fderiv ℝ c z (Complex.I * z) := by
    dsimp only [L]
    rw [uncutMove_fderiv c hc v z _ hz, tangent_re_zero z hz, mul_zero, zero_smul, add_zero]
  have ht0 : L (Complex.I * z) ≠ 0 := ht.trans_ne htan
  have hr : L z = fderiv ℝ c z z + (2 : ℝ) • v := by
    dsimp only [L]
    rw [uncutMove_fderiv c hc v z _ hz, radial_re_one z hz, mul_one]
  have hker : ¬ ∀ w : ℂ, L w = 0 → w = 0 := by
    intro h
    apply hbad
    exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  push Not at hker
  obtain ⟨w, hw, hw0⟩ := hker
  let a := (star z * w).re
  let b := (star z * w).im
  have hab : a • z + b • (Complex.I * z) = w := radial_tangent_decomposition z w hz
  have he : a • L z + b • L (Complex.I * z) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, hab, hw]
  have ha : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by
      simpa [ha, smul_eq_zero, ht0] using he
    exact hw0 (by simpa [ha, hb] using hab.symm)
  have hrel : L z = (a⁻¹ * -b) • L (Complex.I * z) := by
    calc
      L z = a⁻¹ • (a • L z) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = a⁻¹ • -(b • L (Complex.I * z)) := by rw [eq_neg_of_add_eq_zero_left he]
      _ = _ := by rw [← neg_smul, smul_smul]
  rw [ht, hr] at hrel
  refine ⟨a⁻¹ * -b, ?_⟩
  calc
    v = (2 : ℝ)⁻¹ • ((2 : ℝ) • v) := by rw [smul_smul]; norm_num
    _ = _ := by rw [eq_sub_of_add_eq' hrel]

/-- The first complex coordinate holds the angle and coefficient.
The second complex coordinate supplies the two unused real directions. -/
private def badParameterMap (c : ℂ → E4) (p : E4) : E4 :=
  let z := (_root_.Circle.exp p.1.re : ℂ)
  (2 : ℝ)⁻¹ • (p.1.im • fderiv ℝ c z (Complex.I * z) - fderiv ℝ c z z)

private theorem badParameterMap_contDiff (c : ℂ → E4) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (badParameterMap c) := by
  have hr : ContDiff ℝ ∞ (fun p : E4 => p.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have hcast : ContDiff ℝ ∞ (fun p : E4 => (p.1.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hr
  have hz : ContDiff ℝ ∞ (fun p : E4 => (_root_.Circle.exp p.1.re : ℂ)) := by
    simp only [_root_.Circle.coe_exp]
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp (hcast.mul contDiff_const)
  have hd : ContDiff ℝ ∞ (fderiv ℝ c) :=
    hc.fderiv_right (by simp)
  have hL := hd.comp hz
  have ht : ContDiff ℝ ∞ (fun p : E4 => Complex.I * (_root_.Circle.exp p.1.re : ℂ)) :=
    contDiff_const.mul hz
  have hc : ContDiff ℝ ∞ (fun p : E4 => p.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have hscale : ContDiff ℝ ∞ (fun _ : E4 => (2 : ℝ)⁻¹) := contDiff_const
  exact hscale.smul ((hc.smul (hL.clm_apply ht)).sub (hL.clm_apply hz))

private theorem badParameterMap_fderiv_dummy (c : ℂ → E4) (hc : ContDiff ℝ ∞ c) (p : E4) (w : ℂ) :
    fderiv ℝ (badParameterMap c) p (0, w) = 0 := by
  let g : ℂ → E4 := fun u => badParameterMap c (u, 0)
  have hi : Differentiable ℝ (fun u : ℂ => (u, (0 : ℂ))) :=
    differentiable_id.prodMk (differentiable_const 0)
  have hg : Differentiable ℝ g := ((badParameterMap_contDiff c hc).differentiable (by simp)).comp hi
  have he : badParameterMap c = g ∘ Prod.fst := rfl
  rw [he, fderiv_comp p (hg p.1) differentiableAt_fst,
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fderiv]
  simp

private theorem badParameterMap_det (c : ℂ → E4) (hc : ContDiff ℝ ∞ c) (p : E4) :
    (fderiv ℝ (badParameterMap c) p).det = 0 := by
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hker
  have h01 := LinearMap.ker_eq_bot'.mp hker (0, 1) (badParameterMap_fderiv_dummy c hc p 1)
  simpa using congrArg Prod.snd h01

private theorem exists_small_outside_bad_range (c : ℂ → E4) (hc : ContDiff ℝ ∞ c)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : E4, ‖v‖ < ρ ∧ v ∉ range (badParameterMap c) := by
  let μ : Measure E4 := (Module.finBasis ℝ E4).addHaar
  have hnull : μ (range (badParameterMap c)) = 0 := by
    rw [← image_univ]
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun p _ => ((badParameterMap_contDiff c hc).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
    exact fun p _ => badParameterMap_det c hc p
  by_contra hn
  push Not at hn
  have hsub : ball (0 : E4) ρ ⊆ range (badParameterMap c) :=
    fun x hx => hn x (mem_ball_zero_iff.mp hx)
  have hz : μ (ball (0 : E4) ρ) = 0 :=
    le_antisymm ((measure_mono hsub).trans hnull.le) bot_le
  exact (ne_of_gt (isOpen_ball.measure_pos μ ⟨0, mem_ball_self hρ⟩)) hz

private theorem injective_on_circle_of_good (c : ℂ → E4) (hc : ContDiff ℝ ∞ c) (v : E4)
    (hv : v ∉ range (badParameterMap c)) (z : ℂ) (hz : ‖z‖ = 1)
    (htan : fderiv ℝ c z (Complex.I*z) ≠ 0) :
    Injective (fderiv ℝ (uncutMove c v) z) := by
  by_contra hbad
  obtain ⟨coefficient, he⟩ := exists_bad_radial_coefficient c hc v z hz htan hbad
  let q : _root_.Circle := ⟨z, by
    change z ∈ sphere (0 : ℂ) 1
    exact mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t, ht⟩ := _root_.Circle.exp_surjective q
  have ht' : (_root_.Circle.exp t : ℂ) = z := congrArg Subtype.val ht
  apply hv
  refine ⟨(⟨t, coefficient⟩, 0), ?_⟩
  simpa only [badParameterMap, ht'] using he.symm



/-- Every sufficiently small ball contains a parameter good on the chosen
rim subset. Only tangential nonvanishing on that subset is required. -/
theorem exists_small_rim_parameter (c : ℂ → E4) (hc : ContDiff ℝ ∞ c) (ρ : ℂ → ℝ)
    {K : Set ℂ} (hK : K ⊆ sphere (0 : ℂ) 1)
    (hone : ∀ z ∈ K, ρ =ᶠ[𝓝 z] (fun _ => 1))
    (htan : ∀ z ∈ K, fderiv ℝ c z (Complex.I*z) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E4, ‖v‖ < ε ∧ ∀ z ∈ K, Injective (fderiv ℝ (rimMove c ρ v) z) := by
  obtain ⟨v,hv,hgood⟩ := exists_small_outside_bad_range c hc hε
  refine ⟨v,hv,?_⟩
  intro z hz
  have heq : rimMove c ρ v =ᶠ[𝓝 z] uncutMove c v := by
    filter_upwards [hone z hz] with w hw
    simp only [uncutMove, rimMove, rimWeight, hw]
  rw [heq.fderiv_eq]
  exact injective_on_circle_of_good c hc v hgood z
    (mem_sphere_zero_iff_norm.mp (hK hz)) (htan z hz)

/-- A based parametrization of the unit circle through its given point. -/
def rimCurve (z : ℂ) (t : ℝ) : ℂ := z * (_root_.Circle.exp t : ℂ)

@[simp] theorem rimCurve_zero (z : ℂ) : rimCurve z 0 = z := by simp [rimCurve]

theorem rimCurve_mem {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (t : ℝ) :
    rimCurve z t ∈ sphere (0 : ℂ) 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  rw [rimCurve, norm_mul, mem_sphere_zero_iff_norm.mp hz]
  have h : ‖(_root_.Circle.exp t : ℂ)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (_root_.Circle.exp t).property
  rw [h, one_mul]

theorem rimCurve_deriv (z : ℂ) : HasDerivAt (rimCurve z) (Complex.I*z) 0 := by
  let a : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ Complex.I
  have h := ((Complex.hasDerivAt_exp (a 0)).hasFDerivAt.restrictScalars ℝ).comp 0
    (a.hasFDerivAt (x := 0))
  have h' : HasDerivAt (Complex.exp ∘ a) Complex.I 0 := by
    simpa [a, ContinuousLinearMap.toSpanSingleton_apply] using h.hasDerivAt
  have hfun : (fun t : ℝ => z * Complex.exp (a t)) = rimCurve z := by
    funext t
    simp [rimCurve, _root_.Circle.coe_exp, a, ContinuousLinearMap.toSpanSingleton_apply,
      Complex.real_smul, mul_comm]
  have h'' : HasDerivAt (fun t : ℝ => z * Complex.exp (a t)) (z*Complex.I) 0 := h'.const_mul z
  rwa [hfun, mul_comm z Complex.I] at h''

theorem tangent_deriv_eq {c d : ℂ → E4} {z : ℂ}
    (hc : DifferentiableAt ℝ c z) (hd : DifferentiableAt ℝ d z)
    (heq : c ∘ rimCurve z =ᶠ[𝓝 (0 : ℝ)] d ∘ rimCurve z) :
    fderiv ℝ c z (Complex.I*z) = fderiv ℝ d z (Complex.I*z) := by
  have hc' : HasFDerivAt c (fderiv ℝ c z) (rimCurve z 0) :=
    (rimCurve_zero z).symm ▸ hc.hasFDerivAt
  have hd' : HasFDerivAt d (fderiv ℝ d z) (rimCurve z 0) :=
    (rimCurve_zero z).symm ▸ hd.hasFDerivAt
  exact (hc'.comp_hasDerivAt 0 (rimCurve_deriv z)).deriv.symm.trans
    (heq.deriv_eq.trans (hd'.comp_hasDerivAt 0 (rimCurve_deriv z)).deriv)

end Poincare4D.B2S.ManifoldRank
