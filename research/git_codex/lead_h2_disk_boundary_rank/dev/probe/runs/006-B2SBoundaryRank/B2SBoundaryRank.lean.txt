import B2SDiskReparam
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
set_option autoImplicit false

open Set Metric MeasureTheory Function
open scoped ContDiff Manifold

namespace Poincare4D.B2S

/-- The quadratic perturbation vanishes on the entire unit circle. -/
def boundaryRankPerturbation (D : DiskInput E4) (v : E4) (z : ℂ) : E4 :=
  D.F z + (Complex.normSq z - 1) • v

private theorem perturbation_contDiff (D : DiskInput E4) (v : E4) :
    ContDiff ℝ ∞ (boundaryRankPerturbation D v) := by
  have hF := D.smooth.contDiff
  have hsq : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    exact (hr.mul hr).add (hi.mul hi)
  exact hF.add ((hsq.sub contDiff_const).smul contDiff_const)

private theorem perturbation_fderiv (D : DiskInput E4) (v : E4) (z w : ℂ) :
    fderiv ℝ (boundaryRankPerturbation D v) z w =
      fderiv ℝ D.F z w + (2 * (star z * w).re) • v := by
  have hF := (D.smooth.contDiff.differentiable (by simp) z).hasFDerivAt
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have hd := (hr.mul hr).add (hi.mul hi)
  have h := hF.add ((hd.sub_const (1 : ℝ)).smul_const v)
  change HasFDerivAt (boundaryRankPerturbation D v) _ z at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  congr 2
  ring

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

private theorem tangent_re_zero (z : ℂ) (hz : ‖z‖ = 1) :
    (star z * (Complex.I * z)).re = 0 := by
  have he : star z * (Complex.I * z) = (star z * z) * Complex.I := by ring
  rw [he, Complex.star_def, Complex.conj_mul', hz]
  norm_num

private theorem radial_re_one (z : ℂ) (hz : ‖z‖ = 1) : (star z * z).re = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz]
  norm_num

private theorem exists_bad_radial_coefficient (D : DiskInput E4) (v : E4)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hbad : ¬ Injective (fderiv ℝ (boundaryRankPerturbation D v) z)) :
    ∃ coefficient : ℝ, v = (2 : ℝ)⁻¹ •
      (coefficient • fderiv ℝ D.F z (Complex.I * z) - fderiv ℝ D.F z z) := by
  let L := fderiv ℝ (boundaryRankPerturbation D v) z
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have ht : L (Complex.I * z) = fderiv ℝ D.F z (Complex.I * z) := by
    dsimp only [L]
    rw [perturbation_fderiv, tangent_re_zero z hz, mul_zero, zero_smul, add_zero]
  have ht0 : L (Complex.I * z) ≠ 0 := by
    rw [ht]
    intro h
    apply mul_ne_zero Complex.I_ne_zero hz0
    exact D.boundary_immersion z hz (Complex.I * z) (tangent_re_zero z hz)
      (by
        rw [mfderiv_eq_fderiv]
        exact h)
  have hr : L z = fderiv ℝ D.F z z + (2 : ℝ) • v := by
    dsimp only [L]
    rw [perturbation_fderiv, radial_re_one z hz, mul_one]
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
private def badParameterMap (D : DiskInput E4) (p : E4) : E4 :=
  let z := (_root_.Circle.exp p.1.re : ℂ)
  (2 : ℝ)⁻¹ • (p.1.im • fderiv ℝ D.F z (Complex.I * z) - fderiv ℝ D.F z z)

private theorem badParameterMap_contDiff (D : DiskInput E4) :
    ContDiff ℝ ∞ (badParameterMap D) := by
  have hr : ContDiff ℝ ∞ (fun p : E4 => p.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have hcast : ContDiff ℝ ∞ (fun p : E4 => (p.1.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hr
  have hz : ContDiff ℝ ∞ (fun p : E4 => (_root_.Circle.exp p.1.re : ℂ)) := by
    simp only [_root_.Circle.coe_exp]
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp (hcast.mul contDiff_const)
  have hd : ContDiff ℝ ∞ (fderiv ℝ D.F) :=
    D.smooth.contDiff.fderiv_right (by simp)
  have hL := hd.comp hz
  have ht : ContDiff ℝ ∞ (fun p : E4 => Complex.I * (_root_.Circle.exp p.1.re : ℂ)) :=
    contDiff_const.mul hz
  have hc : ContDiff ℝ ∞ (fun p : E4 => p.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have hscale : ContDiff ℝ ∞ (fun _ : E4 => (2 : ℝ)⁻¹) := contDiff_const
  exact hscale.smul ((hc.smul (hL.clm_apply ht)).sub (hL.clm_apply hz))

private theorem badParameterMap_fderiv_dummy (D : DiskInput E4) (p : E4) (w : ℂ) :
    fderiv ℝ (badParameterMap D) p (0, w) = 0 := by
  let g : ℂ → E4 := fun u => badParameterMap D (u, 0)
  have hi : Differentiable ℝ (fun u : ℂ => (u, (0 : ℂ))) :=
    differentiable_id.prodMk (differentiable_const 0)
  have hg : Differentiable ℝ g := ((badParameterMap_contDiff D).differentiable (by simp)).comp hi
  have he : badParameterMap D = g ∘ Prod.fst := rfl
  rw [he, fderiv_comp p (hg p.1) differentiableAt_fst,
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fderiv]
  simp

private theorem badParameterMap_det (D : DiskInput E4) (p : E4) :
    (fderiv ℝ (badParameterMap D) p).det = 0 := by
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hker
  have h01 := LinearMap.ker_eq_bot'.mp hker (0, 1) (badParameterMap_fderiv_dummy D p 1)
  simpa using congrArg Prod.snd h01

private theorem exists_small_outside_bad_range (D : DiskInput E4)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : E4, ‖v‖ < ρ ∧ v ∉ range (badParameterMap D) := by
  let μ : Measure E4 := (Module.finBasis ℝ E4).addHaar
  have hnull : μ (range (badParameterMap D)) = 0 := by
    rw [← image_univ]
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun p _ => ((badParameterMap_contDiff D).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
    exact fun p _ => badParameterMap_det D p
  by_contra hn
  push Not at hn
  have hsub : ball (0 : E4) ρ ⊆ range (badParameterMap D) :=
    fun x hx => hn x (mem_ball_zero_iff.mp hx)
  have hz : μ (ball (0 : E4) ρ) = 0 :=
    le_antisymm ((measure_mono hsub).trans hnull.le) bot_le
  exact (ne_of_gt (isOpen_ball.measure_pos μ ⟨0, mem_ball_self hρ⟩)) hz

private theorem injective_on_circle_of_good (D : DiskInput E4) (v : E4)
    (hv : v ∉ range (badParameterMap D)) (z : ℂ) (hz : ‖z‖ = 1) :
    Injective (fderiv ℝ (boundaryRankPerturbation D v) z) := by
  by_contra hbad
  obtain ⟨coefficient, he⟩ := exists_bad_radial_coefficient D v z hz hbad
  let q : _root_.Circle := ⟨z, by
    change z ∈ sphere (0 : ℂ) 1
    exact mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t, ht⟩ := _root_.Circle.exp_surjective q
  have ht' : (_root_.Circle.exp t : ℂ) = z := congrArg Subtype.val ht
  apply hv
  refine ⟨(⟨t, coefficient⟩, 0), ?_⟩
  simpa only [badParameterMap, ht'] using he.symm


/-- Compactness gives a positive minimum on the unit sphere of the source.
An operator-norm perturbation smaller than that minimum still has trivial kernel. -/
private theorem isOpen_injective_derivative :
    IsOpen {L : ℂ →L[ℝ] E4 | Injective L} := by
  apply Metric.isOpen_iff.mpr
  intro L hL
  have hone : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    ⟨1, hone⟩ L.continuous.norm.continuousOn
  have hu0 : u ≠ 0 := by
    intro he
    simp [he] at hu
  have hLu : 0 < ‖L u‖ := norm_pos_iff.mpr (fun he => hu0 (hL (he.trans (map_zero L).symm)))
  refine ⟨‖L u‖, hLu, ?_⟩
  intro K hK
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  change K w = 0 at hw
  by_contra hw0
  let q : ℂ := ‖w‖⁻¹ • w
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hqnorm : ‖q‖ = 1 := by
    dsimp only [q]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le),
      inv_mul_cancel₀ hwpos.ne']
  have hq : q ∈ sphere (0 : ℂ) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hqnorm
  have hKq : K q = 0 := by simp only [q, map_smul, hw, smul_zero]
  have hgap : ‖K - L‖ < ‖L u‖ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hK
  have hbound : ‖L q‖ ≤ ‖K - L‖ := by
    simpa only [sub_apply, hKq, zero_sub, norm_neg, hqnorm, mul_one]
      using (K - L).le_opNorm q
  have hlow : ‖L u‖ ≤ ‖L q‖ := hmin hq
  exact (not_lt_of_ge (hlow.trans hbound)) hgap

private theorem displacement_le (D : DiskInput E4) (v : E4)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    dist (boundaryRankPerturbation D v z) (D.F z) ≤ ‖v‖ := by
  have hnorm : ‖z‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hs : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hcoeff : |Complex.normSq z - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Complex.normSq_nonneg z], by linarith⟩
  rw [dist_eq_norm, boundaryRankPerturbation, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)

/-- Relative Euclidean boundary preparation for the normal filling. The map is
smooth on the full plane and the open neighborhood includes the entire circle. -/
theorem exists_euclidean_boundary_rank_disk (D : DiskInput E4) (ε : ℝ) (hε : 0 < ε) :
    ∃ (v : E4) (G : ℂ → E4) (U : Set ℂ),
      ‖v‖ < ε ∧
      (∀ z, G z = D.F z + (Complex.normSq z - 1) • v) ∧
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ G ∧
      (∀ z : Circle, G z.val = D.F z.val) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, dist (G z) (D.F z) < ε) ∧
      G '' closedBall (0 : ℂ) 1 ⊆ D.V ∧
      IsOpen U ∧ sphere (0 : ℂ) 1 ⊆ U ∧
      (∀ z ∈ U, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) G z)) ∧
      G '' U ⊆ D.V \ D.A := by
  have hcompact := (isCompact_closedBall (0 : ℂ) 1).image D.smooth.continuous
  obtain ⟨δ, hδ, hmargin⟩ := hcompact.exists_thickening_subset_open D.open_V D.track_in
  obtain ⟨v, hv, hgood⟩ := exists_small_outside_bad_range D (lt_min hε hδ)
  let G := boundaryRankPerturbation D v
  have hsmooth : ContDiff ℝ ∞ G := perturbation_contDiff D v
  have hboundary (z : Circle) : G z.val = D.F z.val := by
    have hz : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    simp [G, boundaryRankPerturbation, Complex.normSq_eq_norm_sq, hz]
  have htrack : G '' closedBall (0 : ℂ) 1 ⊆ D.V := by
    rintro _ ⟨z, hz, rfl⟩
    apply hmargin
    exact mem_thickening_iff.mpr
      ⟨D.F z, mem_image_of_mem D.F hz,
        (displacement_le D v hz).trans_lt (hv.trans_le (min_le_right _ _))⟩
  let U := (fderiv ℝ G) ⁻¹' {L : ℂ →L[ℝ] E4 | Injective L} ∩ G ⁻¹' (D.V \ D.A)
  have hU : IsOpen U :=
    ((hsmooth.continuous_fderiv (by simp)).isOpen_preimage _ isOpen_injective_derivative).inter
      (hsmooth.continuous.isOpen_preimage _ (D.open_V.sdiff D.closed))
  have hcircle : sphere (0 : ℂ) 1 ⊆ U := by
    intro z hz
    have hznorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have he := hboundary ⟨z, hz⟩
    refine ⟨injective_on_circle_of_good D v hgood z hznorm, ?_⟩
    change G z ∈ D.V \ D.A
    rw [he]
    exact ⟨D.track_in (mem_image_of_mem D.F (sphere_subset_closedBall hz)),
      (Set.disjoint_left.mp D.boundary_avoids) (mem_image_of_mem D.F hz)⟩
  refine ⟨v, G, U, hv.trans_le (min_le_left _ _), fun _ => rfl, hsmooth.contMDiff,
    hboundary, fun z hz => (displacement_le D v hz).trans_lt (hv.trans_le (min_le_left _ _)),
    htrack, hU, hcircle, ?_, ?_⟩
  · intro z hz
    rw [mfderiv_eq_fderiv]
    exact hz.1
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2

end Poincare4D.B2S
