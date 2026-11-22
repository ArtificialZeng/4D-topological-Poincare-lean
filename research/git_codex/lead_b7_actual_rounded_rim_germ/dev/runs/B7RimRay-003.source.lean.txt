import B7RimMarking

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Function
open scoped Manifold ContDiff
namespace Poincare4D.B7RimGerm
open FiniteBranchingPlumbingTower (LevelTree)
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open SmoothStageLead SSRimCharts

theorem roundedNormal_on_seam_ray {δ : ℝ} {q : Ambient} (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ δ) :
    SSLeafPow.pow23 (forwardNormal δ q) =
      polar ((δ - ‖q.2‖) ^ (2/3 : ℝ)) (-(Real.pi / 6)) := by
  let d := (δ - ‖q.2‖) ^ (2/3 : ℝ)
  have hpair : (Circle.exp (Real.pi / 6) : ℂ) * (Circle.exp (-(Real.pi / 6)) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← Circle.exp_add]
    simp
  apply mul_left_cancel₀ (multiplier_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0))
  change Y 1 (SSLeafPow.pow23 (forwardNormal δ q)) = Y 1 (polar d (-(Real.pi / 6)))
  rw [seam_targetNormal δ 1 hσ hρ]
  simp only [one_mul]
  change -(d : ℂ) = _
  unfold Y multiplier polar
  rw [Complex.ofReal_one]
  calc
    _ = -(d : ℂ) * ((Circle.exp (Real.pi / 6) : ℂ) *
        (Circle.exp (-(Real.pi / 6)) : ℂ)) := by rw [hpair, mul_one]
    _ = _ := by ring

theorem actual_roundedNormal_on_seam_ray {S : LevelTree} {n : ℕ} {B : StageBase S n}
    {s : SeamIndex S n} (C : SeamCollar B s) (τ θ : ℝ) {q : Ambient}
    (hq : q ∈ rimSrc C τ θ) (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ s.delta) :
    normal (rimChart C τ θ (C.Γ q)).val =
      polar ((s.delta - ‖q.2‖) ^ (2/3 : ℝ)) (-(Real.pi / 6)) := by
  rw [roundedNormal_read C τ θ hq, roundedNormal_on_seam_ray hσ hρ]

def seamDirection : E4 :=
  !₂[(polar 1 (-(Real.pi / 6))).re,0,(polar 1 (-(Real.pi / 6))).im,0]

private theorem seamDirection_pos : 0 < seamDirection 0 := by
  change 0 < (polar 1 (-(Real.pi / 6))).re
  have hcos : 0 < Real.cos (-(Real.pi / 6)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  unfold polar
  rw [Complex.ofReal_one, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I]
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using hcos

def seamRay (τ θ t : ℝ) : E4 := rimCoordinates τ θ + t • seamDirection

/-- The power change of radial parameter is exact on the actual rounded chart. -/
theorem actual_seamRay_read {S : LevelTree} {n : ℕ} {B : StageBase S n}
    {s : SeamIndex S n} (C : SeamCollar B s) (τ θ t : ℝ) (ht : 0 ≤ t)
    (hst : t ^ (3/2 : ℝ) < C.ε) :
    let q := rimPoint (s.delta - t ^ (3/2 : ℝ)) τ θ
    q ∈ rimSrc C τ θ ∧ (rimChart C τ θ (C.Γ q)).val = seamRay τ θ t := by
  dsimp only
  let q := rimPoint (s.delta - t ^ (3/2 : ℝ)) τ θ
  have hp : 0 ≤ t ^ (3/2 : ℝ) := Real.rpow_nonneg ht _
  have hr : 0 < s.delta - t ^ (3/2 : ℝ) := by linarith [C.ε_lt]
  have hn : ‖q.2‖ = s.delta - t ^ (3/2 : ℝ) := norm_polar hr.le θ
  have hσ : q.1.im = 0 := Complex.ofReal_im τ
  have hρ : ‖q.2‖ ≤ s.delta := by rw [hn]; linarith
  have hq : q ∈ rimSrc C τ θ := by
    refine ⟨⟨⟨?_,?_,Or.inr hρ⟩,?_⟩,?_,?_⟩
    · rw [hσ, abs_zero]; exact C.ε_pos
    · rw [hn]; linarith [C.ε_pos]
    · simp [q, rimPoint, phaseWindow]
    · rw [hn]; linarith
    · change polar (s.delta - t ^ (3/2 : ℝ)) θ * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane
      rw [polar_rotate, sub_self]
      exact polar_mem_slitPlane hr (by simp [Real.pi_pos])
  refine ⟨hq,?_⟩
  have hnormal := roundedNormal_on_seam_ray hσ hρ
  rw [hn, show s.delta - (s.delta - t ^ (3/2 : ℝ)) = t ^ (3/2 : ℝ) by ring,
    ← Real.rpow_mul ht, show (3/2 : ℝ) * (2/3 : ℝ) = 1 by norm_num, Real.rpow_one] at hnormal
  have hphase : argNear θ q.2 = θ := polar_argNear hr (by simp [Real.pi_pos])
  rw [rimChart_apply_val C τ θ hq, hnormal, hphase]
  have hpolar : polar t (-(Real.pi / 6)) = (t : ℂ) * polar 1 (-(Real.pi / 6)) := by simp [polar]
  rw [hpolar]
  unfold seamRay rimCoordinates seamDirection
  ext i
  fin_cases i <;> simp [q, rimPoint, Complex.mul_re, Complex.mul_im, PiLp.add_apply, PiLp.smul_apply]

/-- A trace affine in the original radial distance. Its parameter in the
rounded chart is the linear ray parameter, so the variation has power 3/2. -/
def affineTrace (r k τ θ t : ℝ) : Ambient :=
  rimPoint r τ θ + t ^ (3/2 : ℝ) • ((0 : ℂ),polar (-k) θ)

theorem affineTrace_eq (r k τ θ t : ℝ) :
    affineTrace r k τ θ t = ((τ : ℂ),polar (r - k * t ^ (3/2 : ℝ)) θ) := by
  unfold affineTrace rimPoint polar
  apply Prod.ext
  · simp
  · change (r : ℂ) * (Circle.exp θ : ℂ) +
      t ^ (3/2 : ℝ) • (((-k : ℝ) : ℂ) * (Circle.exp θ : ℂ)) =
        ((r - k * t ^ (3/2 : ℝ) : ℝ) : ℂ) * (Circle.exp θ : ℂ)
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
    ring

/-- A smooth map with the unchanged affine original mark along the actual ray
kills its nonzero rounded tangent. -/
theorem affineTrace_derivative_obstruction {F : E4 → Ambient} {L : E4 →L[ℝ] Ambient}
    (r k τ θ : ℝ)
    (hF : HasFDerivWithinAt F L (range (𝓡∂ 4)) (rimCoordinates τ θ))
    (hTrace : F ∘ seamRay τ θ =ᶠ[𝓝[Ici (0 : ℝ)] (0 : ℝ)] affineTrace r k τ θ) :
    ¬ Injective L := by
  have hRay : HasDerivAt (seamRay τ θ) seamDirection 0 := by
    change HasDerivAt (fun t : ℝ => rimCoordinates τ θ + t • seamDirection) seamDirection 0
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const seamDirection).const_add (rimCoordinates τ θ)
  have hmaps : MapsTo (seamRay τ θ) (Ici (0 : ℝ)) (range (𝓡∂ 4)) := by
    intro t ht
    have hp : 0 ≤ seamRay τ θ t 0 := by
      change 0 ≤ (rimCoordinates τ θ + t • seamDirection) 0
      simpa [PiLp.add_apply, PiLp.smul_apply, rimCoordinates] using
        mul_nonneg (show 0 ≤ t from ht) seamDirection_pos.le
    exact ⟨⟨seamRay τ θ t,hp⟩, rfl⟩
  have hd := hF.comp_hasDerivWithinAt_of_eq 0 hRay.hasDerivWithinAt hmaps (by simp [seamRay])
  have hpow : HasDerivAt (fun t : ℝ => t ^ (3/2 : ℝ)) 0 0 := by
    have hh := Real.hasDerivAt_rpow_const (x := 0) (p := 3/2) (by norm_num)
    simpa [Real.zero_rpow (by norm_num : (3/2 : ℝ) - 1 ≠ 0)] using hh
  have hAffine : HasDerivAt (affineTrace r k τ θ) 0 0 := by
    change HasDerivAt (fun t : ℝ => rimPoint r τ θ + t ^ (3/2 : ℝ) • ((0 : ℂ),polar (-k) θ)) 0 0
    simpa only [zero_smul] using
      (hpow.smul_const ((0 : ℂ),polar (-k) θ)).const_add (rimPoint r τ θ)
  have hZero := hAffine.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hTrace self_mem_Ici
  have hkill : L seamDirection = 0 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ hd hZero
  intro hinj
  have hz : seamDirection = 0 := hinj (hkill.trans L.map_zero.symm)
  exact seamDirection_pos.ne' (by rw [hz]; rfl)

end Poincare4D.B7RimGerm
