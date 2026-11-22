import B7BendActual

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.B7OuterCollar

open B7AngularRepair (linearTime hinge hinge_smooth hinge_left_margin hinge_right hinge_monotone)

def defect (δ R lam t : ℝ) : ℝ := (1 - linearTime lam t) * δ / (R - δ)

def outerRadius (δ R e lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 - defect δ R lam p.1 * hinge e (R - p.2)

def radius (δ R ε e lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  B7AngularRepair.radius δ R ε lam p +
    defect δ R lam p.1 * ((R - p.2) - hinge e (R - p.2))

theorem defect_nonneg {δ R lam t : ℝ} (hδ : 0 < δ) (hR : δ < R)
    (hl : 0 < lam) (hl' : lam ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ defect δ R lam t :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (B7AngularRepair.time_bounds hl hl' ht).2)
    hδ.le) (sub_pos.mpr hR).le

theorem linearTime_smooth (lam : ℝ) : ContDiff ℝ ∞ (linearTime lam) :=
  (contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const)

theorem defect_smooth (δ R lam : ℝ) : ContDiff ℝ ∞ (defect δ R lam) :=
  (((contDiff_const.sub (linearTime_smooth lam)).mul contDiff_const).div_const (R - δ))

theorem radius_smooth (δ R ε e lam : ℝ) : ContDiff ℝ ∞ (radius δ R ε e lam) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => R - p.2) := contDiff_const.sub contDiff_snd
  exact (B7AngularRepair.radius_smooth δ R ε lam).add
    (((defect_smooth δ R lam).comp contDiff_fst).mul (h.sub ((hinge_smooth e).comp h)))

theorem radius_agrees {δ R ε e lam t r : ℝ} (he : 0 < e) (hr : r ≤ R - e) :
    radius δ R ε e lam (t,r) = B7AngularRepair.radius δ R ε lam (t,r) := by
  unfold radius
  rw [hinge_right he (by linarith : e ≤ R-r)]
  simp

theorem old_outer_formula {δ R ε lam t r : ℝ} (hR : δ < R) (hε : 0 < ε) (hr : δ + ε ≤ r) :
    B7AngularRepair.radius δ R ε lam (t,r) = r - defect δ R lam t * (R-r) := by
  rw [B7AngularRepair.radius_right hε hr, B7Parent.radialRadius, max_eq_right (by linarith : 0 ≤ r-δ)]
  change linearTime lam t * r + B7AngularRepair.coefficient δ R (linearTime lam t) * (r-δ) = _
  unfold B7AngularRepair.coefficient defect
  field_simp [sub_ne_zero.mpr hR.ne']
  ring

theorem radius_outer {δ R ε e lam t r : ℝ} (hR : δ < R) (hε : 0 < ε) (hr : δ + ε ≤ r) :
    radius δ R ε e lam (t,r) = outerRadius δ R e lam (t,r) := by
  unfold radius outerRadius
  rw [old_outer_formula hR hε hr]
  ring

theorem radius_identity {δ R ε e lam t r : ℝ} (hR : δ < R) (hε : 0 < ε) (he : 0 < e)
    (hsep : δ + ε ≤ R - e) (hr : R - e/2 ≤ r) :
    radius δ R ε e lam (t,r) = r := by
  rw [radius_outer hR hε (by linarith : δ + ε ≤ r)]
  simp only [outerRadius,hinge_left_margin he (show R-r ≤ e/2 by linarith),mul_zero,sub_zero]

theorem radius_zero_time (δ R ε e lam r : ℝ) : radius δ R ε e lam (0,r) = r := by
  rw [radius, B7AngularRepair.radius_zero_time]
  simp [defect,linearTime]

/-- In the outer branch the derivative is (1+d H'(R-r)), hence at least one. -/
theorem outer_deriv_lower {δ R e lam t : ℝ} (he : 0 < e) (hd : 0 ≤ defect δ R lam t) (r : ℝ) :
    1 ≤ deriv (fun x => outerRadius δ R e lam (t,x)) r := by
  let f := fun x => hinge e (R-x)
  have hs : ContDiff ℝ ∞ f := (hinge_smooth e).comp (contDiff_const.sub contDiff_id)
  have hm : Antitone f := fun _ _ h => hinge_monotone he (sub_le_sub_left h R)
  have hf : deriv f r ≤ 0 := hm.deriv_nonpos
  have hD := (hasDerivAt_id r).sub (((hs.differentiable (by simp) r).hasDerivAt).const_mul (defect δ R lam t))
  have h : deriv (fun x => outerRadius δ R e lam (t,x)) r =
      1 - defect δ R lam t * deriv f r := hD.deriv
  rw [h]
  linarith [mul_nonpos_of_nonneg_of_nonpos hd hf]

theorem radius_deriv_pos {δ R ε e lam t : ℝ} (hδ : 0 < δ) (hR : δ < R)
    (hε : 0 < ε) (he : 0 < e) (hsep : δ + ε < R - e)
    (hl : 0 < lam) (hl' : lam ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    0 < deriv (fun x => radius δ R ε e lam (t,x)) r := by
  by_cases hr : r < R - e
  · have eq : (fun x => radius δ R ε e lam (t,x)) =ᶠ[𝓝 r]
        (fun x => B7AngularRepair.radius δ R ε lam (t,x)) := by
      filter_upwards [Iio_mem_nhds hr] with x hx
      exact radius_agrees he (le_of_lt hx)
    rw [eq.deriv_eq]
    exact B7AngularRepair.radius_deriv_pos hδ hR hε hl hl' ht r
  · have hr' := hsep.trans_le (le_of_not_gt hr)
    have eq : (fun x => radius δ R ε e lam (t,x)) =ᶠ[𝓝 r]
        (fun x => outerRadius δ R e lam (t,x)) := by
      filter_upwards [Ioi_mem_nhds hr'] with x hx
      exact radius_outer hR hε (le_of_lt hx)
    rw [eq.deriv_eq]
    exact zero_lt_one.trans_le (outer_deriv_lower he (defect_nonneg hδ hR hl hl' ht) r)

theorem radius_strictMono {δ R ε e lam t : ℝ} (hδ : 0 < δ) (hR : δ < R)
    (hε : 0 < ε) (he : 0 < e) (hsep : δ + ε < R - e)
    (hl : 0 < lam) (hl' : lam ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMono (fun x => radius δ R ε e lam (t,x)) :=
  strictMono_of_deriv_pos (radius_deriv_pos hδ hR hε he hsep hl hl' ht)

end Poincare4D.B7OuterCollar
