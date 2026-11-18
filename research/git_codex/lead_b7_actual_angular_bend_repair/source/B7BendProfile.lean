import B7RetainedActual

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped ContDiff
namespace Poincare4D.B7AngularRepair

def hinge (ε x : ℝ) : ℝ := x * Real.smoothTransition ((2*x - ε) / ε)

theorem hinge_smooth (ε : ℝ) : ContDiff ℝ ∞ (hinge ε) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _))

theorem hinge_left_margin {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ ε/2) : hinge ε x = 0 := by
  rw [hinge,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),mul_zero]

theorem hinge_left {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ 0) : hinge ε x = 0 :=
  hinge_left_margin hε (hx.trans (by positivity))

theorem hinge_right {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : hinge ε x = x := by
  rw [hinge,Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith)),mul_one]

theorem hinge_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ hinge ε x := by
  by_cases h : x ≤ 0
  · rw [hinge_left hε h]
  · exact mul_nonneg (le_of_not_ge h) (Real.smoothTransition.nonneg _)

theorem hinge_monotone {ε : ℝ} (hε : 0 < ε) : Monotone (hinge ε) := by
  intro x y hxy
  by_cases h : x ≤ 0
  · rw [hinge_left hε h]
    exact hinge_nonneg hε y
  · exact mul_le_mul hxy (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le))
      (Real.smoothTransition.nonneg _) ((le_of_not_ge h).trans hxy)

def linearTime (lam t : ℝ) : ℝ := 1 - t + t * lam

def coefficient (δ R L : ℝ) : ℝ := (1 - L) * R / (R - δ)

def radius (δ R ε lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  let L := linearTime lam p.1
  L * p.2 + coefficient δ R L * hinge ε (p.2 - δ)

theorem time_bounds {lam t : ℝ} (hlam : 0 < lam) (hle : lam ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < linearTime lam t ∧ linearTime lam t ≤ 1 := by
  have he : linearTime lam t = lam + (1 - lam) * (1 - t) := by unfold linearTime; ring
  rw [he]
  have hnon : 0 ≤ 1-lam := sub_nonneg.mpr hle
  have htime : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have ht' : 1-t ≤ 1 := by linarith [ht.1]
  exact ⟨add_pos_of_pos_of_nonneg hlam (mul_nonneg hnon htime), by
    linarith [mul_le_mul_of_nonneg_left ht' hnon]⟩

theorem coefficient_nonneg {δ R L : ℝ} (hδ : 0 < δ) (hR : δ < R) (hL : L ≤ 1) :
    0 ≤ coefficient δ R L :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hL) (hδ.trans hR).le) (sub_pos.mpr hR).le

theorem radius_smooth (δ R ε lam : ℝ) : ContDiff ℝ ∞ (radius δ R ε lam) := by
  have hL : ContDiff ℝ ∞ (fun p : ℝ × ℝ => linearTime lam p.1) :=
    (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)
  exact (hL.mul contDiff_snd).add ((((contDiff_const.sub hL).mul contDiff_const).div_const (R - δ)).mul
    ((hinge_smooth ε).comp (contDiff_snd.sub contDiff_const)))

theorem radius_left {δ R ε lam t r : ℝ} (hε : 0 < ε) (hr : r ≤ δ) :
    radius δ R ε lam (t,r) = linearTime lam t * r := by
  simp only [radius,hinge_left hε (sub_nonpos.mpr hr),mul_zero,add_zero]

theorem radius_left_margin {δ R ε lam t r : ℝ} (hε : 0 < ε) (hr : r ≤ δ + ε/2) :
    radius δ R ε lam (t,r) = linearTime lam t * r := by
  simp only [radius,hinge_left_margin hε (by linarith : r - δ ≤ ε/2),mul_zero,add_zero]

theorem radius_zero_time (δ R ε lam r : ℝ) : radius δ R ε lam (0,r) = r := by
  simp [radius,linearTime,coefficient]

theorem radius_right {δ R ε lam t r : ℝ} (hε : 0 < ε) (hr : δ + ε ≤ r) :
    radius δ R ε lam (t,r) = B7Parent.radialRadius δ R (linearTime lam t) r := by
  rw [radius, hinge_right hε (by linarith : ε ≤ r - δ), B7Parent.radialRadius,
    max_eq_right (by linarith : 0 ≤ r - δ)]
  rfl

theorem radius_deriv_pos {δ R ε lam t : ℝ} (hδ : 0 < δ) (hR : δ < R) (hε : 0 < ε)
    (hlam : 0 < lam) (hle : lam ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    0 < deriv (fun x => radius δ R ε lam (t,x)) r := by
  let L := linearTime lam t
  have hL := time_bounds hlam hle ht
  let f := fun x => hinge ε (x - δ)
  have hs : ContDiff ℝ ∞ f := (hinge_smooth ε).comp (contDiff_id.sub contDiff_const)
  have hm : Monotone f := (hinge_monotone hε).comp (fun _ _ h => sub_le_sub_right h δ)
  have hf : 0 ≤ deriv f r := hm.deriv_nonneg
  have hd := (hasDerivAt_id r).const_mul L |>.add
    (((hs.differentiable (by simp) r).hasDerivAt).const_mul (coefficient δ R L))
  exact hd.deriv.symm ▸ add_pos_of_pos_of_nonneg (mul_pos hL.1 zero_lt_one)
    (mul_nonneg (coefficient_nonneg hδ hR hL.2) hf)

theorem radius_strictMono {δ R ε lam t : ℝ} (hδ : 0 < δ) (hR : δ < R) (hε : 0 < ε)
    (hlam : 0 < lam) (hle : lam ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMono (fun x => radius δ R ε lam (t,x)) := by
  intro x y hxy
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (time_bounds hlam hle ht).1)
    (mul_le_mul_of_nonneg_left (hinge_monotone hε (sub_le_sub_right hxy.le _))
      (coefficient_nonneg hδ hR (time_bounds hlam hle ht).2))

/-- The old outer branch has only a fixed endpoint. Agreement with that
branch on a neighborhood of the endpoint precludes an identity collar. -/
theorem old_outer_lt {δ R L r : ℝ} (hδ : 0 < δ) (hR : δ < R) (hL : L < 1)
    (hr : δ ≤ r) (hrR : r < R) : B7Parent.radialRadius δ R L r < r := by
  have he : r - B7Parent.radialRadius δ R L r =
      ((1 - L) * δ / (R - δ)) * (R - r) := by
    rw [B7Parent.radialRadius,max_eq_right (sub_nonneg.mpr hr)]
    change r - (L*r + ((1-L)*R/(R-δ))*(r-δ)) = ((1-L)*δ/(R-δ))*(R-r)
    field_simp [sub_ne_zero.mpr hR.ne']
    ring
  have hp : 0 < ((1 - L) * δ / (R - δ)) * (R - r) := by positivity
  linarith

theorem no_identity_collar {δ R ε L : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hcut : δ + ε < R) (hL : L < 1) (f : ℝ → ℝ)
    (agree : ∀ r ∈ Icc (δ + ε) R, f r = B7Parent.radialRadius δ R L r) :
    ¬ ∃ b < R, ∀ r ∈ Icc b R, f r = r := by
  rintro ⟨b,hb,hfix⟩
  obtain ⟨r,hr,hro⟩ := exists_between (max_lt hcut hb)
  exact (old_outer_lt hδ (by linarith) hL (by linarith [le_max_left (δ+ε) b]) hro).ne
    ((agree r ⟨(le_max_left _ _).trans hr.le,hro.le⟩).symm.trans
      (hfix r ⟨(le_max_right _ _).trans hr.le,hro.le⟩))

end Poincare4D.B7AngularRepair
