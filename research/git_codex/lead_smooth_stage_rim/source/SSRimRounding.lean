import SSRimBase
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.SSRimRounding
open SmoothStageLead SSRimCharts SSRimCompat SSRimBase
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open GlobalSelfPlumbing (Ambient)
theorem upper_arg_lt_iff {z : ℂ} (hz : z ≠ 0) (hi : 0 ≤ z.im) :
    z.arg < 3 * Real.pi / 4 ↔ 0 < z.re + z.im := by
  let r : ℂ := Circle.exp (-(Real.pi / 4))
  have hr : r.arg = -(Real.pi / 4) :=
    Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hr0 : r ≠ 0 := by simp [r, Circle.coe_exp, Complex.exp_ne_zero]
  have ha : (z * r).arg = z.arg - Real.pi / 4 := by
    rw [(Complex.arg_mul_eq_add_arg_iff hz hr0).mpr ?_, hr]
    ring
    rw [hr]
    exact ⟨by linarith [Complex.arg_nonneg_iff.mpr hi, Real.pi_pos],
      by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
  have hre : (z * r).re = (z.re + z.im) * (Real.sqrt 2 / 2) := by
    change (z * (Circle.exp (-(Real.pi / 4)) : ℂ)).re = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
    simp [Complex.mul_re, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have him : (z * r).im = (z.im - z.re) * (Real.sqrt 2 / 2) := by
    change (z * (Circle.exp (-(Real.pi / 4)) : ℂ)).im = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
    simp [Complex.mul_im, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hs : 0 < Real.sqrt 2 / 2 := by positivity
  have hh := Complex.arg_lt_pi_div_two_iff (z := z * r)
  simp only [or_iff_left (mul_ne_zero hz hr0)] at hh
  rw [ha, hre, him] at hh
  constructor
  · intro h
    have h' : z.arg - Real.pi / 4 < Real.pi / 2 := by linarith
    rcases hh.mp h' with h0 | h0
    · exact pos_of_mul_pos_left h0 hs.le
    · have : z.im - z.re < 0 := neg_of_mul_neg_left h0 hs.le
      linarith
  · intro h
    have h' := hh.mpr (Or.inl (mul_pos h hs))
    linarith


theorem sector_strict_iff {z : ℂ} (hz : z ≠ 0) :
    |z.arg| < 3 * Real.pi / 4 ↔ 0 < z.re + |z.im| := by
  by_cases hi : 0 ≤ z.im
  · rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr hi), abs_of_nonneg hi]
    exact upper_arg_lt_iff hz hi
  · have hi' : z.im < 0 := lt_of_not_ge hi
    have hz' : star z ≠ 0 := by simpa using hz
    have hi'' : 0 ≤ (star z).im := by simpa using hi'.le
    have he : |(star z).arg| = |z.arg| := by
      rw [Complex.arg_of_im_nonneg_of_ne_zero hi'' hz', Complex.arg_of_im_neg hi']
      simp
    have ha : 0 ≤ (star z).arg := Complex.arg_nonneg_iff.mpr hi''
    rw [← he, abs_of_nonneg ha, abs_of_neg hi']
    simpa using upper_arg_lt_iff hz' hi''



theorem pow23_re_pos_iff {u : ℂ} (hu : u ∈ SSLeafPow.sector) :
    0 < (SSLeafPow.pow23 u).re ↔ 0 < u.re + |u.im| := by
  by_cases hz : u = 0
  · subst u; norm_num [SSLeafPow.pow23]
  have hw : SSLeafPow.pow23 u ≠ 0 := Complex.slitPlane_ne_zero (pow23_sector_slit hu hz)
  have he : |(SSLeafPow.pow23 u).arg| < Real.pi / 2 ↔ 0 < (SSLeafPow.pow23 u).re := by
    simpa only [or_iff_left hw] using (Complex.abs_arg_lt_pi_div_two_iff (z := SSLeafPow.pow23 u))
  have ha : |(SSLeafPow.pow23 u).arg| = |u.arg| * (2 / 3) := by
    rw [SSLeafPow.arg_pow23 hu, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  rw [← he, ha]
  constructor
  · intro h
    apply (sector_strict_iff hz).mp
    linarith
  · intro h
    have hh := (sector_strict_iff hz).mpr h
    linarith

variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

theorem normal_height_pos (C : SeamCollar B s) {q : Ambient} (hq : q ∈ seamModel s.delta C.ε) :
    0 < (SSLeafPow.pow23 (forwardNormal s.delta q)).re ↔ q.1.im < 0 ∨ ‖q.2‖ < s.delta := by
  rw [pow23_re_pos_iff (forwardNormal_mem_sector C hq)]
  unfold forwardNormal
  rw [rotateNormal_re, rotateNormal_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, mul_one, zero_add]
  have hs : 0 < Real.sqrt 2 / 2 := by positivity
  rw [abs_mul, abs_of_pos hs]
  rw [show -(‖q.2‖ - s.delta + q.1.im) * (Real.sqrt 2 / 2) +
      |‖q.2‖ - s.delta - q.1.im| * (Real.sqrt 2 / 2) =
      (-(‖q.2‖ - s.delta + q.1.im) + |‖q.2‖ - s.delta - q.1.im|) * (Real.sqrt 2 / 2) by ring,
    mul_pos_iff_of_pos_right hs]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hh : |‖q.2‖ - s.delta - q.1.im| ≤ ‖q.2‖ - s.delta + q.1.im :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rintro (h | h)
    · linarith [le_abs_self (‖q.2‖ - s.delta - q.1.im)]
    · linarith [neg_le_abs (‖q.2‖ - s.delta - q.1.im)]

theorem model_boundary_iff (C : SeamCollar B s) {q : Ambient} (hq : q ∈ seamModel s.delta C.ε) :
    q ∈ seamModelBoundary s.delta ↔ ¬ (q.1.im < 0 ∨ ‖q.2‖ < s.delta) := by
  constructor
  · rintro (h | h) <;> rintro (hh | hh) <;> linarith [h.1, h.2]
  · intro hn
    push Not at hn
    rcases hq.2.2 with hi | hr
    · exact Or.inl ⟨by linarith [hn.1], hn.2⟩
    · exact Or.inr ⟨hn.1, by linarith [hn.2]⟩

theorem rim_height (C : SeamCollar B s) (τ θ : ℝ) {q : Ambient} (hq : q ∈ rimSrc C τ θ) :
    q ∈ seamModelBoundary s.delta ↔ (rimChart C τ θ (C.Γ q)).val 0 = 0 := by
  rw [rimChart_apply_val C τ θ hq]
  change q ∈ seamModelBoundary s.delta ↔ (SSLeafPow.pow23 (forwardNormal s.delta q)).re = 0
  rw [model_boundary_iff C hq.1.1]
  have hp := normal_height_pos C hq.1.1
  have hn : 0 ≤ (SSLeafPow.pow23 (forwardNormal s.delta q)).re :=
    SSLeafPow.pow23_mem (forwardNormal_mem_sector C hq.1.1)
  constructor
  · intro h
    exact le_antisymm (not_lt.mp (fun hh => h (hp.mp hh))) hn
  · intro h0 hh
    have hpos := hp.mpr hh
    rw [h0] at hpos
    exact (lt_irrefl 0) hpos

/-- All rim and piece facts are supplied. The sole remaining input is the crossing--child canonical comparison. -/
def roundedSeam_of_crossing_canon (C : SeamCollar B s)
    (hcanon : ∀ τ, Compat (SSLeafCrossing.crossingPatch C τ).half
      (canonChart T m (s.d + 1) s.hd s.w none)) : RoundedSeam B s := by
  apply SSLeafFields.roundedSeam_of_charts C
    (fun r : ℝ × ℝ => rimChart C r.1 r.2) (fun r => rimSrc C r.1 r.2)
  · intro r q hq; exact (rimSrc_model C r.1 r.2 hq).1
  · intro r; exact rimChart_source C r.1 r.2
  · intro q hq _ hz; exact ⟨(q.1.re, q.2.arg), rimSrc_covers_rim C hq hz⟩
  · intro r q hq; exact rim_height C r.1 r.2 hq
  · intro r r'; exact rim_compat C r.1 r.2 r'.1 r'.2
  · intro τ r; exact crossing_rim_compat C τ r.1 r.2
  · intro i τ
    cases i with
    | inl υ => exact crossing_parent_compat C υ τ
    | inr r => exact rim_parent_compat C r.1 r.2 τ
  · intro i τ θ
    cases i with
    | inl υ => exact crossing_child_compat C υ τ θ
    | inr r => exact rim_child_compat C r.1 r.2 τ θ
  · intro i
    cases i with
    | inl τ => exact hcanon τ
    | inr r => exact rim_canon_compat C r.1 r.2 _ _ _ _


theorem rim_reads (C : SeamCollar B s) (τ θ : ℝ) : ReadsBoundary T m (rimChart C τ θ) := by
  intro x hx
  rw [rimChart_source] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact (C.boundary q hq.1.1).trans (rim_height C τ θ hq)

/-- The frozen single-seam rounding conclusion, with all geometric chart inputs discharged. -/
def roundedSeam (C : SeamCollar B s) : RoundedSeam B s :=
  roundedSeam_of_crossing_canon C (crossing_canon_compat C)

theorem singleSeamRoundingTarget_holds : singleSeamRoundingTarget := by
  intro T m B s C
  exact ⟨roundedSeam C⟩

end Poincare4D.SSRimRounding
