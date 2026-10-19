import WhiteheadModel

/-!
# Piecewise-linear box shrink in the standard solid torus

Freedman 1982, Theorem 7.4 (p. 423): the shrinking homeomorphisms are "tapered continuously … to the
identity near `∂T_i`" and make the next stage small; Addendum B (p. 424): "`T_{i+1}` may be shrunk small inside
`T_i`". The final step of every such shrinking is a radial contraction inside a chart. This file provides it on
the standard model `Ambient = S¹ × ℝ × ℂ` (`WhiteheadModel`): for a centre `θ₀`, an angular radius
`0 < R₁ < π` and a fibre radius `0 < R₂`, the *box* `{‖θ - θ₀‖ < R₁, ‖y‖ < R₂}` carries the box norm
`boxNorm θ₀ R₁ R₂ p = max (‖θ - θ₀‖ / R₁) (‖y‖ / R₂)`, and `boxShrink` scales a point towards `(θ₀, 0)` by the
piecewise-linear factor `scale l (boxNorm p)`: by `l` on the inner half-box, linearly tapered to `1` at the
boundary of the box, and the identity outside. The inverse scales by the inverse profile. Both maps are
explicit; the circle coordinate is handled through the lift `Real.Angle.toReal`, which is continuous away from
the antipode `θ₀ + π`, where the map is locally the identity.

Consequences: `boxShrink` is the identity outside the open geometric box (`boxShrink_apply_of_notMem_box`,
equivalently outside `{boxNorm < 1}`: `boxShrink_apply_of_one_le`), maps the closed box into itself
(`boxNorm_boxShrink_le_one`) and the inner half-box into the box of norm `l / 2`
(`boxNorm_boxShrink_le_of_le_half`), never increases the fibre norm, and points of box norm `≤ r` lie within
`max R₁ R₂ * r` of the centre (`dist_center_le`); hence the image of the inner half-box has diameter at most
`l * max R₁ R₂`, arbitrarily small. The closed box `{boxNorm ≤ 1}` is compact and connected
(`isCompact_closedBox`, `isConnected_closedBox`); these are the inputs of the chart-transport criterion for
`ShrinksInside` (`BoxChartShrinking`). The positivity `0 < R₂` is a binder of `boxShrink`: for `R₂ ≤ 0` the
formulas still give a homeomorphism, but one supported in the slab `{‖θ - θ₀‖ < R₁}` rather than in the (empty)
box, so the geometric support claim is false without it. Nothing about Whitehead curves is involved.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

/-! ### The piecewise-linear profile and its inverse -/

/-- `profile l r`: `l * r` on `[0, 1/2]`, linear from `(1/2, l/2)` to `(1, 1)`, and `r` on `[1, ∞)`. -/
def profile (l r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then l * r else if r ≤ 1 then l / 2 + (2 - l) * (r - 1 / 2) else r

/-- The scaling factor `profile l r / r` (with `max r (1/2)` in the denominator so that the formula is
continuous on all of `ℝ`; it agrees with `profile l r / r` on `[1/2, 1]`). -/
def scale (l r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then l else if r ≤ 1 then (l / 2 + (2 - l) * (r - 1 / 2)) / max r (1 / 2) else 1

/-- The inverse profile. -/
def profileInv (l r : ℝ) : ℝ :=
  if r ≤ l / 2 then r / l else if r ≤ 1 then 1 / 2 + (r - l / 2) / (2 - l) else r

/-- The inverse scaling factor `profileInv l r / r`. -/
def scaleInv (l r : ℝ) : ℝ :=
  if r ≤ l / 2 then 1 / l else if r ≤ 1 then (1 / 2 + (r - l / 2) / (2 - l)) / max r (l / 2) else 1

section Profile

variable {l : ℝ}

theorem profile_of_le_half {r : ℝ} (h : r ≤ 1 / 2) : profile l r = l * r := by
  unfold profile; exact ite_eq_left h

theorem profile_of_mid {r : ℝ} (h1 : 1 / 2 < r) (h2 : r ≤ 1) :
    profile l r = l / 2 + (2 - l) * (r - 1 / 2) := by
  unfold profile; rw [ite_eq_right (not_le.2 h1), ite_eq_left h2]

theorem profile_of_one_lt {r : ℝ} (h : 1 < r) : profile l r = r := by
  unfold profile; rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 h)]

theorem scale_of_le_half {r : ℝ} (h : r ≤ 1 / 2) : scale l r = l := by
  unfold scale; exact ite_eq_left h

theorem scale_of_mid {r : ℝ} (h1 : 1 / 2 < r) (h2 : r ≤ 1) :
    scale l r = (l / 2 + (2 - l) * (r - 1 / 2)) / r := by
  unfold scale; rw [ite_eq_right (not_le.2 h1), ite_eq_left h2, max_eq_left h1.le]

theorem scale_of_one_lt {r : ℝ} (h : 1 < r) : scale l r = 1 := by
  unfold scale; rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 h)]

theorem profileInv_of_le {r : ℝ} (h : r ≤ l / 2) : profileInv l r = r / l := by
  unfold profileInv; exact ite_eq_left h

theorem profileInv_of_mid {r : ℝ} (h1 : l / 2 < r) (h2 : r ≤ 1) :
    profileInv l r = 1 / 2 + (r - l / 2) / (2 - l) := by
  unfold profileInv; rw [ite_eq_right (not_le.2 h1), ite_eq_left h2]

theorem profileInv_of_one_lt (hl1 : l ≤ 1) {r : ℝ} (h : 1 < r) : profileInv l r = r := by
  unfold profileInv; rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 h)]

theorem scaleInv_of_le {r : ℝ} (h : r ≤ l / 2) : scaleInv l r = 1 / l := by
  unfold scaleInv; exact ite_eq_left h

theorem scaleInv_of_mid {r : ℝ} (h1 : l / 2 < r) (h2 : r ≤ 1) :
    scaleInv l r = (1 / 2 + (r - l / 2) / (2 - l)) / r := by
  unfold scaleInv; rw [ite_eq_right (not_le.2 h1), ite_eq_left h2, max_eq_left h1.le]

theorem scaleInv_of_one_lt (hl1 : l ≤ 1) {r : ℝ} (h : 1 < r) : scaleInv l r = 1 := by
  unfold scaleInv; rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 h)]

theorem scale_mul {r : ℝ} (_hr : 0 ≤ r) : scale l r * r = profile l r := by
  rcases le_or_gt r (1 / 2) with h | h
  · rw [scale_of_le_half h, profile_of_le_half h]
  · rcases le_or_gt r 1 with h2 | h2
    · rw [scale_of_mid h h2, profile_of_mid h h2, div_mul_cancel₀ _ (by linarith : (0:ℝ) < r).ne']
    · rw [scale_of_one_lt h2, profile_of_one_lt h2, one_mul]

theorem scaleInv_mul (hl : 0 < l) (hl1 : l ≤ 1) {r : ℝ} (_hr : 0 ≤ r) :
    scaleInv l r * r = profileInv l r := by
  rcases le_or_gt r (l / 2) with h | h
  · rw [scaleInv_of_le h, profileInv_of_le h, one_div, inv_mul_eq_div]
  · rcases le_or_gt r 1 with h2 | h2
    · rw [scaleInv_of_mid h h2, profileInv_of_mid h h2,
        div_mul_cancel₀ _ (by linarith : (0:ℝ) < r).ne']
    · rw [scaleInv_of_one_lt hl1 h2, profileInv_of_one_lt hl1 h2, one_mul]

theorem scale_pos (hl : 0 < l) (r : ℝ) : 0 < scale l r := by
  rcases le_or_gt r (1 / 2) with h | h
  · rw [scale_of_le_half h]; exact hl
  · rcases le_or_gt r 1 with h2 | h2
    · rw [scale_of_mid h h2]
      exact div_pos (by nlinarith) (by linarith)
    · rw [scale_of_one_lt h2]; exact one_pos

theorem scale_le_one (hl1 : l ≤ 1) (r : ℝ) : scale l r ≤ 1 := by
  rcases le_or_gt r (1 / 2) with h | h
  · rw [scale_of_le_half h]; exact hl1
  · rcases le_or_gt r 1 with h2 | h2
    · rw [scale_of_mid h h2, div_le_one (by linarith)]
      nlinarith
    · rw [scale_of_one_lt h2]

theorem profile_le_self (hl1 : l ≤ 1) {r : ℝ} (hr : 0 ≤ r) : profile l r ≤ r := by
  rcases le_or_gt r (1 / 2) with h | h
  · rw [profile_of_le_half h]; nlinarith
  · rcases le_or_gt r 1 with h2 | h2
    · rw [profile_of_mid h h2]; nlinarith
    · rw [profile_of_one_lt h2]

theorem scale_eq_one {r : ℝ} (hr : 1 ≤ r) : scale l r = 1 := by
  rcases eq_or_lt_of_le hr with h | h
  · subst h
    rw [scale_of_mid (by norm_num) le_rfl, div_one]
    ring
  · exact scale_of_one_lt h

theorem scaleInv_eq_one (hl1 : l ≤ 1) {r : ℝ} (hr : 1 ≤ r) : scaleInv l r = 1 := by
  rcases eq_or_lt_of_le hr with h | h
  · subst h
    have h2l : (2 - l) ≠ 0 := (by linarith : (0:ℝ) < 2 - l).ne'
    rw [scaleInv_of_mid (by linarith) le_rfl, div_one]
    field_simp
    ring
  · exact scaleInv_of_one_lt hl1 h

theorem scaleInv_pos (hl : 0 < l) (hl1 : l ≤ 1) (r : ℝ) : 0 < scaleInv l r := by
  rcases le_or_gt r (l / 2) with h | h
  · rw [scaleInv_of_le h]; exact one_div_pos.2 hl
  · rcases le_or_gt r 1 with h2 | h2
    · rw [scaleInv_of_mid h h2]
      have : 0 ≤ (r - l / 2) / (2 - l) := div_nonneg (by linarith) (by linarith)
      exact div_pos (by linarith) (by linarith)
    · rw [scaleInv_of_one_lt hl1 h2]; exact one_pos

theorem profileInv_le_one (hl : 0 < l) (hl1 : l ≤ 1) {r : ℝ} (hr1 : r ≤ 1) : profileInv l r ≤ 1 := by
  rcases le_or_gt r (l / 2) with h | h
  · rw [profileInv_of_le h, div_le_one hl]; linarith
  · rw [profileInv_of_mid h hr1]
    have : (r - l / 2) / (2 - l) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith

/-- Shrinking by `scale l r` and then scaling by `scaleInv` at the new norm is the identity. -/
theorem scaleInv_profile_mul_scale (hl : 0 < l) (hl1 : l ≤ 1) {r : ℝ} (_hr : 0 ≤ r) :
    scaleInv l (profile l r) * scale l r = 1 := by
  rcases le_or_gt r (1 / 2) with h | h
  · rw [profile_of_le_half h, scale_of_le_half h, scaleInv_of_le (by nlinarith)]
    field_simp
  · rcases le_or_gt r 1 with h2 | h2
    · have hP1 : l / 2 < l / 2 + (2 - l) * (r - 1 / 2) := by nlinarith
      have hP2 : l / 2 + (2 - l) * (r - 1 / 2) ≤ 1 := by nlinarith
      have hP0 : (l / 2 + (2 - l) * (r - 1 / 2)) ≠ 0 := by linarith
      have hr0 : r ≠ 0 := (by linarith : (0:ℝ) < r).ne'
      have h2l : (2 - l) ≠ 0 := (by linarith : (0:ℝ) < 2 - l).ne'
      rw [profile_of_mid h h2, scale_of_mid h h2, scaleInv_of_mid hP1 hP2]
      have hfrac : (l / 2 + (2 - l) * (r - 1 / 2) - l / 2) / (2 - l) = r - 1 / 2 := by
        field_simp
        ring
      rw [hfrac, show (1 / 2 + (r - 1 / 2) : ℝ) = r by ring, div_mul_div_comm,
        mul_comm r (l / 2 + (2 - l) * (r - 1 / 2)), div_self (mul_ne_zero hP0 hr0)]
    · rw [profile_of_one_lt h2, scale_of_one_lt h2, scaleInv_of_one_lt hl1 h2, one_mul]

/-- Expanding by `scaleInv l r` and then scaling by `scale` at the new norm is the identity. -/
theorem scale_profileInv_mul_scaleInv (hl : 0 < l) (hl1 : l ≤ 1) {r : ℝ} (_hr : 0 ≤ r) :
    scale l (profileInv l r) * scaleInv l r = 1 := by
  rcases le_or_gt r (l / 2) with h | h
  · have : r / l ≤ 1 / 2 := by rw [div_le_iff₀ hl]; linarith
    rw [profileInv_of_le h, scaleInv_of_le h, scale_of_le_half this]
    field_simp
  · rcases le_or_gt r 1 with h2 | h2
    · have hQ1 : 1 / 2 < 1 / 2 + (r - l / 2) / (2 - l) := by
        have : 0 < (r - l / 2) / (2 - l) := div_pos (by linarith) (by linarith)
        linarith
      have hQ2 : 1 / 2 + (r - l / 2) / (2 - l) ≤ 1 := by
        have : (r - l / 2) / (2 - l) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hr0 : r ≠ 0 := (by linarith : (0:ℝ) < r).ne'
      have h2l : (2 - l) ≠ 0 := (by linarith : (0:ℝ) < 2 - l).ne'
      have hQ0 : (1 / 2 + (r - l / 2) / (2 - l)) ≠ 0 := by linarith
      rw [profileInv_of_mid h h2, scaleInv_of_mid h h2, scale_of_mid hQ1 hQ2]
      have hmul : (2 - l) * (1 / 2 + (r - l / 2) / (2 - l) - 1 / 2) = r - l / 2 := by
        field_simp
        ring
      rw [hmul, show (l / 2 + (r - l / 2) : ℝ) = r by ring, div_mul_div_comm,
        mul_comm r (1 / 2 + (r - l / 2) / (2 - l)), div_self (mul_ne_zero hQ0 hr0)]
    · rw [profileInv_of_one_lt hl1 h2, scaleInv_of_one_lt hl1 h2, scale_of_one_lt h2, one_mul]

theorem continuous_scale : Continuous (scale l) := by
  unfold scale
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le ?_ continuous_const continuous_id continuous_const ?_
    · exact (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).div
        (continuous_id.max continuous_const)
        (fun r => (lt_max_of_lt_right (by norm_num : (0:ℝ) < 1 / 2)).ne')
    · intro x hx
      have hx' : x = 1 := hx
      subst hx'
      rw [max_eq_left (by norm_num), div_one]
      ring
  · intro x hx
    have hx' : x = 1 / 2 := hx
    subst hx'
    rw [ite_eq_left (by norm_num), max_self]
    ring

theorem continuous_scaleInv (hl : 0 < l) (hl1 : l ≤ 1) : Continuous (scaleInv l) := by
  unfold scaleInv
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le ?_ continuous_const continuous_id continuous_const ?_
    · exact (continuous_const.add ((continuous_id.sub continuous_const).div_const _)).div
        (continuous_id.max continuous_const)
        (fun r => (lt_max_of_lt_right (by positivity : (0:ℝ) < l / 2)).ne')
    · intro x hx
      have hx' : x = 1 := hx
      subst hx'
      have h2l : (2 - l) ≠ 0 := (by linarith : (0:ℝ) < 2 - l).ne'
      rw [max_eq_left (by linarith), div_one]
      field_simp
      ring
  · intro x hx
    have hx' : x = l / 2 := hx
    subst hx'
    rw [ite_eq_left (by linarith), max_self, sub_self, zero_div, add_zero]
    field_simp

end Profile

/-! ### The box and the shrink -/

section Box

/-- The norm of an angle is the absolute value of its lift to `(-π, π]`. -/
theorem norm_angle_eq_abs_toReal (φ : Real.Angle) : ‖φ‖ = |φ.toReal| := by
  conv_lhs => rw [← Real.Angle.coe_toReal φ]
  exact (AddCircle.norm_coe_eq_abs_iff (p := 2 * π) Real.two_pi_pos.ne').2
    (by rw [abs_of_pos Real.two_pi_pos]; linarith [Real.Angle.abs_toReal_le_pi φ])

/-- The lift `Real.Angle.toReal` is continuous away from `π`. -/
theorem continuousAt_toReal {θ : Real.Angle} (h : θ ≠ π) : ContinuousAt Real.Angle.toReal θ := by
  have hθ : θ ≠ ((-π : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_neg, Real.Angle.neg_coe_pi]; exact h
  have key : ContinuousAt (AddCircle.equivIoc (2 * π) (-π)) θ := AddCircle.continuousAt_equivIoc _ _ hθ
  exact continuous_subtype_val.continuousAt.comp key

variable (θ₀ : Real.Angle) (R₁ R₂ : ℝ)

/-- The lift of the angular coordinate relative to `θ₀`, in `(-π, π]`. -/
def lift (p : Ambient) : ℝ := (p.1 - θ₀).toReal

/-- The box norm: `max (‖θ - θ₀‖ / R₁) (‖y‖ / R₂)`. -/
def boxNorm (p : Ambient) : ℝ := max (‖p.1 - θ₀‖ / R₁) (‖p.2‖ / R₂)

theorem continuous_boxNorm : Continuous (boxNorm θ₀ R₁ R₂) :=
  ((continuous_fst.sub continuous_const).norm.div_const _).max (continuous_snd.norm.div_const _)

theorem abs_lift (p : Ambient) : |lift θ₀ p| = ‖p.1 - θ₀‖ := (norm_angle_eq_abs_toReal _).symm

variable {R₁ R₂}

theorem boxNorm_nonneg (hR₁ : 0 < R₁) (p : Ambient) : 0 ≤ boxNorm θ₀ R₁ R₂ p :=
  le_max_of_le_left (div_nonneg (norm_nonneg _) hR₁.le)

theorem norm_sub_le (hR₁ : 0 < R₁) (p : Ambient) : ‖p.1 - θ₀‖ ≤ R₁ * boxNorm θ₀ R₁ R₂ p := by
  have h : ‖p.1 - θ₀‖ / R₁ ≤ boxNorm θ₀ R₁ R₂ p := le_max_left _ _
  rwa [div_le_iff₀ hR₁, mul_comm] at h

theorem norm_snd_le (hR₂ : 0 < R₂) (p : Ambient) : ‖p.2‖ ≤ R₂ * boxNorm θ₀ R₁ R₂ p := by
  have h : ‖p.2‖ / R₂ ≤ boxNorm θ₀ R₁ R₂ p := le_max_right _ _
  rwa [div_le_iff₀ hR₂, mul_comm] at h

theorem one_lt_boxNorm_of_antipode (hR₁ : 0 < R₁) (hR₁π : R₁ < π) {p : Ambient}
    (hp : p.1 - θ₀ = π) : 1 < boxNorm θ₀ R₁ R₂ p := by
  have h : ‖p.1 - θ₀‖ = π := by
    rw [hp, norm_angle_eq_abs_toReal, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]
  refine lt_max_of_lt_left ?_
  rw [h, lt_div_iff₀ hR₁, one_mul]
  exact hR₁π

/-- Points of box norm at most `r` lie within `max R₁ R₂ * r` of the centre `(θ₀, 0)`. -/
theorem dist_center_le (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (p : Ambient) :
    dist p (θ₀, (0 : ℝ × ℂ)) ≤ max R₁ R₂ * boxNorm θ₀ R₁ R₂ p := by
  rw [Prod.dist_eq, dist_eq_norm, dist_zero_right]
  refine max_le ?_ ?_
  · exact (norm_sub_le θ₀ hR₁ p).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (boxNorm_nonneg θ₀ hR₁ p))
  · exact (norm_snd_le θ₀ hR₂ p).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (boxNorm_nonneg θ₀ hR₁ p))

variable (R₁ R₂)

/-- The shrink: scale towards `(θ₀, 0)` by `scale l (boxNorm p)`. -/
def boxMap (l : ℝ) (p : Ambient) : Ambient :=
  (θ₀ + ((scale l (boxNorm θ₀ R₁ R₂ p) * lift θ₀ p : ℝ) : Real.Angle),
    scale l (boxNorm θ₀ R₁ R₂ p) • p.2)

/-- The inverse: scale by `scaleInv l (boxNorm p)`. -/
def boxMapInv (l : ℝ) (p : Ambient) : Ambient :=
  (θ₀ + ((scaleInv l (boxNorm θ₀ R₁ R₂ p) * lift θ₀ p : ℝ) : Real.Angle),
    scaleInv l (boxNorm θ₀ R₁ R₂ p) • p.2)

variable {R₁ R₂}

/-- A scaled lift stays in `(-π, π]` when the factor is in `[0, 1]`. -/
theorem toReal_coe_mul_lift {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : Ambient) :
    ((s * lift θ₀ p : ℝ) : Real.Angle).toReal = s * lift θ₀ p := by
  rw [Real.Angle.toReal_coe_eq_self_iff]
  have h1 := Real.Angle.neg_pi_lt_toReal (p.1 - θ₀)
  have h2 := Real.Angle.toReal_le_pi (p.1 - θ₀)
  unfold lift
  constructor
  · rcases le_or_gt 0 (p.1 - θ₀).toReal with ht | ht
    · nlinarith [mul_nonneg hs0 ht, Real.pi_pos]
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 ht.le)]
  · rcases le_or_gt 0 (p.1 - θ₀).toReal with ht | ht
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) ht]
    · nlinarith [mul_nonneg hs0 (neg_nonneg.2 ht.le), Real.pi_pos]

theorem lift_scaled {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : Ambient) :
    lift θ₀ (θ₀ + ((s * lift θ₀ p : ℝ) : Real.Angle), s • p.2) = s * lift θ₀ p := by
  unfold lift
  rw [add_sub_cancel_left]
  exact toReal_coe_mul_lift θ₀ hs0 hs1 p

theorem boxNorm_scaled {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : Ambient) :
    boxNorm θ₀ R₁ R₂ (θ₀ + ((s * lift θ₀ p : ℝ) : Real.Angle), s • p.2) =
      s * boxNorm θ₀ R₁ R₂ p := by
  have h1 : ‖θ₀ + ((s * lift θ₀ p : ℝ) : Real.Angle) - θ₀‖ = s * ‖p.1 - θ₀‖ := by
    rw [norm_angle_eq_abs_toReal, add_sub_cancel_left, toReal_coe_mul_lift θ₀ hs0 hs1 p, abs_mul,
      abs_of_nonneg hs0, abs_lift]
  unfold boxNorm
  simp only [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  rw [mul_div_assoc, mul_div_assoc]
  exact ((monotone_mul_left_of_nonneg hs0).map_max).symm

/-- The shrink is the identity outside the open box. -/
theorem boxMap_eq_self {l : ℝ} {p : Ambient}
    (h : 1 ≤ boxNorm θ₀ R₁ R₂ p) : boxMap θ₀ R₁ R₂ l p = p := by
  unfold boxMap lift
  rw [scale_eq_one h, one_mul, Real.Angle.coe_toReal, add_sub_cancel, one_smul]

theorem boxMapInv_eq_self {l : ℝ} (hl1 : l ≤ 1) {p : Ambient}
    (h : 1 ≤ boxNorm θ₀ R₁ R₂ p) : boxMapInv θ₀ R₁ R₂ l p = p := by
  unfold boxMapInv lift
  rw [scaleInv_eq_one hl1 h, one_mul, Real.Angle.coe_toReal, add_sub_cancel, one_smul]

variable (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hR₂ : 0 < R₂) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
include hR₁ hl hl1

theorem boxNorm_boxMap (p : Ambient) :
    boxNorm θ₀ R₁ R₂ (boxMap θ₀ R₁ R₂ l p) = profile l (boxNorm θ₀ R₁ R₂ p) := by
  unfold boxMap
  rw [boxNorm_scaled θ₀ (scale_pos hl _).le (scale_le_one hl1 _),
    scale_mul (boxNorm_nonneg θ₀ hR₁ p)]

theorem boxMapInv_boxMap (p : Ambient) : boxMapInv θ₀ R₁ R₂ l (boxMap θ₀ R₁ R₂ l p) = p := by
  have hN : 0 ≤ boxNorm θ₀ R₁ R₂ p := boxNorm_nonneg θ₀ hR₁ p
  have hs0 := (scale_pos hl (boxNorm θ₀ R₁ R₂ p)).le
  have hs1 := scale_le_one hl1 (boxNorm θ₀ R₁ R₂ p)
  have hkey := scaleInv_profile_mul_scale hl hl1 hN
  unfold boxMapInv
  rw [boxNorm_boxMap θ₀ hR₁ hl hl1 p]
  unfold boxMap
  rw [lift_scaled θ₀ hs0 hs1 p, smul_smul, ← mul_assoc, hkey, one_mul, one_smul]
  unfold lift
  rw [Real.Angle.coe_toReal, add_sub_cancel]

omit hl hl1 in
/-- The expanded lift stays in `(-π, π]` when the box radius `R₁` is below `π`. -/
theorem toReal_coe_scaleInv_mul_lift (hl : 0 < l) (hl1 : l ≤ 1) (hR₁π : R₁ < π) (p : Ambient) :
    ((scaleInv l (boxNorm θ₀ R₁ R₂ p) * lift θ₀ p : ℝ) : Real.Angle).toReal =
      scaleInv l (boxNorm θ₀ R₁ R₂ p) * lift θ₀ p := by
  rw [Real.Angle.toReal_coe_eq_self_iff]
  rcases le_or_gt (boxNorm θ₀ R₁ R₂ p) 1 with hN | hN
  · have hs0 := (scaleInv_pos hl hl1 (boxNorm θ₀ R₁ R₂ p)).le
    have hb : |scaleInv l (boxNorm θ₀ R₁ R₂ p) * lift θ₀ p| ≤ R₁ := by
      rw [abs_mul, abs_of_nonneg hs0, abs_lift]
      calc scaleInv l (boxNorm θ₀ R₁ R₂ p) * ‖p.1 - θ₀‖
          ≤ scaleInv l (boxNorm θ₀ R₁ R₂ p) * (R₁ * boxNorm θ₀ R₁ R₂ p) :=
            mul_le_mul_of_nonneg_left (norm_sub_le θ₀ hR₁ p) hs0
        _ = (scaleInv l (boxNorm θ₀ R₁ R₂ p) * boxNorm θ₀ R₁ R₂ p) * R₁ := by ring
        _ = profileInv l (boxNorm θ₀ R₁ R₂ p) * R₁ := by
            rw [scaleInv_mul hl hl1 (boxNorm_nonneg θ₀ hR₁ p)]
        _ ≤ 1 * R₁ := mul_le_mul_of_nonneg_right (profileInv_le_one hl hl1 hN) hR₁.le
        _ = R₁ := one_mul _
    have := abs_le.1 hb
    constructor <;> linarith
  · rw [scaleInv_eq_one hl1 hN.le, one_mul]
    exact ⟨Real.Angle.neg_pi_lt_toReal _, Real.Angle.toReal_le_pi _⟩

include hR₁π in
theorem boxMap_boxMapInv (p : Ambient) : boxMap θ₀ R₁ R₂ l (boxMapInv θ₀ R₁ R₂ l p) = p := by
  have hN : 0 ≤ boxNorm θ₀ R₁ R₂ p := boxNorm_nonneg θ₀ hR₁ p
  set s' := scaleInv l (boxNorm θ₀ R₁ R₂ p) with hs'
  have hs0 : 0 ≤ s' := (scaleInv_pos hl hl1 _).le
  have hlift : lift θ₀ (boxMapInv θ₀ R₁ R₂ l p) = s' * lift θ₀ p := by
    unfold boxMapInv lift
    rw [add_sub_cancel_left]
    exact toReal_coe_scaleInv_mul_lift θ₀ hR₁ hl hl1 hR₁π p
  have hnorm : boxNorm θ₀ R₁ R₂ (boxMapInv θ₀ R₁ R₂ l p) = profileInv l (boxNorm θ₀ R₁ R₂ p) := by
    have h1 : ‖(boxMapInv θ₀ R₁ R₂ l p).1 - θ₀‖ = s' * ‖p.1 - θ₀‖ := by
      rw [← abs_lift, hlift, abs_mul, abs_of_nonneg hs0, abs_lift]
    have h2 : ‖(boxMapInv θ₀ R₁ R₂ l p).2‖ = s' * ‖p.2‖ := by
      show ‖s' • p.2‖ = s' * ‖p.2‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    unfold boxNorm
    rw [h1, h2, mul_div_assoc, mul_div_assoc, ← (monotone_mul_left_of_nonneg hs0).map_max]
    exact scaleInv_mul hl hl1 hN
  have hkey := scale_profileInv_mul_scaleInv hl hl1 hN
  unfold boxMap
  rw [hnorm, hlift]
  show (θ₀ + ((scale l (profileInv l (boxNorm θ₀ R₁ R₂ p)) * (s' * lift θ₀ p) : ℝ) : Real.Angle),
    scale l (profileInv l (boxNorm θ₀ R₁ R₂ p)) • (s' • p.2)) = p
  rw [smul_smul, ← mul_assoc, hkey, one_mul, one_smul]
  unfold lift
  rw [Real.Angle.coe_toReal, add_sub_cancel]

omit hl hl1 in
theorem continuousAt_boxMap_aux (_hl : 0 < l) (_hl1 : l ≤ 1) (hR₁π : R₁ < π) {f : ℝ → ℝ}
    (hf : Continuous f) (hf1 : ∀ r, 1 ≤ r → f r = 1) (p : Ambient) :
    ContinuousAt (fun q : Ambient => (θ₀ + ((f (boxNorm θ₀ R₁ R₂ q) * lift θ₀ q : ℝ) : Real.Angle),
      f (boxNorm θ₀ R₁ R₂ q) • q.2)) p := by
  by_cases hp : p.1 - θ₀ = π
  · have hN := one_lt_boxNorm_of_antipode θ₀ hR₁ hR₁π (R₂ := R₂) hp
    have hev : (fun q : Ambient => (θ₀ + ((f (boxNorm θ₀ R₁ R₂ q) * lift θ₀ q : ℝ) : Real.Angle),
        f (boxNorm θ₀ R₁ R₂ q) • q.2)) =ᶠ[𝓝 p] id := by
      have hopen : {q : Ambient | 1 < boxNorm θ₀ R₁ R₂ q} ∈ 𝓝 p :=
        (continuous_boxNorm θ₀ R₁ R₂).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hN)
      filter_upwards [hopen] with q hq
      show (θ₀ + ((f (boxNorm θ₀ R₁ R₂ q) * lift θ₀ q : ℝ) : Real.Angle),
        f (boxNorm θ₀ R₁ R₂ q) • q.2) = q
      rw [hf1 _ hq.le, one_mul, one_smul]
      unfold lift
      rw [Real.Angle.coe_toReal, add_sub_cancel]
    exact continuousAt_id.congr hev.symm
  · have hsub : ContinuousAt (fun q : Ambient => q.1 - θ₀) p :=
      (continuous_fst.sub continuous_const).continuousAt
    have hlift : ContinuousAt (lift θ₀) p :=
      ContinuousAt.comp (f := fun q : Ambient => q.1 - θ₀) (continuousAt_toReal hp) hsub
    have hfN : ContinuousAt (fun q : Ambient => f (boxNorm θ₀ R₁ R₂ q)) p :=
      (hf.comp (continuous_boxNorm θ₀ R₁ R₂)).continuousAt
    refine ContinuousAt.prodMk ?_ (hfN.smul continuousAt_snd)
    exact continuousAt_const.add (Real.Angle.continuous_coe.continuousAt.comp (hfN.mul hlift))

include hR₁π hR₂

omit hR₁ hR₁π hR₂ hl hl1 in
set_option linter.unusedVariables false in
/-- **The box shrink**, a homeomorphism of the standard model supported in the open geometric box
`{‖θ - θ₀‖ < R₁, ‖y‖ < R₂}` (`0 < R₁ < π`, `0 < R₂`; `boxShrink_apply_of_notMem_box`), scaling towards
`(θ₀, 0)` by `l` on the inner half-box. The formulas define a homeomorphism for every `R₂`, but the hypothesis
`0 < R₂` is part of the specification and therefore of the constructor: for `R₂ ≤ 0` the geometric box is
empty while the map is not the identity (Lean's `x / 0 = 0` makes `boxNorm` the angular distance alone;
Codex's review of CL-003-BOXSHRINK, 2026-10-18). -/
def boxShrink (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hR₂ : 0 < R₂) (hl : 0 < l) (hl1 : l ≤ 1) :
    Ambient ≃ₜ Ambient where
  toFun := boxMap θ₀ R₁ R₂ l
  invFun := boxMapInv θ₀ R₁ R₂ l
  left_inv := boxMapInv_boxMap θ₀ hR₁ hl hl1
  right_inv := boxMap_boxMapInv θ₀ hR₁ hR₁π hl hl1
  continuous_toFun := continuous_iff_continuousAt.2 fun p =>
    continuousAt_boxMap_aux θ₀ hR₁ hl hl1 hR₁π continuous_scale
      (fun _ hr => scale_eq_one hr) p
  continuous_invFun := continuous_iff_continuousAt.2 fun p =>
    continuousAt_boxMap_aux θ₀ hR₁ hl hl1 hR₁π (continuous_scaleInv hl hl1)
      (fun _ hr => scaleInv_eq_one hl1 hr) p

theorem boxShrink_apply (p : Ambient) :
    boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p = boxMap θ₀ R₁ R₂ l p := rfl

/-- The shrink is the identity outside the open box. -/
theorem boxShrink_apply_of_one_le {p : Ambient} (h : 1 ≤ boxNorm θ₀ R₁ R₂ p) :
    boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p = p :=
  boxMap_eq_self θ₀ h

theorem boxNorm_boxShrink (p : Ambient) :
    boxNorm θ₀ R₁ R₂ (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p) = profile l (boxNorm θ₀ R₁ R₂ p) :=
  boxNorm_boxMap θ₀ hR₁ hl hl1 p

/-- The inner half-box is carried into the box of norm `l / 2`. -/
theorem boxNorm_boxShrink_le_of_le_half {p : Ambient} (h : boxNorm θ₀ R₁ R₂ p ≤ 1 / 2) :
    boxNorm θ₀ R₁ R₂ (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p) ≤ l / 2 := by
  rw [boxNorm_boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p, profile_of_le_half h]
  nlinarith [boxNorm_nonneg θ₀ (R₂ := R₂) hR₁ p]

/-- The shrink never increases the fibre norm, so it preserves every solid torus. -/
theorem norm_snd_boxShrink_le (p : Ambient) :
    ‖(boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p).2‖ ≤ ‖p.2‖ := by
  show ‖scale l (boxNorm θ₀ R₁ R₂ p) • p.2‖ ≤ ‖p.2‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scale_pos hl _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (scale_le_one hl1 _)

theorem boxShrink_mem_solidTorus {r : ℝ} {p : Ambient} (hp : p ∈ solidTorus r) :
    boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p ∈ solidTorus r :=
  (norm_snd_boxShrink_le θ₀ hR₁ hR₁π hR₂ hl hl1 p).trans hp

/-- Points of the image of the inner half-box are within `l / 2 * max R₁ R₂` of the centre: the image has
diameter at most `l * max R₁ R₂`. -/
theorem dist_boxShrink_center_le {p : Ambient} (h : boxNorm θ₀ R₁ R₂ p ≤ 1 / 2) :
    dist (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p) (θ₀, (0 : ℝ × ℂ)) ≤ max R₁ R₂ * (l / 2) :=
  (dist_center_le θ₀ hR₁ hR₂ _).trans
    (mul_le_mul_of_nonneg_left (boxNorm_boxShrink_le_of_le_half θ₀ hR₁ hR₁π hR₂ hl hl1 h)
      (le_max_of_le_left hR₁.le))


/-- **Support.** Outside the open geometric box `{‖θ - θ₀‖ < R₁, ‖y‖ < R₂}` the shrink is the identity. -/
theorem boxShrink_apply_of_notMem_box {p : Ambient} (h : ¬ (‖p.1 - θ₀‖ < R₁ ∧ ‖p.2‖ < R₂)) :
    boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p = p := by
  apply boxShrink_apply_of_one_le
  unfold boxNorm
  rcases not_and_or.1 h with h1 | h1
  · exact le_max_of_le_left ((one_le_div hR₁).2 (not_lt.1 h1))
  · exact le_max_of_le_right ((one_le_div hR₂).2 (not_lt.1 h1))

omit hR₁ hR₁π hl hl1 in
/-- The closed box `{boxNorm ≤ 1}` is compact. -/
theorem isCompact_closedBox : IsCompact {p : Ambient | boxNorm θ₀ R₁ R₂ p ≤ 1} := by
  refine (isCompact_solidTorus R₂).of_isClosed_subset
    (isClosed_le (continuous_boxNorm θ₀ R₁ R₂) continuous_const) ?_
  intro p hp
  have hp' : boxNorm θ₀ R₁ R₂ p ≤ 1 := hp
  show ‖p.2‖ ≤ R₂
  calc ‖p.2‖ ≤ R₂ * boxNorm θ₀ R₁ R₂ p := norm_snd_le θ₀ hR₂ p
    _ ≤ R₂ * 1 := mul_le_mul_of_nonneg_left hp' hR₂.le
    _ = R₂ := mul_one _

omit hR₁π hl hl1 in
/-- The closed box is the product of the closed arc `{‖θ - θ₀‖ ≤ R₁}` with the closed fibre ball. -/
theorem closedBox_eq_prod :
    {p : Ambient | boxNorm θ₀ R₁ R₂ p ≤ 1} =
      {φ : Real.Angle | ‖φ - θ₀‖ ≤ R₁} ×ˢ closedBall (0 : ℝ × ℂ) R₂ := by
  ext p
  simp only [mem_ofPred_eq, boxNorm, max_le_iff, mem_prod, mem_closedBall_zero_iff, div_le_one hR₁,
    div_le_one hR₂]

omit hR₁ hR₂ hl hl1 in
/-- The closed arc `{‖φ - θ₀‖ ≤ R₁}` (`R₁ < π`) is the image of `[-R₁, R₁]` under `t ↦ θ₀ + t`. -/
theorem closedArc_eq_image :
    {φ : Real.Angle | ‖φ - θ₀‖ ≤ R₁} = (fun t : ℝ => θ₀ + (t : Real.Angle)) '' Icc (-R₁) R₁ := by
  ext φ
  constructor
  · intro hφ
    refine ⟨(φ - θ₀).toReal, ?_, ?_⟩
    · have := (norm_angle_eq_abs_toReal (φ - θ₀)).symm.trans_le hφ
      exact mem_Icc.2 (abs_le.1 this)
    · show θ₀ + (((φ - θ₀).toReal : ℝ) : Real.Angle) = φ
      rw [Real.Angle.coe_toReal, add_sub_cancel]
  · rintro ⟨t, ht, rfl⟩
    have ht' : |t| ≤ R₁ := abs_le.2 ht
    show ‖θ₀ + (t : Real.Angle) - θ₀‖ ≤ R₁
    rw [add_sub_cancel_left]
    calc ‖(t : Real.Angle)‖ = |t| :=
          (AddCircle.norm_coe_eq_abs_iff (p := 2 * π) Real.two_pi_pos.ne').2
            (by rw [abs_of_pos Real.two_pi_pos]; linarith [Real.pi_pos])
      _ ≤ R₁ := ht'

omit hl hl1 in
/-- The closed box is connected. -/
theorem isConnected_closedBox : IsConnected {p : Ambient | boxNorm θ₀ R₁ R₂ p ≤ 1} := by
  rw [closedBox_eq_prod θ₀ hR₁ hR₂, closedArc_eq_image θ₀ hR₁π]
  refine IsConnected.prod ?_ ⟨⟨0, mem_closedBall_self hR₂.le⟩, (convex_closedBall _ _).isPreconnected⟩
  exact (isConnected_Icc (by linarith)).image _ (continuous_const.add Real.Angle.continuous_coe).continuousOn

/-- The shrink maps the closed box into itself. -/
theorem boxNorm_boxShrink_le_one {p : Ambient} (hp : boxNorm θ₀ R₁ R₂ p ≤ 1) :
    boxNorm θ₀ R₁ R₂ (boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p) ≤ 1 := by
  rw [boxNorm_boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p]
  exact (profile_le_self hl1 (boxNorm_nonneg θ₀ hR₁ p)).trans hp

end Box

end Poincare4D.BingShrinking.Whitehead

end
