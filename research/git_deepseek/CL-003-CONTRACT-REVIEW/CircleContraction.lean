import ScaleJoint

/-!
# Circle contraction with a variable factor

The second half of the disk-fixing contraction of Lemma 8.1 (Freedman p. 427, Diagram 8.2): the coordinates
`(θ, y₁)` are contracted towards a centre `(θ₀, y₀)` on the box `{‖θ - θ₀‖ < R₁, |y₁ - y₀| < R₂}` by the
piecewise-linear profile of `BoxShrink`, with a contraction factor `ℓ w ∈ [l₀, 1]` depending continuously on the
complex fibre coordinate `w` (which is left unchanged). The plane `{θ = θ₀, y₁ = y₀}` is fixed pointwise (its
points have box norm `0`), and the map is the identity where `ℓ w = 1` or outside the box. The circle coordinate is
handled through the lift `Real.Angle.toReal` exactly as in `BoxShrink` (`R₁ < π`; at the antipode the map is
locally the identity).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

section CircleContraction

variable (θ₀ : Real.Angle) (y₀ : ℝ) (R₁ R₂ : ℝ) (ℓ : ℂ → ℝ)

/-- The box norm of the `(θ, y₁)`-coordinates relative to the centre `(θ₀, y₀)`. -/
def cNorm (p : Ambient) : ℝ := max (‖p.1 - θ₀‖ / R₁) (|p.2.1 - y₀| / R₂)

theorem continuous_cNorm : Continuous (cNorm θ₀ y₀ R₁ R₂) :=
  ((continuous_fst.sub continuous_const).norm.div_const _).max
    ((continuous_snd.fst.sub continuous_const).abs.div_const _)

/-- The contraction factor at `p`. -/
def cFactor (p : Ambient) : ℝ := scale (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p)

/-- The inverse factor at `p`. -/
def cFactorInv (p : Ambient) : ℝ := scaleInv (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p)

/-- The contraction: scale `(lift θ, y₁ - y₀)` by `cFactor`. -/
def cMap (p : Ambient) : Ambient :=
  (θ₀ + ((cFactor θ₀ y₀ R₁ R₂ ℓ p * lift θ₀ p : ℝ) : Real.Angle),
    y₀ + cFactor θ₀ y₀ R₁ R₂ ℓ p * (p.2.1 - y₀), p.2.2)

/-- The inverse: scale by `cFactorInv`. -/
def cMapInv (p : Ambient) : Ambient :=
  (θ₀ + ((cFactorInv θ₀ y₀ R₁ R₂ ℓ p * lift θ₀ p : ℝ) : Real.Angle),
    y₀ + cFactorInv θ₀ y₀ R₁ R₂ ℓ p * (p.2.1 - y₀), p.2.2)

variable {R₁ R₂}

theorem cNorm_nonneg (hR₁ : 0 < R₁) (p : Ambient) : 0 ≤ cNorm θ₀ y₀ R₁ R₂ p :=
  le_max_of_le_left (div_nonneg (norm_nonneg _) hR₁.le)

theorem norm_sub_le_cNorm (hR₁ : 0 < R₁) (p : Ambient) : ‖p.1 - θ₀‖ ≤ R₁ * cNorm θ₀ y₀ R₁ R₂ p := by
  have h : ‖p.1 - θ₀‖ / R₁ ≤ cNorm θ₀ y₀ R₁ R₂ p := le_max_left _ _
  rwa [div_le_iff₀ hR₁, mul_comm] at h

theorem abs_sub_le_cNorm (hR₂ : 0 < R₂) (p : Ambient) : |p.2.1 - y₀| ≤ R₂ * cNorm θ₀ y₀ R₁ R₂ p := by
  have h : |p.2.1 - y₀| / R₂ ≤ cNorm θ₀ y₀ R₁ R₂ p := le_max_right _ _
  rwa [div_le_iff₀ hR₂, mul_comm] at h

theorem one_lt_cNorm_of_antipode (hR₁ : 0 < R₁) (hR₁π : R₁ < π) {p : Ambient} (hp : p.1 - θ₀ = π) :
    1 < cNorm θ₀ y₀ R₁ R₂ p := by
  have h : ‖p.1 - θ₀‖ = π := by
    rw [hp, norm_angle_eq_abs_toReal, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]
  refine lt_max_of_lt_left ?_
  rw [h, lt_div_iff₀ hR₁, one_mul]
  exact hR₁π

/-- Scaling the `(θ, y₁)`-coordinates by `s ∈ [0, 1]` scales the box norm by `s`. -/
theorem cNorm_scaled {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : Ambient) :
    cNorm θ₀ y₀ R₁ R₂ (θ₀ + ((s * lift θ₀ p : ℝ) : Real.Angle), y₀ + s * (p.2.1 - y₀), p.2.2) =
      s * cNorm θ₀ y₀ R₁ R₂ p := by
  have h1 : ‖θ₀ + ((s * lift θ₀ p : ℝ) : Real.Angle) - θ₀‖ = s * ‖p.1 - θ₀‖ := by
    rw [norm_angle_eq_abs_toReal, add_sub_cancel_left, toReal_coe_mul_lift θ₀ hs0 hs1 p, abs_mul,
      abs_of_nonneg hs0, abs_lift]
  have h2 : |y₀ + s * (p.2.1 - y₀) - y₀| = s * |p.2.1 - y₀| := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs0]
  show max (‖θ₀ + ((s * lift θ₀ p : ℝ) : Real.Angle) - θ₀‖ / R₁) (|y₀ + s * (p.2.1 - y₀) - y₀| / R₂) = _
  rw [h1, h2, mul_div_assoc, mul_div_assoc]
  exact ((monotone_mul_left_of_nonneg hs0).map_max).symm

theorem cMap_eq_self {p : Ambient} (h : 1 ≤ cNorm θ₀ y₀ R₁ R₂ p) : cMap θ₀ y₀ R₁ R₂ ℓ p = p := by
  unfold cMap cFactor lift
  rw [scale_eq_one h, one_mul, one_mul, Real.Angle.coe_toReal, add_sub_cancel, add_sub_cancel]

variable (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hR₂ : 0 < R₂) (hℓ : Continuous ℓ) {l₀ : ℝ} (hl₀ : 0 < l₀)
  (hℓ0 : ∀ w, l₀ ≤ ℓ w) (hℓ1 : ∀ w, ℓ w ≤ 1)

include hl₀ hℓ0 in
theorem cℓ_pos (w : ℂ) : 0 < ℓ w := hl₀.trans_le (hℓ0 w)

include hl₀ hℓ0 in
theorem cFactor_pos (p : Ambient) : 0 < cFactor θ₀ y₀ R₁ R₂ ℓ p := scale_pos (cℓ_pos ℓ hl₀ hℓ0 _) _

include hℓ1 in
theorem cFactor_le_one (p : Ambient) : cFactor θ₀ y₀ R₁ R₂ ℓ p ≤ 1 := scale_le_one (hℓ1 _) _

include hl₀ hℓ0 hℓ1 in
theorem cFactorInv_pos (p : Ambient) : 0 < cFactorInv θ₀ y₀ R₁ R₂ ℓ p :=
  scaleInv_pos (cℓ_pos ℓ hl₀ hℓ0 _) (hℓ1 _) _

theorem cMapInv_eq_self (hℓ1 : ∀ w, ℓ w ≤ 1) {p : Ambient} (h : 1 ≤ cNorm θ₀ y₀ R₁ R₂ p) :
    cMapInv θ₀ y₀ R₁ R₂ ℓ p = p := by
  unfold cMapInv cFactorInv lift
  rw [scaleInv_eq_one (hℓ1 _) h, one_mul, one_mul, Real.Angle.coe_toReal, add_sub_cancel, add_sub_cancel]

theorem cMap_snd_snd (p : Ambient) : (cMap θ₀ y₀ R₁ R₂ ℓ p).2.2 = p.2.2 := rfl

theorem cMapInv_snd_snd (p : Ambient) : (cMapInv θ₀ y₀ R₁ R₂ ℓ p).2.2 = p.2.2 := rfl

include hR₁ hl₀ hℓ0 hℓ1 in
theorem cNorm_cMap (p : Ambient) :
    cNorm θ₀ y₀ R₁ R₂ (cMap θ₀ y₀ R₁ R₂ ℓ p) = profile (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p) := by
  unfold cMap
  rw [cNorm_scaled θ₀ y₀ (cFactor_pos θ₀ y₀ ℓ hl₀ hℓ0 p).le (cFactor_le_one θ₀ y₀ ℓ hℓ1 p) p]
  exact scale_mul (cNorm_nonneg θ₀ y₀ hR₁ p)

include hl₀ hℓ0 hℓ1 in
theorem lift_cMap (p : Ambient) : lift θ₀ (cMap θ₀ y₀ R₁ R₂ ℓ p) = cFactor θ₀ y₀ R₁ R₂ ℓ p * lift θ₀ p := by
  unfold cMap lift
  rw [add_sub_cancel_left]
  exact toReal_coe_mul_lift θ₀ (cFactor_pos θ₀ y₀ ℓ hl₀ hℓ0 p).le (cFactor_le_one θ₀ y₀ ℓ hℓ1 p) p

include hR₁ hl₀ hℓ0 hℓ1 in
theorem cMapInv_cMap (p : Ambient) : cMapInv θ₀ y₀ R₁ R₂ ℓ (cMap θ₀ y₀ R₁ R₂ ℓ p) = p := by
  have hN : 0 ≤ cNorm θ₀ y₀ R₁ R₂ p := cNorm_nonneg θ₀ y₀ hR₁ p
  have hkey := scaleInv_profile_mul_scale (cℓ_pos ℓ hl₀ hℓ0 p.2.2) (hℓ1 p.2.2) hN
  have hfac : cFactorInv θ₀ y₀ R₁ R₂ ℓ (cMap θ₀ y₀ R₁ R₂ ℓ p) =
      scaleInv (ℓ p.2.2) (profile (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p)) := by
    unfold cFactorInv
    rw [cNorm_cMap θ₀ y₀ ℓ hR₁ hl₀ hℓ0 hℓ1 p, cMap_snd_snd]
  have hlift : lift θ₀ (cMap θ₀ y₀ R₁ R₂ ℓ p) = cFactor θ₀ y₀ R₁ R₂ ℓ p * lift θ₀ p :=
    lift_cMap θ₀ y₀ ℓ hl₀ hℓ0 hℓ1 p
  unfold cMapInv
  rw [hfac, hlift, cMap_snd_snd]
  show (θ₀ + ((scaleInv (ℓ p.2.2) (profile (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p)) *
      (cFactor θ₀ y₀ R₁ R₂ ℓ p * lift θ₀ p) : ℝ) : Real.Angle),
    y₀ + scaleInv (ℓ p.2.2) (profile (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p)) *
      (y₀ + cFactor θ₀ y₀ R₁ R₂ ℓ p * (p.2.1 - y₀) - y₀), p.2.2) = p
  rw [add_sub_cancel_left, ← mul_assoc, ← mul_assoc]
  unfold cFactor
  rw [hkey, one_mul, one_mul]
  unfold lift
  rw [Real.Angle.coe_toReal, add_sub_cancel, add_sub_cancel]

include hR₁ hR₁π hl₀ hℓ0 hℓ1 in
/-- The expanded lift stays in `(-π, π]` when `R₁ < π`. -/
theorem toReal_coe_cFactorInv_mul_lift (p : Ambient) :
    ((cFactorInv θ₀ y₀ R₁ R₂ ℓ p * lift θ₀ p : ℝ) : Real.Angle).toReal =
      cFactorInv θ₀ y₀ R₁ R₂ ℓ p * lift θ₀ p := by
  rw [Real.Angle.toReal_coe_eq_self_iff]
  have hl := cℓ_pos ℓ hl₀ hℓ0 p.2.2
  have hl1 := hℓ1 p.2.2
  rcases le_or_gt (cNorm θ₀ y₀ R₁ R₂ p) 1 with hN | hN
  · have hs0 : 0 ≤ cFactorInv θ₀ y₀ R₁ R₂ ℓ p := (cFactorInv_pos θ₀ y₀ ℓ hl₀ hℓ0 hℓ1 p).le
    have hb : |cFactorInv θ₀ y₀ R₁ R₂ ℓ p * lift θ₀ p| ≤ R₁ := by
      rw [abs_mul, abs_of_nonneg hs0, abs_lift]
      calc cFactorInv θ₀ y₀ R₁ R₂ ℓ p * ‖p.1 - θ₀‖
          ≤ cFactorInv θ₀ y₀ R₁ R₂ ℓ p * (R₁ * cNorm θ₀ y₀ R₁ R₂ p) :=
            mul_le_mul_of_nonneg_left (norm_sub_le_cNorm θ₀ y₀ hR₁ p) hs0
        _ = (cFactorInv θ₀ y₀ R₁ R₂ ℓ p * cNorm θ₀ y₀ R₁ R₂ p) * R₁ := by ring
        _ = profileInv (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p) * R₁ := by
            unfold cFactorInv
            rw [scaleInv_mul hl hl1 (cNorm_nonneg θ₀ y₀ hR₁ p)]
        _ ≤ 1 * R₁ := mul_le_mul_of_nonneg_right (profileInv_le_one hl hl1 hN) hR₁.le
        _ = R₁ := one_mul _
    have := abs_le.1 hb
    constructor <;> linarith
  · unfold cFactorInv
    rw [scaleInv_eq_one hl1 hN.le, one_mul]
    exact ⟨Real.Angle.neg_pi_lt_toReal _, Real.Angle.toReal_le_pi _⟩

include hR₁ hR₁π hl₀ hℓ0 hℓ1 in
theorem cMap_cMapInv (p : Ambient) : cMap θ₀ y₀ R₁ R₂ ℓ (cMapInv θ₀ y₀ R₁ R₂ ℓ p) = p := by
  have hN : 0 ≤ cNorm θ₀ y₀ R₁ R₂ p := cNorm_nonneg θ₀ y₀ hR₁ p
  have hl := cℓ_pos ℓ hl₀ hℓ0 p.2.2
  have hl1 := hℓ1 p.2.2
  set s' := cFactorInv θ₀ y₀ R₁ R₂ ℓ p with hs'
  have hs0 : 0 ≤ s' := (cFactorInv_pos θ₀ y₀ ℓ hl₀ hℓ0 hℓ1 p).le
  have hlift : lift θ₀ (cMapInv θ₀ y₀ R₁ R₂ ℓ p) = s' * lift θ₀ p := by
    unfold cMapInv lift
    rw [add_sub_cancel_left]
    exact toReal_coe_cFactorInv_mul_lift θ₀ y₀ ℓ hR₁ hR₁π hl₀ hℓ0 hℓ1 p
  have hnorm : cNorm θ₀ y₀ R₁ R₂ (cMapInv θ₀ y₀ R₁ R₂ ℓ p) = profileInv (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p) := by
    have h1 : ‖(cMapInv θ₀ y₀ R₁ R₂ ℓ p).1 - θ₀‖ = s' * ‖p.1 - θ₀‖ := by
      rw [← abs_lift, hlift, abs_mul, abs_of_nonneg hs0, abs_lift]
    have h2 : |(cMapInv θ₀ y₀ R₁ R₂ ℓ p).2.1 - y₀| = s' * |p.2.1 - y₀| := by
      show |y₀ + s' * (p.2.1 - y₀) - y₀| = s' * |p.2.1 - y₀|
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs0]
    unfold cNorm
    rw [h1, h2, mul_div_assoc, mul_div_assoc, ← (monotone_mul_left_of_nonneg hs0).map_max]
    exact scaleInv_mul hl hl1 hN
  have hkey := scale_profileInv_mul_scaleInv hl hl1 hN
  have hfac : cFactor θ₀ y₀ R₁ R₂ ℓ (cMapInv θ₀ y₀ R₁ R₂ ℓ p) =
      scale (ℓ p.2.2) (profileInv (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p)) := by
    unfold cFactor
    rw [hnorm, cMapInv_snd_snd]
  unfold cMap
  rw [hfac, hlift, cMapInv_snd_snd]
  show (θ₀ + ((scale (ℓ p.2.2) (profileInv (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p)) * (s' * lift θ₀ p) : ℝ) :
      Real.Angle),
    y₀ + scale (ℓ p.2.2) (profileInv (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p)) * (y₀ + s' * (p.2.1 - y₀) - y₀),
    p.2.2) = p
  rw [add_sub_cancel_left, ← mul_assoc, ← mul_assoc, hs']
  unfold cFactorInv
  rw [hkey, one_mul, one_mul]
  unfold lift
  rw [Real.Angle.coe_toReal, add_sub_cancel, add_sub_cancel]

include hR₁ hR₁π in
/-- Continuity of a `(θ, y₁)`-scaling by a continuous factor equal to `1` outside the box. -/
theorem continuousAt_cMap_aux {F : Ambient → ℝ} (hF : Continuous F)
    (hF1 : ∀ q, 1 ≤ cNorm θ₀ y₀ R₁ R₂ q → F q = 1) (p : Ambient) :
    ContinuousAt (fun q : Ambient => (θ₀ + ((F q * lift θ₀ q : ℝ) : Real.Angle),
      y₀ + F q * (q.2.1 - y₀), q.2.2)) p := by
  by_cases hp : p.1 - θ₀ = π
  · have hN := one_lt_cNorm_of_antipode θ₀ y₀ hR₁ hR₁π (R₂ := R₂) hp
    have hev : (fun q : Ambient => (θ₀ + ((F q * lift θ₀ q : ℝ) : Real.Angle),
        y₀ + F q * (q.2.1 - y₀), q.2.2)) =ᶠ[𝓝 p] id := by
      have hopen : {q : Ambient | 1 < cNorm θ₀ y₀ R₁ R₂ q} ∈ 𝓝 p :=
        (continuous_cNorm θ₀ y₀ R₁ R₂).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hN)
      filter_upwards [hopen] with q hq
      show (θ₀ + ((F q * lift θ₀ q : ℝ) : Real.Angle), y₀ + F q * (q.2.1 - y₀), q.2.2) = q
      rw [hF1 q hq.le, one_mul, one_mul]
      unfold lift
      rw [Real.Angle.coe_toReal, add_sub_cancel, add_sub_cancel]
    exact continuousAt_id.congr hev.symm
  · have hsub : ContinuousAt (fun q : Ambient => q.1 - θ₀) p :=
      (continuous_fst.sub continuous_const).continuousAt
    have hlift : ContinuousAt (lift θ₀) p :=
      ContinuousAt.comp (f := fun q : Ambient => q.1 - θ₀) (continuousAt_toReal hp) hsub
    have hFc : ContinuousAt F p := hF.continuousAt
    refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ continuousAt_snd.snd)
    · exact continuousAt_const.add (Real.Angle.continuous_coe.continuousAt.comp (hFc.mul hlift))
    · exact continuousAt_const.add (hFc.mul (continuousAt_snd.fst.sub continuousAt_const))

include hℓ in
theorem continuous_cFactor : Continuous (cFactor θ₀ y₀ R₁ R₂ ℓ) :=
  continuous_scale₂.comp ((hℓ.comp continuous_snd.snd).prodMk (continuous_cNorm θ₀ y₀ R₁ R₂))

include hℓ hl₀ hℓ0 hℓ1 in
theorem continuous_cFactorInv : Continuous (cFactorInv θ₀ y₀ R₁ R₂ ℓ) := by
  have hpair : Continuous fun p : Ambient => (ℓ p.2.2, cNorm θ₀ y₀ R₁ R₂ p) :=
    (hℓ.comp continuous_snd.snd).prodMk (continuous_cNorm θ₀ y₀ R₁ R₂)
  exact continuousOn_scaleInv₂.comp_continuous hpair fun p => ⟨cℓ_pos ℓ hl₀ hℓ0 _, hℓ1 _⟩

include hR₁ hR₁π hℓ in
theorem continuous_cMap : Continuous (cMap θ₀ y₀ R₁ R₂ ℓ) :=
  continuous_iff_continuousAt.2 fun p =>
    continuousAt_cMap_aux θ₀ y₀ hR₁ hR₁π (continuous_cFactor θ₀ y₀ ℓ hℓ)
      (fun q hq => by unfold cFactor; exact scale_eq_one hq) p

include hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 in
theorem continuous_cMapInv : Continuous (cMapInv θ₀ y₀ R₁ R₂ ℓ) :=
  continuous_iff_continuousAt.2 fun p =>
    continuousAt_cMap_aux θ₀ y₀ hR₁ hR₁π (continuous_cFactorInv θ₀ y₀ ℓ hℓ hl₀ hℓ0 hℓ1)
      (fun q hq => by unfold cFactorInv; exact scaleInv_eq_one (hℓ1 _) hq) p

include hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1

omit hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 in
set_option linter.unusedVariables false in
/-- **The circle contraction** with variable factor `ℓ`: a homeomorphism of the model contracting the
`(θ, y₁)`-coordinates towards `(θ₀, y₀)` on the box `{‖θ - θ₀‖ < R₁, |y₁ - y₀| < R₂}` (`0 < R₁ < π`, `0 < R₂`),
fixing the plane `{θ = θ₀, y₁ = y₀}` pointwise and the identity where `ℓ w = 1`. The hypothesis `0 < R₂` is part
of the specification of the box (as for `boxShrink`), not of the formulas. -/
def circleContraction (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hR₂ : 0 < R₂) (hℓ : Continuous ℓ) (hl₀ : 0 < l₀)
    (hℓ0 : ∀ w, l₀ ≤ ℓ w) (hℓ1 : ∀ w, ℓ w ≤ 1) : Ambient ≃ₜ Ambient where
  toFun := cMap θ₀ y₀ R₁ R₂ ℓ
  invFun := cMapInv θ₀ y₀ R₁ R₂ ℓ
  left_inv := cMapInv_cMap θ₀ y₀ ℓ hR₁ hl₀ hℓ0 hℓ1
  right_inv := cMap_cMapInv θ₀ y₀ ℓ hR₁ hR₁π hl₀ hℓ0 hℓ1
  continuous_toFun := continuous_cMap θ₀ y₀ ℓ hR₁ hR₁π hℓ
  continuous_invFun := continuous_cMapInv θ₀ y₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1

theorem circleContraction_apply (p : Ambient) :
    circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p = cMap θ₀ y₀ R₁ R₂ ℓ p := rfl

theorem circleContraction_snd_snd (p : Ambient) :
    (circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p).2.2 = p.2.2 := rfl

/-- The identity outside the open box. -/
theorem circleContraction_apply_of_one_le {p : Ambient} (h : 1 ≤ cNorm θ₀ y₀ R₁ R₂ p) :
    circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p = p :=
  cMap_eq_self θ₀ y₀ ℓ h

/-- The identity where the factor is `1`. -/
theorem circleContraction_apply_of_eq_one {p : Ambient} (h : ℓ p.2.2 = 1) :
    circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p = p := by
  rw [circleContraction_apply]
  unfold cMap cFactor lift
  rw [h, scale_one, one_mul, one_mul, Real.Angle.coe_toReal, add_sub_cancel, add_sub_cancel]

/-- The plane `{θ = θ₀, y₁ = y₀}` is fixed pointwise. -/
theorem circleContraction_apply_of_mem_plane {p : Ambient} (h1 : p.1 = θ₀) (h2 : p.2.1 = y₀) :
    circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p = p := by
  rw [circleContraction_apply]
  unfold cMap lift
  rw [h1, h2, sub_self, sub_self, mul_zero, Real.Angle.toReal_zero, mul_zero, Real.Angle.coe_zero, add_zero,
    add_zero]
  exact Prod.ext h1.symm (Prod.ext h2.symm rfl)

theorem cNorm_circleContraction (p : Ambient) :
    cNorm θ₀ y₀ R₁ R₂ (circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p) =
      profile (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p) :=
  cNorm_cMap θ₀ y₀ ℓ hR₁ hl₀ hℓ0 hℓ1 p

omit hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 in
/-- On the inner half-box the factor is exactly `ℓ w`. -/
theorem cFactor_of_le_half {p : Ambient} (h : cNorm θ₀ y₀ R₁ R₂ p ≤ 1 / 2) :
    cFactor θ₀ y₀ R₁ R₂ ℓ p = ℓ p.2.2 := by
  unfold cFactor scale
  simp only [h, ↓reduceIte]

theorem lift_circleContraction (p : Ambient) :
    lift θ₀ (circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p) = cFactor θ₀ y₀ R₁ R₂ ℓ p * lift θ₀ p :=
  lift_cMap θ₀ y₀ ℓ hl₀ hℓ0 hℓ1 p

theorem snd_fst_circleContraction_sub (p : Ambient) :
    (circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p).2.1 - y₀ =
      cFactor θ₀ y₀ R₁ R₂ ℓ p * (p.2.1 - y₀) := by
  rw [circleContraction_apply]
  show y₀ + cFactor θ₀ y₀ R₁ R₂ ℓ p * (p.2.1 - y₀) - y₀ = _
  rw [add_sub_cancel_left]

/-- Points of a solid torus `solidTorus r` with `|y₀| ≤ r` stay in it (`y₁` moves towards `y₀`). -/
theorem circleContraction_mem_solidTorus {r : ℝ} (hy₀ : |y₀| ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p ∈ solidTorus r := by
  have hs0 : 0 ≤ cFactor θ₀ y₀ R₁ R₂ ℓ p := (cFactor_pos θ₀ y₀ ℓ hl₀ hℓ0 p).le
  have hs1 : cFactor θ₀ y₀ R₁ R₂ ℓ p ≤ 1 := cFactor_le_one θ₀ y₀ ℓ hℓ1 p
  set s := cFactor θ₀ y₀ R₁ R₂ ℓ p
  have hp' : max |p.2.1| ‖p.2.2‖ ≤ r := by
    have := hp; rwa [mem_solidTorus, Prod.norm_def, Real.norm_eq_abs] at this
  have hy₁ : |p.2.1| ≤ r := (le_max_left _ _).trans hp'
  have hw : ‖p.2.2‖ ≤ r := (le_max_right _ _).trans hp'
  show ‖(circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p).2‖ ≤ r
  rw [Prod.norm_def, Real.norm_eq_abs, circleContraction_snd_snd]
  refine max_le ?_ hw
  show |y₀ + s * (p.2.1 - y₀)| ≤ r
  calc |y₀ + s * (p.2.1 - y₀)| = |(1 - s) * y₀ + s * p.2.1| := by congr 1; ring
    _ ≤ |(1 - s) * y₀| + |s * p.2.1| := abs_add_le _ _
    _ = (1 - s) * |y₀| + s * |p.2.1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
    _ ≤ (1 - s) * r + s * r := add_le_add (mul_le_mul_of_nonneg_left hy₀ (by linarith))
        (mul_le_mul_of_nonneg_left hy₁ hs0)
    _ = r := by ring

/-- The identity outside `solidTorus r` when `r ≥ |y₀| + R₂` and the factor is `1` for `‖w‖ ≥ r`. -/
theorem circleContraction_apply_of_notMem_solidTorus {r : ℝ} (hr : |y₀| + R₂ ≤ r) (hℓr : ∀ w, r ≤ ‖w‖ → ℓ w = 1)
    {p : Ambient} (hp : p ∉ solidTorus r) : circleContraction θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 p = p := by
  have hn : r < ‖p.2‖ := lt_of_not_ge hp
  rw [Prod.norm_def, Real.norm_eq_abs] at hn
  rcases max_cases |p.2.1| ‖p.2.2‖ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hn
    refine circleContraction_apply_of_one_le θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 ?_
    refine le_max_of_le_right ?_
    rw [le_div_iff₀ hR₂, one_mul]
    have := abs_sub_abs_le_abs_sub p.2.1 y₀
    linarith
  · rw [h] at hn
    exact circleContraction_apply_of_eq_one θ₀ y₀ ℓ hR₁ hR₁π hR₂ hℓ hl₀ hℓ0 hℓ1 (hℓr _ hn.le)

end CircleContraction

end Poincare4D.BingShrinking.Whitehead

end
