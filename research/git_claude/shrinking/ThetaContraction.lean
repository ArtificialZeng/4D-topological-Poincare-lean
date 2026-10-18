import ScaleJoint

/-!
# Contraction of the circle coordinate with a variable factor

A homeomorphism of the model `Ambient = Real.Angle × ℝ × ℂ` that contracts only the circle coordinate `θ` towards
`θ₀` on the arc `{‖θ - θ₀‖ < R₁}` (`0 < R₁ < π`), by the piecewise-linear profile of `BoxShrink`, with a factor
`ℓ (y₁, w) ∈ [l₀, 1]` depending continuously on the fibre `(y₁, w)`, which is left unchanged. Used by the level model
of Theorem 7.4 (Freedman p. 423) to make the clasp region of the level-clasped loop arbitrarily short before the lift
and the twist; with a factor tapered in `y₁` and `‖w‖` the map is supported in the model solid torus. The proofs
follow `CircleContraction` with the level coordinate removed from the box norm.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

section ThetaContraction

variable (θ₀ : Real.Angle) (R₁ : ℝ) (ℓ : ℝ × ℂ → ℝ)

/-- The normalized circle distance to `θ₀`. -/
def tNorm (p : Ambient) : ℝ := ‖p.1 - θ₀‖ / R₁

theorem continuous_tNorm : Continuous (tNorm θ₀ R₁) :=
  (continuous_fst.sub continuous_const).norm.div_const _

/-- The contraction factor at `p`. -/
def tFactor (p : Ambient) : ℝ := scale (ℓ p.2) (tNorm θ₀ R₁ p)

/-- The inverse factor at `p`. -/
def tFactorInv (p : Ambient) : ℝ := scaleInv (ℓ p.2) (tNorm θ₀ R₁ p)

/-- The contraction: scale `lift θ` by `tFactor`, the fibre untouched. -/
def tMap (p : Ambient) : Ambient := (θ₀ + ((tFactor θ₀ R₁ ℓ p * lift θ₀ p : ℝ) : Real.Angle), p.2)

/-- The inverse: scale by `tFactorInv`. -/
def tMapInv (p : Ambient) : Ambient := (θ₀ + ((tFactorInv θ₀ R₁ ℓ p * lift θ₀ p : ℝ) : Real.Angle), p.2)

variable {R₁}

theorem tNorm_nonneg (hR₁ : 0 < R₁) (p : Ambient) : 0 ≤ tNorm θ₀ R₁ p := div_nonneg (norm_nonneg _) hR₁.le

theorem one_lt_tNorm_of_antipode (hR₁ : 0 < R₁) (hR₁π : R₁ < π) {p : Ambient} (hp : p.1 - θ₀ = π) :
    1 < tNorm θ₀ R₁ p := by
  have h : ‖p.1 - θ₀‖ = π := by
    rw [hp, norm_angle_eq_abs_toReal, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]
  unfold tNorm
  rw [h, lt_div_iff₀ hR₁, one_mul]
  exact hR₁π

/-- Scaling the lift by `s ∈ [0, 1]` scales the normalized distance by `s`. -/
theorem tNorm_scaled {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : Ambient) :
    tNorm θ₀ R₁ (θ₀ + ((s * lift θ₀ p : ℝ) : Real.Angle), p.2) = s * tNorm θ₀ R₁ p := by
  have h1 : ‖θ₀ + ((s * lift θ₀ p : ℝ) : Real.Angle) - θ₀‖ = s * ‖p.1 - θ₀‖ := by
    rw [norm_angle_eq_abs_toReal, add_sub_cancel_left, toReal_coe_mul_lift θ₀ hs0 hs1 p, abs_mul,
      abs_of_nonneg hs0, abs_lift]
  show ‖θ₀ + ((s * lift θ₀ p : ℝ) : Real.Angle) - θ₀‖ / R₁ = s * (‖p.1 - θ₀‖ / R₁)
  rw [h1, mul_div_assoc]

theorem tMap_eq_self {p : Ambient} (h : 1 ≤ tNorm θ₀ R₁ p) : tMap θ₀ R₁ ℓ p = p := by
  unfold tMap tFactor lift
  rw [scale_eq_one h, one_mul, Real.Angle.coe_toReal, add_sub_cancel]

variable (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hℓ : Continuous ℓ) {l₀ : ℝ} (hl₀ : 0 < l₀)
  (hℓ0 : ∀ y, l₀ ≤ ℓ y) (hℓ1 : ∀ y, ℓ y ≤ 1)

include hl₀ hℓ0 in
theorem tℓ_pos (y : ℝ × ℂ) : 0 < ℓ y := hl₀.trans_le (hℓ0 y)

include hl₀ hℓ0 in
theorem tFactor_pos (p : Ambient) : 0 < tFactor θ₀ R₁ ℓ p := scale_pos (tℓ_pos ℓ hl₀ hℓ0 _) _

include hℓ1 in
theorem tFactor_le_one (p : Ambient) : tFactor θ₀ R₁ ℓ p ≤ 1 := scale_le_one (hℓ1 _) _

include hl₀ hℓ0 hℓ1 in
theorem tFactorInv_pos (p : Ambient) : 0 < tFactorInv θ₀ R₁ ℓ p :=
  scaleInv_pos (tℓ_pos ℓ hl₀ hℓ0 _) (hℓ1 _) _

theorem tMapInv_eq_self (hℓ1 : ∀ y, ℓ y ≤ 1) {p : Ambient} (h : 1 ≤ tNorm θ₀ R₁ p) :
    tMapInv θ₀ R₁ ℓ p = p := by
  unfold tMapInv tFactorInv lift
  rw [scaleInv_eq_one (hℓ1 _) h, one_mul, Real.Angle.coe_toReal, add_sub_cancel]

theorem tMap_snd (p : Ambient) : (tMap θ₀ R₁ ℓ p).2 = p.2 := rfl

theorem tMapInv_snd (p : Ambient) : (tMapInv θ₀ R₁ ℓ p).2 = p.2 := rfl

include hR₁ hl₀ hℓ0 hℓ1 in
theorem tNorm_tMap (p : Ambient) : tNorm θ₀ R₁ (tMap θ₀ R₁ ℓ p) = profile (ℓ p.2) (tNorm θ₀ R₁ p) := by
  unfold tMap
  rw [tNorm_scaled θ₀ (tFactor_pos θ₀ ℓ hl₀ hℓ0 p).le (tFactor_le_one θ₀ ℓ hℓ1 p) p]
  exact scale_mul (tNorm_nonneg θ₀ hR₁ p)

include hl₀ hℓ0 hℓ1 in
theorem lift_tMap (p : Ambient) : lift θ₀ (tMap θ₀ R₁ ℓ p) = tFactor θ₀ R₁ ℓ p * lift θ₀ p := by
  unfold tMap lift
  rw [add_sub_cancel_left]
  exact toReal_coe_mul_lift θ₀ (tFactor_pos θ₀ ℓ hl₀ hℓ0 p).le (tFactor_le_one θ₀ ℓ hℓ1 p) p

include hR₁ hl₀ hℓ0 hℓ1 in
theorem tMapInv_tMap (p : Ambient) : tMapInv θ₀ R₁ ℓ (tMap θ₀ R₁ ℓ p) = p := by
  have hN : 0 ≤ tNorm θ₀ R₁ p := tNorm_nonneg θ₀ hR₁ p
  have hkey := scaleInv_profile_mul_scale (tℓ_pos ℓ hl₀ hℓ0 p.2) (hℓ1 p.2) hN
  have hfac : tFactorInv θ₀ R₁ ℓ (tMap θ₀ R₁ ℓ p) = scaleInv (ℓ p.2) (profile (ℓ p.2) (tNorm θ₀ R₁ p)) := by
    unfold tFactorInv
    rw [tNorm_tMap θ₀ ℓ hR₁ hl₀ hℓ0 hℓ1 p, tMap_snd]
  have hlift : lift θ₀ (tMap θ₀ R₁ ℓ p) = tFactor θ₀ R₁ ℓ p * lift θ₀ p := lift_tMap θ₀ ℓ hl₀ hℓ0 hℓ1 p
  unfold tMapInv
  rw [hfac, hlift, tMap_snd]
  show (θ₀ + ((scaleInv (ℓ p.2) (profile (ℓ p.2) (tNorm θ₀ R₁ p)) * (tFactor θ₀ R₁ ℓ p * lift θ₀ p) : ℝ) :
      Real.Angle), p.2) = p
  rw [← mul_assoc]
  unfold tFactor
  rw [hkey, one_mul]
  unfold lift
  rw [Real.Angle.coe_toReal, add_sub_cancel]

include hR₁ hR₁π hl₀ hℓ0 hℓ1 in
/-- The expanded lift stays in `(-π, π]` when `R₁ < π`. -/
theorem toReal_coe_tFactorInv_mul_lift (p : Ambient) :
    ((tFactorInv θ₀ R₁ ℓ p * lift θ₀ p : ℝ) : Real.Angle).toReal = tFactorInv θ₀ R₁ ℓ p * lift θ₀ p := by
  rw [Real.Angle.toReal_coe_eq_self_iff]
  have hl := tℓ_pos ℓ hl₀ hℓ0 p.2
  have hl1 := hℓ1 p.2
  rcases le_or_gt (tNorm θ₀ R₁ p) 1 with hN | hN
  · have hs0 : 0 ≤ tFactorInv θ₀ R₁ ℓ p := (tFactorInv_pos θ₀ ℓ hl₀ hℓ0 hℓ1 p).le
    have hn : ‖p.1 - θ₀‖ = tNorm θ₀ R₁ p * R₁ := by
      unfold tNorm
      rw [div_mul_cancel₀ _ hR₁.ne']
    have hb : |tFactorInv θ₀ R₁ ℓ p * lift θ₀ p| ≤ R₁ := by
      rw [abs_mul, abs_of_nonneg hs0, abs_lift, hn, ← mul_assoc]
      calc tFactorInv θ₀ R₁ ℓ p * tNorm θ₀ R₁ p * R₁ = profileInv (ℓ p.2) (tNorm θ₀ R₁ p) * R₁ := by
            unfold tFactorInv
            rw [scaleInv_mul hl hl1 (tNorm_nonneg θ₀ hR₁ p)]
        _ ≤ 1 * R₁ := mul_le_mul_of_nonneg_right (profileInv_le_one hl hl1 hN) hR₁.le
        _ = R₁ := one_mul _
    have := abs_le.1 hb
    constructor <;> linarith
  · unfold tFactorInv
    rw [scaleInv_eq_one hl1 hN.le, one_mul]
    exact ⟨Real.Angle.neg_pi_lt_toReal _, Real.Angle.toReal_le_pi _⟩

include hR₁ hR₁π hl₀ hℓ0 hℓ1 in
theorem tMap_tMapInv (p : Ambient) : tMap θ₀ R₁ ℓ (tMapInv θ₀ R₁ ℓ p) = p := by
  have hN : 0 ≤ tNorm θ₀ R₁ p := tNorm_nonneg θ₀ hR₁ p
  have hl := tℓ_pos ℓ hl₀ hℓ0 p.2
  have hl1 := hℓ1 p.2
  set s' := tFactorInv θ₀ R₁ ℓ p with hs'
  have hs0 : 0 ≤ s' := (tFactorInv_pos θ₀ ℓ hl₀ hℓ0 hℓ1 p).le
  have hlift : lift θ₀ (tMapInv θ₀ R₁ ℓ p) = s' * lift θ₀ p := by
    unfold tMapInv lift
    rw [add_sub_cancel_left]
    exact toReal_coe_tFactorInv_mul_lift θ₀ ℓ hR₁ hR₁π hl₀ hℓ0 hℓ1 p
  have hnorm : tNorm θ₀ R₁ (tMapInv θ₀ R₁ ℓ p) = profileInv (ℓ p.2) (tNorm θ₀ R₁ p) := by
    have h1 : ‖(tMapInv θ₀ R₁ ℓ p).1 - θ₀‖ = s' * ‖p.1 - θ₀‖ := by
      rw [← abs_lift, hlift, abs_mul, abs_of_nonneg hs0, abs_lift]
    unfold tNorm
    rw [h1, mul_div_assoc]
    exact scaleInv_mul hl hl1 hN
  have hkey := scale_profileInv_mul_scaleInv hl hl1 hN
  have hfac : tFactor θ₀ R₁ ℓ (tMapInv θ₀ R₁ ℓ p) = scale (ℓ p.2) (profileInv (ℓ p.2) (tNorm θ₀ R₁ p)) := by
    unfold tFactor
    rw [hnorm, tMapInv_snd]
  unfold tMap
  rw [hfac, hlift, tMapInv_snd]
  show (θ₀ + ((scale (ℓ p.2) (profileInv (ℓ p.2) (tNorm θ₀ R₁ p)) * (s' * lift θ₀ p) : ℝ) : Real.Angle),
    p.2) = p
  rw [← mul_assoc, hs']
  unfold tFactorInv
  rw [hkey, one_mul]
  unfold lift
  rw [Real.Angle.coe_toReal, add_sub_cancel]

include hR₁ hR₁π in
/-- Continuity of a circle scaling by a continuous factor equal to `1` outside the arc. -/
theorem continuousAt_tMap_aux {F : Ambient → ℝ} (hF : Continuous F)
    (hF1 : ∀ q, 1 ≤ tNorm θ₀ R₁ q → F q = 1) (p : Ambient) :
    ContinuousAt (fun q : Ambient => (θ₀ + ((F q * lift θ₀ q : ℝ) : Real.Angle), q.2)) p := by
  by_cases hp : p.1 - θ₀ = π
  · have hN := one_lt_tNorm_of_antipode θ₀ hR₁ hR₁π hp
    have hev : (fun q : Ambient => (θ₀ + ((F q * lift θ₀ q : ℝ) : Real.Angle), q.2)) =ᶠ[𝓝 p] id := by
      have hopen : {q : Ambient | 1 < tNorm θ₀ R₁ q} ∈ 𝓝 p :=
        (continuous_tNorm θ₀ R₁).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hN)
      filter_upwards [hopen] with q hq
      show (θ₀ + ((F q * lift θ₀ q : ℝ) : Real.Angle), q.2) = q
      rw [hF1 q hq.le, one_mul]
      unfold lift
      rw [Real.Angle.coe_toReal, add_sub_cancel]
    exact continuousAt_id.congr hev.symm
  · have hsub : ContinuousAt (fun q : Ambient => q.1 - θ₀) p :=
      (continuous_fst.sub continuous_const).continuousAt
    have hlift : ContinuousAt (lift θ₀) p :=
      ContinuousAt.comp (f := fun q : Ambient => q.1 - θ₀) (continuousAt_toReal hp) hsub
    have hFc : ContinuousAt F p := hF.continuousAt
    exact ContinuousAt.prodMk
      (continuousAt_const.add (Real.Angle.continuous_coe.continuousAt.comp (hFc.mul hlift))) continuousAt_snd

include hℓ in
theorem continuous_tFactor : Continuous (tFactor θ₀ R₁ ℓ) :=
  continuous_scale₂.comp ((hℓ.comp continuous_snd).prodMk (continuous_tNorm θ₀ R₁))

include hℓ hl₀ hℓ0 hℓ1 in
theorem continuous_tFactorInv : Continuous (tFactorInv θ₀ R₁ ℓ) := by
  have hpair : Continuous fun p : Ambient => (ℓ p.2, tNorm θ₀ R₁ p) :=
    (hℓ.comp continuous_snd).prodMk (continuous_tNorm θ₀ R₁)
  exact continuousOn_scaleInv₂.comp_continuous hpair fun p => ⟨tℓ_pos ℓ hl₀ hℓ0 _, hℓ1 _⟩

include hR₁ hR₁π hℓ in
theorem continuous_tMap : Continuous (tMap θ₀ R₁ ℓ) :=
  continuous_iff_continuousAt.2 fun p =>
    continuousAt_tMap_aux θ₀ hR₁ hR₁π (continuous_tFactor θ₀ ℓ hℓ)
      (fun q hq => by unfold tFactor; exact scale_eq_one hq) p

include hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 in
theorem continuous_tMapInv : Continuous (tMapInv θ₀ R₁ ℓ) :=
  continuous_iff_continuousAt.2 fun p =>
    continuousAt_tMap_aux θ₀ hR₁ hR₁π (continuous_tFactorInv θ₀ ℓ hℓ hl₀ hℓ0 hℓ1)
      (fun q hq => by unfold tFactorInv; exact scaleInv_eq_one (hℓ1 _) hq) p

include hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1

omit hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 in
/-- **The circle-coordinate contraction** with variable factor `ℓ`: contracts `θ` towards `θ₀` on the arc
`{‖θ - θ₀‖ < R₁}` (`0 < R₁ < π`), the fibre `(y₁, w)` unchanged, the identity where `ℓ (y₁, w) = 1`. -/
def thetaContraction (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hℓ : Continuous ℓ) (hl₀ : 0 < l₀)
    (hℓ0 : ∀ y, l₀ ≤ ℓ y) (hℓ1 : ∀ y, ℓ y ≤ 1) : Ambient ≃ₜ Ambient where
  toFun := tMap θ₀ R₁ ℓ
  invFun := tMapInv θ₀ R₁ ℓ
  left_inv := tMapInv_tMap θ₀ ℓ hR₁ hl₀ hℓ0 hℓ1
  right_inv := tMap_tMapInv θ₀ ℓ hR₁ hR₁π hl₀ hℓ0 hℓ1
  continuous_toFun := continuous_tMap θ₀ ℓ hR₁ hR₁π hℓ
  continuous_invFun := continuous_tMapInv θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1

theorem thetaContraction_apply (p : Ambient) :
    thetaContraction θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 p = tMap θ₀ R₁ ℓ p := rfl

theorem thetaContraction_snd (p : Ambient) : (thetaContraction θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 p).2 = p.2 := rfl

/-- The identity outside the open arc. -/
theorem thetaContraction_apply_of_one_le {p : Ambient} (h : 1 ≤ tNorm θ₀ R₁ p) :
    thetaContraction θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 p = p :=
  tMap_eq_self θ₀ ℓ h

/-- The identity where the factor is `1`. -/
theorem thetaContraction_apply_of_eq_one {p : Ambient} (h : ℓ p.2 = 1) :
    thetaContraction θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 p = p := by
  rw [thetaContraction_apply]
  unfold tMap tFactor lift
  rw [h, scale_one, one_mul, Real.Angle.coe_toReal, add_sub_cancel]

theorem tNorm_thetaContraction (p : Ambient) :
    tNorm θ₀ R₁ (thetaContraction θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 p) = profile (ℓ p.2) (tNorm θ₀ R₁ p) :=
  tNorm_tMap θ₀ ℓ hR₁ hl₀ hℓ0 hℓ1 p

theorem lift_thetaContraction (p : Ambient) :
    lift θ₀ (thetaContraction θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 p) = tFactor θ₀ R₁ ℓ p * lift θ₀ p :=
  lift_tMap θ₀ ℓ hl₀ hℓ0 hℓ1 p

omit hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 in
/-- On the inner half arc the factor is exactly `ℓ (y₁, w)`. -/
theorem tFactor_of_le_half {p : Ambient} (h : tNorm θ₀ R₁ p ≤ 1 / 2) : tFactor θ₀ R₁ ℓ p = ℓ p.2 := by
  unfold tFactor scale
  simp only [h, ↓reduceIte]

end ThetaContraction

/-- Above the inner half the profile exceeds `l / 2`. -/
theorem lt_profile_of_half_lt {l r : ℝ} (hl1 : l ≤ 1) (h : 1 / 2 < r) : l / 2 < profile l r := by
  rcases le_or_gt r 1 with h1 | h1
  · rw [profile_of_mid h h1]
    have := mul_pos (show (0 : ℝ) < 2 - l by linarith) (show (0 : ℝ) < r - 1 / 2 by linarith)
    linarith
  · rw [profile_of_one_lt h1]
    linarith

section ThetaContractionIter

variable (θ₀ : Real.Angle) {R₁ : ℝ} (ℓ : ℝ × ℂ → ℝ) (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hℓ : Continuous ℓ)
  {l₀ : ℝ} (hl₀ : 0 < l₀) (hℓ0 : ∀ y, l₀ ≤ ℓ y) (hℓ1 : ∀ y, ℓ y ≤ 1)

/-- Iterates of the circle-coordinate contraction. -/
def thetaContractionIter (k : ℕ) : Ambient ≃ₜ Ambient :=
  Nat.rec (Homeomorph.refl Ambient) (fun _ h => h.trans (thetaContraction θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1)) k

theorem thetaContractionIter_succ_apply (k : ℕ) (p : Ambient) :
    thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 (k + 1) p =
      thetaContraction θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p) :=
  rfl

theorem thetaContractionIter_snd (k : ℕ) (p : Ambient) :
    (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p).2 = p.2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [thetaContractionIter_succ_apply, thetaContraction_snd, ih]

theorem thetaContractionIter_apply_of_eq_one (k : ℕ) {p : Ambient} (h : ℓ p.2 = 1) :
    thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p = p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [thetaContractionIter_succ_apply, ih, thetaContraction_apply_of_eq_one θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 h]

theorem thetaContractionIter_apply_of_one_le (k : ℕ) {p : Ambient} (h : 1 ≤ tNorm θ₀ R₁ p) :
    thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p = p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [thetaContractionIter_succ_apply, ih, thetaContraction_apply_of_one_le θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 h]

/-- On the inner half arc, where the factor is `l`, the `k`-th iterate multiplies the lift by `l ^ k`. -/
theorem lift_thetaContractionIter_of_le_half {l : ℝ} {p : Ambient} (hlp : ℓ p.2 = l)
    (hp : tNorm θ₀ R₁ p ≤ 1 / 2) (k : ℕ) :
    lift θ₀ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p) = l ^ k * lift θ₀ p ∧
      tNorm θ₀ R₁ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p) = l ^ k * tNorm θ₀ R₁ p := by
  have hl0 : 0 ≤ l := hlp ▸ (tℓ_pos ℓ hl₀ hℓ0 p.2).le
  have hl1 : l ≤ 1 := hlp ▸ hℓ1 p.2
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hq : tNorm θ₀ R₁ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p) ≤ 1 / 2 := by
      rw [h2]
      exact (mul_le_of_le_one_left (tNorm_nonneg θ₀ hR₁ p) (pow_le_one₀ hl0 hl1)).trans hp
    have hsnd : ℓ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p).2 = l := by
      rw [thetaContractionIter_snd]; exact hlp
    rw [thetaContractionIter_succ_apply, lift_thetaContraction, tNorm_thetaContraction,
      tFactor_of_le_half θ₀ ℓ hq, hsnd, h1, profile_of_le_half hq, h2, pow_succ]
    constructor <;> ring

/-- Conversely, a point whose `k`-th iterate lies within `l ^ k * c` (`c ≤ 1/2`) came from within `c`. -/
theorem tNorm_le_of_thetaContractionIter {l c : ℝ} {p : Ambient} (hlp : ℓ p.2 = l) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    (k : ℕ)
    (h : tNorm θ₀ R₁ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p) ≤ l ^ k * c) :
    tNorm θ₀ R₁ p ≤ c := by
  have hl : 0 < l := hlp ▸ tℓ_pos ℓ hl₀ hℓ0 p.2
  have hl1 : l ≤ 1 := hlp ▸ hℓ1 p.2
  induction k with
  | zero =>
    have h' : tNorm θ₀ R₁ p ≤ l ^ 0 * c := h
    rwa [pow_zero, one_mul] at h'
  | succ k ih =>
    apply ih
    have hlq : ℓ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p).2 = l := by
      rw [thetaContractionIter_snd]; exact hlp
    rw [thetaContractionIter_succ_apply, tNorm_thetaContraction, hlq] at h
    have hlk : l ^ (k + 1) * c ≤ l / 2 := by
      have h1 : l ^ k ≤ 1 := pow_le_one₀ hl.le hl1
      calc l ^ (k + 1) * c = l * (l ^ k * c) := by ring
        _ ≤ l * (1 * (1 / 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h1 hc hc0 zero_le_one) hl.le
        _ = l / 2 := by ring
    have hq : tNorm θ₀ R₁ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p) ≤ 1 / 2 := by
      by_contra hq
      have := lt_profile_of_half_lt hl1 (lt_of_not_ge hq)
      linarith
    rw [profile_of_le_half hq] at h
    have h' : l * tNorm θ₀ R₁ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p) ≤ l * (l ^ k * c) := by
      calc _ ≤ l ^ (k + 1) * c := h
        _ = l * (l ^ k * c) := by ring
    exact le_of_mul_le_mul_left h' hl

end ThetaContractionIter

end Poincare4D.BingShrinking.Whitehead
