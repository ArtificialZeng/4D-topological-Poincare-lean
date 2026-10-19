import WhiteheadBoundaryParametrization

/-!
# The proposed zero-framed longitude of the original Whitehead tube against the spanning chain

Packet `claude-twisted-longitude` (integration `e3ba973b`), formalizing claim `9763771d` / `f0e020be`; a sibling of
packet `d8c3d02c` (receipts 35–36). The longitude
analysed is `u ↦ tubeChart (u, (u.toCircle : ℂ)^2)`, which is literally the `ζ = 1` longitude of Codex's
`sourceDehnTwist2` reparametrization (`twistPhase u = u.toCircle²`). No twist library is re-implemented, and the
original chart, the spanning map and the frozen CP2 are unchanged.

* `twistedLongitude_eq_spanMap_iff`: over every source angle and every capsule parameter, the coincidences are EXACTLY
  four:
  - the two hook tips at `cA` and `cB`, displaced to `t = ±4·wtr·sin(2c)`;
  - two cap crossings at `σ = 3π/2` (hook A, real sheet) and `σ = 5π/2` (hook B, imaginary sheet), where `sin 2σ = 0`
    and `cos 2σ = -1` shrink the hook to `1/4 - wtr`.

  On the arcs the twisted frame angle stays off the inward direction: on arc I it lies in the right half-plane, and on
  arc III it misses the third quadrant.
* `twist_tip_signs`: actual `HasDerivAt` certificates give the local signs `+1, +1, -1, -1`, so the algebraic count is 0.
  This is the zero-framing counterpart of the original `|count| = 2`.

Not claimed: the classical linking/intersection theorem, any framing integer, chirality, or adoption of a corrected
target.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead.TwistedLongitude

open Set Metric Real

/-! ### The twisted source point and the twisted longitude -/

/-- The twisted transverse source point `ζ(σ) = e^{2iσ}`. -/
def zetaT (σ : ℝ) : ℂ := Complex.exp (((2 * σ : ℝ) : ℂ) * Complex.I)

theorem toCircle_sq (σ : ℝ) : (((σ : Real.Angle).toCircle : ℂ)) ^ 2 = zetaT σ := by
  rw [Real.Angle.toCircle_coe, Circle.coe_exp, ← Complex.exp_nat_mul]
  unfold zetaT
  congr 1
  push_cast
  ring

/-- The longitude `u ↦ tubeChart (u, u.toCircle²)`. -/
def twistedLongitude (u : Real.Angle) : Real.Angle × ℂ := tubeChart (u, ((u.toCircle : ℂ)) ^ 2)

theorem twistedLongitude_coe (σ : ℝ) :
    twistedLongitude (σ : Real.Angle) = tubeChart ((σ : Real.Angle), zetaT σ) := by
  unfold twistedLongitude
  rw [toCircle_sq]

theorem zetaT_re (σ : ℝ) : (zetaT σ).re = Real.cos (2 * σ) := Complex.exp_ofReal_mul_I_re _
theorem zetaT_im (σ : ℝ) : (zetaT σ).im = Real.sin (2 * σ) := Complex.exp_ofReal_mul_I_im _

theorem norm_zetaT (σ : ℝ) : ‖zetaT σ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The twisted hook radius. -/
def dT (σ : ℝ) : ℝ := 1 / 4 + wtr * Real.cos (2 * σ)

theorem dT_pos (σ : ℝ) : 0 < dT σ := by
  unfold dT wtr
  nlinarith [Real.neg_one_le_cos (2 * σ)]

theorem dT_le (σ : ℝ) : dT σ ≤ lonD := by
  unfold dT lonD
  nlinarith [Real.cos_le_one (2 * σ), wtr_pos']

/-! ### Piece formulas -/

theorem frame_false (α σ : ℝ) :
    (wtr : ℂ) * frameMap α false (zetaT σ) = (wtr : ℂ) * Complex.exp (((α + 2 * σ : ℝ) : ℂ) * Complex.I) := by
  unfold frameMap zetaT
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem frame_arcIII (θ σ : ℝ) :
    WIII θ + (wtr : ℂ) * frameMap (AIII θ) true (zetaT σ) =
      -WI θ - (wtr : ℂ) * Complex.exp (((AI θ - 2 * σ : ℝ) : ℂ) * Complex.I) := by
  unfold frameMap zetaT WIII AIII
  simp only [↓reduceIte]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : (((π + AI θ : ℝ)) : ℂ) * Complex.I + (starRingEnd ℂ) (((2 * σ : ℝ) : ℂ) * Complex.I) =
      (π : ℂ) * Complex.I + (((AI θ - 2 * σ : ℝ)) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem tw_arcI {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) :
    twistedLongitude (σ : Real.Angle) = ((ΘI σ : Real.Angle),
      WI (ΘI σ) + (wtr : ℂ) * Complex.exp (((AI (ΘI σ) + 2 * σ : ℝ) : ℂ) * Complex.I)) := by
  have hp := pi_gt'
  rw [twistedLongitude_coe, tubeChart_apply]
  rcases le_or_gt σ mI with h | h
  · rw [tubeF_Ia (p := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl h1 h,
      pIa_apply (x := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl
        (by rw [cIa_eq]; unfold sW4 at h1; linarith) (by rw [cIa_eq]; unfold mI at h; linarith)]
    simp only [arcMap, frame_false]
  · rw [tubeF_Ib (p := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl h h2,
      pIb_apply (x := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl
        (by rw [cIb_eq]; unfold mI at h; linarith) (by rw [cIb_eq]; unfold sW1 at h2; linarith)]
    simp only [arcMap, frame_false]

theorem tw_arcIII {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) :
    twistedLongitude (σ : Real.Angle) = ((ΘIII σ : Real.Angle),
      -WI (ΘIII σ) - (wtr : ℂ) * Complex.exp (((AI (ΘIII σ) - 2 * σ : ℝ) : ℂ) * Complex.I)) := by
  have hp := pi_gt'
  rw [twistedLongitude_coe, tubeChart_apply]
  rcases le_or_gt σ mIII with h | h
  · rw [tubeF_IIIa (p := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl h1 h,
      pIIIa_apply (x := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl
        (by rw [cIIIa_eq]; unfold sW2 at h1; linarith) (by rw [cIIIa_eq]; unfold mIII at h; linarith)]
    simp only [arcMap, frame_arcIII]
  · rw [tubeF_IIIb (p := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl h h2,
      pIIIb_apply (x := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl
        (by rw [cIIIb_eq]; unfold mIII at h; linarith) (by rw [cIIIb_eq]; unfold sW3 at h2; linarith)]
    simp only [arcMap, frame_arcIII]

theorem tw_hookA {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) :
    twistedLongitude (σ : Real.Angle) =
      (((θA + wtε * (dT σ * Real.cos (φA σ)) : ℝ) : Real.Angle),
        ((dT σ * Real.sin (φA σ) : ℝ) : ℂ) + ((wtr * Real.sin (2 * σ) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨hc1, hc2⟩ := abs_sub_cA_le h1 h2
  rw [twistedLongitude_coe, tubeChart_apply, tubeF_HA (p := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl h1 h2,
    pHA_apply (x := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl hc1 hc2]
  refine Prod.ext ?_ ?_
  · show (θA : Real.Angle) + ((wtε * ((1 / 4 + wtr * (zetaT σ).re) * Real.cos (φA σ)) : ℝ) : Real.Angle) = _
    rw [zetaT_re, ← Real.Angle.coe_add]
    rfl
  · show (((1 / 4 + wtr * (zetaT σ).re) * Real.sin (φA σ) : ℝ) : ℂ) + ((wtr * (zetaT σ).im : ℝ) : ℂ) * Complex.I = _
    rw [zetaT_re, zetaT_im]
    rfl

theorem tw_hookB {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) :
    twistedLongitude (σ : Real.Angle) =
      (((θB - wtε * (dT σ * Real.cos (φB σ)) : ℝ) : Real.Angle),
        ((dT σ * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I - ((wtr * Real.sin (2 * σ) : ℝ) : ℂ)) := by
  obtain ⟨hc1, hc2⟩ := abs_sub_cB_le h1 h2
  rw [twistedLongitude_coe, tubeChart_apply, tubeF_HB (p := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl h1 h2,
    pHB_apply (x := ((σ : Real.Angle), zetaT σ)) (s := σ) rfl hc1 hc2]
  refine Prod.ext ?_ ?_
  · show (θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * (zetaT σ).re) * Real.cos (φB σ)) : ℝ) : Real.Angle) = _
    rw [zetaT_re, ← Real.Angle.coe_add]
    congr 1
    unfold dT
    ring
  · show (((1 / 4 + wtr * (zetaT σ).re) * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I - ((wtr * (zetaT σ).im : ℝ) : ℂ) = _
    rw [zetaT_re, zetaT_im]
    rfl

/-! ### The arcs: the twisted frame angle stays off the inward direction -/

theorem clamp01_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

theorem AI_mid {θ : ℝ} (h1 : 1 / 2 ≤ θ) (h2 : θ ≤ 1) : AI θ = π * (1 - θ) := by
  unfold AI
  rw [clamp01_eq_self (by linarith) (by linarith)]
  ring

theorem kapS_mem (θ : ℝ) : 0 ≤ kapS θ ∧ kapS θ ≤ 1 := ⟨clamp01_nonneg _, clamp01_le_one _⟩

/-- On arc I the twisted frame angle lies in the right half-plane modulo `2π`. -/
theorem arcI_twist_cos_pos {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) : 0 < Real.cos (AI (ΘI σ) + 2 * σ) := by
  have hp := pi_gt'
  have ht : 2 * σ = (ΘI σ + 3 * π - 3 / 4) / 2 := by unfold ΘI; ring
  obtain ⟨hθ1, hθ2⟩ := ΘI_bounds h1 h2
  have key : -(π / 2) < AI (ΘI σ) + 2 * σ - 2 * π ∧ AI (ΘI σ) + 2 * σ - 2 * π < π / 2 := by
    rcases le_or_gt (ΘI σ) (1 / 2) with ha | ha
    · rw [AI_of_le ha, ht]
      constructor <;> linarith
    rcases le_or_gt (ΘI σ) 1 with hb | hb
    · rw [AI_mid ha.le hb, ht]
      have hq : 0 < π - 1 / 2 := by linarith
      have hm1 : ΘI σ * (π - 1 / 2) ≤ 1 * (π - 1 / 2) := mul_le_mul_of_nonneg_right hb hq.le
      have hm2 : 0 < ΘI σ * (π - 1 / 2) := mul_pos (by linarith) hq
      constructor <;> nlinarith
    · rw [AI_of_ge hb.le, ht]
      unfold sW1 at h2
      constructor <;> linarith
  have h := Real.cos_pos_of_mem_Ioo ⟨key.1, key.2⟩
  rwa [Real.cos_sub_two_pi] at h

/-- On arc III the twisted frame angle avoids the third quadrant modulo `2π`. -/
theorem arcIII_twist_pos {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) :
    0 < Real.cos (AI (ΘIII σ) - 2 * σ) ∨ 0 < Real.sin (AI (ΘIII σ) - 2 * σ) := by
  have hp := pi_gt'
  have ht : 2 * σ = (9 * π - 3 / 4 - ΘIII σ) / 2 := by unfold ΘIII; ring
  obtain ⟨hθ1, hθ2⟩ := ΘIII_bounds h1 h2
  have key : -(π / 2) < AI (ΘIII σ) - 2 * σ + 4 * π ∧ AI (ΘIII σ) - 2 * σ + 4 * π < π := by
    rcases le_or_gt (ΘIII σ) (1 / 2) with ha | ha
    · rw [AI_of_le ha, ht]
      constructor <;> linarith
    rcases le_or_gt (ΘIII σ) 1 with hb | hb
    · rw [AI_mid ha.le hb, ht]
      have hq : 0 < π - 1 / 2 := by linarith
      have hm1 : ΘIII σ * (π - 1 / 2) ≤ 1 * (π - 1 / 2) := mul_le_mul_of_nonneg_right hb hq.le
      have hm2 : (1 / 2) * (π - 1 / 2) < ΘIII σ * (π - 1 / 2) := mul_lt_mul_of_pos_right ha hq
      constructor <;> nlinarith
    · rw [AI_of_ge hb.le, ht]
      constructor <;> linarith
  have hc : Real.cos (AI (ΘIII σ) - 2 * σ) = Real.cos (AI (ΘIII σ) - 2 * σ + 4 * π) := by
    rw [show AI (ΘIII σ) - 2 * σ + 4 * π = (AI (ΘIII σ) - 2 * σ + 2 * π) + 2 * π by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hs : Real.sin (AI (ΘIII σ) - 2 * σ) = Real.sin (AI (ΘIII σ) - 2 * σ + 4 * π) := by
    rw [show AI (ΘIII σ) - 2 * σ + 4 * π = (AI (ΘIII σ) - 2 * σ + 2 * π) + 2 * π by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  rcases lt_or_ge (AI (ΘIII σ) - 2 * σ + 4 * π) (π / 2) with h | h
  · left
    rw [hc]
    exact Real.cos_pos_of_mem_Ioo ⟨key.1, h⟩
  · right
    rw [hs]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) key.2

/-- Arc I of the twisted longitude misses the whole spanning chain. -/
theorem tw_arcI_ne {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) {p : ℝ × ℝ} (hp : p ∈ spanDomain) :
    twistedLongitude (σ : Real.Angle) ≠ spanMap p := by
  intro he
  obtain ⟨s, t⟩ := p
  have hpi := pi_gt'
  obtain ⟨hθ1, hθ2⟩ := ΘI_bounds h1 h2
  obtain ⟨htt, -, -⟩ := mem_spanDomain.1 hp
  obtain ⟨hs1, hs2⟩ := spanDomain_bounds hp
  change -(1 / 8) ≤ s at hs1
  change s ≤ 2 * π + 1 / 8 at hs2
  change |t| ≤ 1 at htt
  have ht1 := (abs_le.1 htt).2
  rw [tw_arcI h1 h2, spanMap_apply] at he
  have he1 : ((ΘI σ : ℝ) : Real.Angle) = ((s : ℝ) : Real.Angle) := congrArg Prod.fst he
  have he2 : (t : ℂ) * WI s =
      WI (ΘI σ) + (wtr : ℂ) * Complex.exp (((AI (ΘI σ) + 2 * σ : ℝ) : ℂ) * Complex.I) :=
    (congrArg Prod.snd he).symm
  have hw := wtr_pos'
  have hcl := Real.neg_one_le_cos (2 * σ)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he1
  rcases int_mem_of_abs_lt hk (by linarith) (by linarith) with rfl | rfl | rfl
  · push_cast at hk
    have hs : s = ΘI σ + 2 * π := by linarith
    rw [hs, WI_of_ge (by linarith), WI_of_le (by linarith), AI_of_le (by linarith)] at he2
    have him := congrArg Complex.im he2
    simp only [lq, liq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_re,
      Complex.I_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re] at him
    rw [show π / 2 + 2 * σ = 2 * σ + π / 2 by ring, Real.sin_add_pi_div_two] at him
    unfold wtr at hw him
    nlinarith
  · push_cast at hk
    have hs : s = ΘI σ := by linarith
    rw [hs] at he2
    have hre := congrArg Complex.re he2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re] at hre
    rw [WI_re] at hre
    have hcos := arcI_twist_cos_pos h1 h2
    have hk0 := (kapS_mem (ΘI σ)).1
    have : (t - 1) * (kapS (ΘI σ) / 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith [mul_pos hw hcos]
  · push_cast at hk
    have hs : s = ΘI σ - 2 * π := by linarith
    rw [hs, WI_of_le (by linarith), WI_of_ge (by linarith), AI_of_ge (by linarith)] at he2
    have hre := congrArg Complex.re he2
    simp only [lq, liq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re,
      Complex.I_im, Complex.exp_ofReal_mul_I_re, zero_add] at hre
    unfold wtr at hw hre
    nlinarith

/-- Arc III of the twisted longitude misses the whole spanning chain. -/
theorem tw_arcIII_ne {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) {p : ℝ × ℝ} (hp : p ∈ spanDomain) :
    twistedLongitude (σ : Real.Angle) ≠ spanMap p := by
  intro he
  obtain ⟨s, t⟩ := p
  have hpi := pi_gt'
  obtain ⟨hθ1, hθ2⟩ := ΘIII_bounds h1 h2
  obtain ⟨htt, -, -⟩ := mem_spanDomain.1 hp
  obtain ⟨hs1, hs2⟩ := spanDomain_bounds hp
  change -(1 / 8) ≤ s at hs1
  change s ≤ 2 * π + 1 / 8 at hs2
  change |t| ≤ 1 at htt
  have ht1 := (abs_le.1 htt).1
  rw [tw_arcIII h1 h2, spanMap_apply] at he
  have he1 : ((ΘIII σ : ℝ) : Real.Angle) = ((s : ℝ) : Real.Angle) := congrArg Prod.fst he
  have he2 : (t : ℂ) * WI s =
      -WI (ΘIII σ) - (wtr : ℂ) * Complex.exp (((AI (ΘIII σ) - 2 * σ : ℝ) : ℂ) * Complex.I) :=
    (congrArg Prod.snd he).symm
  have hw := wtr_pos'
  have hcl := Real.neg_one_le_cos (2 * σ)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he1
  rcases int_mem_of_abs_lt hk (by linarith) (by linarith) with rfl | rfl | rfl
  · push_cast at hk
    have hs : s = ΘIII σ + 2 * π := by linarith
    rw [hs, WI_of_ge (by linarith), WI_of_le (by linarith), AI_of_le (by linarith)] at he2
    have him := congrArg Complex.im he2
    simp only [lq, liq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re] at him
    rw [show π / 2 - 2 * σ = -(2 * σ) + π / 2 by ring, Real.sin_add_pi_div_two, Real.cos_neg] at him
    unfold wtr at hw him
    nlinarith
  · push_cast at hk
    have hs : s = ΘIII σ := by linarith
    rw [hs] at he2
    have hre := congrArg Complex.re he2
    have him := congrArg Complex.im he2
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, zero_mul, sub_zero, add_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
    rw [WI_re] at hre
    rw [WI_im] at him
    obtain ⟨hk0, hk1⟩ := kapS_mem (ΘIII σ)
    rcases arcIII_twist_pos h1 h2 with hc | hc
    · have : 0 ≤ (t + 1) * (kapS (ΘIII σ) / 4) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_pos hw hc]
    · have : 0 ≤ (t + 1) * ((1 - kapS (ΘIII σ)) / 4) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_pos hw hc]
  · push_cast at hk
    have hs : s = ΘIII σ - 2 * π := by linarith
    rw [hs, WI_of_le (by linarith), WI_of_ge (by linarith), AI_of_ge (by linarith)] at he2
    have hre := congrArg Complex.re he2
    simp only [lq, liq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.neg_re,
      Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, zero_sub] at hre
    rw [Real.cos_neg] at hre
    unfold wtr at hw hre
    nlinarith

/-! ### The hooks: the tips and the two cap crossings -/

/-- The four coincidence parameters. -/
def ptA : ℝ × ℝ := (θA + wtε * dT cA, 4 * (wtr * Real.sin (2 * cA)))
def ptB : ℝ × ℝ := (θB - wtε * dT cB + 2 * π, -(4 * (wtr * Real.sin (2 * cB))))
def ptC : ℝ × ℝ :=
  (θA + wtε * (dT (3 * π / 2) * Real.cos (φA (3 * π / 2))) + 2 * π, 4 * (dT (3 * π / 2) * Real.sin (φA (3 * π / 2))))
def ptD : ℝ × ℝ :=
  (θB - wtε * (dT (5 * π / 2) * Real.cos (φB (5 * π / 2))), 4 * (dT (5 * π / 2) * Real.sin (φB (5 * π / 2))))

theorem three_halves_mem : sW1 < 3 * π / 2 ∧ 3 * π / 2 < sW2 := by
  have hp := pi_gt'
  unfold sW1 sW2
  constructor <;> linarith

theorem five_halves_mem : sW3 < 5 * π / 2 ∧ 5 * π / 2 < sW4 + 2 * π := by
  have hp := pi_gt'
  unfold sW3 sW4
  constructor <;> linarith

theorem sin_three_pi : Real.sin (2 * (3 * π / 2)) = 0 := by
  rw [show 2 * (3 * π / 2) = ((3 : ℕ) : ℝ) * π by push_cast; ring]
  exact Real.sin_nat_mul_pi 3

theorem sin_five_pi : Real.sin (2 * (5 * π / 2)) = 0 := by
  rw [show 2 * (5 * π / 2) = ((5 : ℕ) : ℝ) * π by push_cast; ring]
  exact Real.sin_nat_mul_pi 5

theorem cos_three_pi : Real.cos (2 * (3 * π / 2)) = -1 := by
  rw [show 2 * (3 * π / 2) = π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi]

theorem cos_five_pi : Real.cos (2 * (5 * π / 2)) = -1 := by
  rw [show 2 * (5 * π / 2) = (π + 2 * π) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_add_two_pi,
    Real.cos_pi]

theorem dT_three : dT (3 * π / 2) = 1 / 4 - wtr := by unfold dT; rw [cos_three_pi]; ring
theorem dT_five : dT (5 * π / 2) = 1 / 4 - wtr := by unfold dT; rw [cos_five_pi]; ring

/-- On hook A the vanishing of `sin 2σ` pins `σ = 3π/2`. -/
theorem hookA_sin_pin {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) (h : Real.sin (2 * σ) = 0) : σ = 3 * π / 2 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hp := pi_gt'
  unfold sW1 at h1
  unfold sW2 at h2
  have hlo : (2 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith
  have hhi : (n : ℝ) < 4 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hlo' : 2 < n := by exact_mod_cast hlo
  have hhi' : n < 4 := by exact_mod_cast hhi
  have hn3 : n = 3 := by omega
  subst hn3
  push_cast at hn
  linarith

/-- On hook B the vanishing of `sin 2σ` pins `σ = 5π/2`. -/
theorem hookB_sin_pin {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) (h : Real.sin (2 * σ) = 0) :
    σ = 5 * π / 2 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hp := pi_gt'
  unfold sW3 at h1
  unfold sW4 at h2
  have hlo : (4 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith
  have hhi : (n : ℝ) < 6 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hlo' : 4 < n := by exact_mod_cast hlo
  have hhi' : n < 6 := by exact_mod_cast hhi
  have hn5 : n = 5 := by omega
  subst hn5
  push_cast at hn
  linarith

/-- Hook A meets the chain exactly at its tip (imaginary sheet) and at the cap crossing `σ = 3π/2` (real sheet). -/
theorem tw_hookA_eq {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) {p : ℝ × ℝ} (hp : p ∈ spanDomain)
    (he : twistedLongitude (σ : Real.Angle) = spanMap p) : (σ = cA ∧ p = ptA) ∨ (σ = 3 * π / 2 ∧ p = ptC) := by
  obtain ⟨s, t⟩ := p
  have hpi := pi_gt'
  obtain ⟨hφ1, hφ2⟩ := φA_mem h1 h2
  have hc0 : 0 ≤ Real.cos (φA σ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  have hc1 : Real.cos (φA σ) ≤ 1 := Real.cos_le_one _
  have hdp := dT_pos σ
  have hdl := dT_le σ
  have hd := lonD_eq
  obtain ⟨hs1, hs2⟩ := spanDomain_bounds hp
  change -(1 / 8) ≤ s at hs1
  change s ≤ 2 * π + 1 / 8 at hs2
  rw [tw_hookA h1 h2, spanMap_apply] at he
  have he1 : ((θA + wtε * (dT σ * Real.cos (φA σ)) : ℝ) : Real.Angle) = ((s : ℝ) : Real.Angle) :=
    congrArg Prod.fst he
  have he2 : ((dT σ * Real.sin (φA σ) : ℝ) : ℂ) + ((wtr * Real.sin (2 * σ) : ℝ) : ℂ) * Complex.I =
      (t : ℂ) * WI s := congrArg Prod.snd he
  have hθ1 : θA ≤ θA + wtε * (dT σ * Real.cos (φA σ)) := by
    have : 0 ≤ wtε * (dT σ * Real.cos (φA σ)) := by unfold wtε; positivity
    linarith
  have hθ2 : θA + wtε * (dT σ * Real.cos (φA σ)) ≤ tipA := by
    unfold tipA
    have : wtε * (dT σ * Real.cos (φA σ)) ≤ wtε * lonD := by
      unfold wtε
      nlinarith
    linarith
  rw [tipA_eq] at hθ2
  unfold θA at hθ1 hθ2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he1
  rcases int_mem_of_abs_lt hk (by unfold θA; linarith) (by unfold θA; linarith) with rfl | rfl | rfl
  · -- the real sheet `s = θ + 2π`: the cap crossing
    push_cast at hk
    have hs : s = θA + wtε * (dT σ * Real.cos (φA σ)) + 2 * π := by linarith
    rw [hs, WI_of_ge (by unfold θA; linarith)] at he2
    have hre := congrArg Complex.re he2
    have him := congrArg Complex.im he2
    simp only [lq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    have hsin : Real.sin (2 * σ) = 0 := by
      have h0 : wtr * Real.sin (2 * σ) = 0 := by linarith
      exact (mul_eq_zero.1 h0).resolve_left wtr_pos'.ne'
    have hσ := hookA_sin_pin h1 h2 hsin
    refine Or.inr ⟨hσ, ?_⟩
    have ht : t = 4 * (dT σ * Real.sin (φA σ)) := by linarith
    rw [hs, ht, hσ]
    rfl
  · -- the imaginary sheet `s = θ`: the tip
    push_cast at hk
    have hs : s = θA + wtε * (dT σ * Real.cos (φA σ)) := by linarith
    rw [hs, WI_of_le (by unfold θA; linarith)] at he2
    have hre := congrArg Complex.re he2
    have him := congrArg Complex.im he2
    simp only [liq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    have hsin : Real.sin (φA σ) = 0 := by
      have h0 : dT σ * Real.sin (φA σ) = 0 := by linarith
      exact (mul_eq_zero.1 h0).resolve_left hdp.ne'
    have hφ0 : φA σ = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 hsin
    have hσ : σ = cA := by
      unfold φA at hφ0
      have hk := κH_pos
      rcases mul_eq_zero.1 hφ0 with h | h
      · linarith
      · linarith
    refine Or.inl ⟨hσ, ?_⟩
    have ht : t = 4 * (wtr * Real.sin (2 * σ)) := by linarith
    rw [hs, ht, hσ, φA_cA, Real.cos_zero, mul_one]
    rfl
  · push_cast at hk
    unfold θA at hk
    linarith

/-- Hook B meets the chain exactly at its tip (real sheet) and at the cap crossing `σ = 5π/2` (imaginary sheet). -/
theorem tw_hookB_eq {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) {p : ℝ × ℝ} (hp : p ∈ spanDomain)
    (he : twistedLongitude (σ : Real.Angle) = spanMap p) : (σ = cB ∧ p = ptB) ∨ (σ = 5 * π / 2 ∧ p = ptD) := by
  obtain ⟨s, t⟩ := p
  have hpi := pi_gt'
  obtain ⟨hφ1, hφ2⟩ := φB_mem h1 h2
  have hc0 : 0 ≤ Real.cos (φB σ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  have hc1 : Real.cos (φB σ) ≤ 1 := Real.cos_le_one _
  have hdp := dT_pos σ
  have hdl := dT_le σ
  have hd := lonD_eq
  obtain ⟨hs1, hs2⟩ := spanDomain_bounds hp
  change -(1 / 8) ≤ s at hs1
  change s ≤ 2 * π + 1 / 8 at hs2
  rw [tw_hookB h1 h2, spanMap_apply] at he
  have he1 : ((θB - wtε * (dT σ * Real.cos (φB σ)) : ℝ) : Real.Angle) = ((s : ℝ) : Real.Angle) :=
    congrArg Prod.fst he
  have he2 : ((dT σ * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I - ((wtr * Real.sin (2 * σ) : ℝ) : ℂ) =
      (t : ℂ) * WI s := congrArg Prod.snd he
  have hθ1 : θB - wtε * (dT σ * Real.cos (φB σ)) ≤ θB := by
    have : 0 ≤ wtε * (dT σ * Real.cos (φB σ)) := by unfold wtε; positivity
    linarith
  have hθ2 : tipB ≤ θB - wtε * (dT σ * Real.cos (φB σ)) := by
    unfold tipB
    have : wtε * (dT σ * Real.cos (φB σ)) ≤ wtε * lonD := by
      unfold wtε
      nlinarith
    linarith
  rw [tipB_eq] at hθ2
  unfold θB at hθ1 hθ2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he1
  rcases int_mem_of_abs_lt hk (by unfold θB; linarith) (by unfold θB; linarith) with rfl | rfl | rfl
  · -- the real sheet `s = θ + 2π`: the tip
    push_cast at hk
    have hs : s = θB - wtε * (dT σ * Real.cos (φB σ)) + 2 * π := by linarith
    rw [hs, WI_of_ge (by unfold θB; linarith)] at he2
    have hre := congrArg Complex.re he2
    have him := congrArg Complex.im he2
    simp only [lq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    have hsin : Real.sin (φB σ) = 0 := by
      have h0 : dT σ * Real.sin (φB σ) = 0 := by linarith
      exact (mul_eq_zero.1 h0).resolve_left hdp.ne'
    have hφ0 : φB σ = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 hsin
    have hσ : σ = cB := by
      unfold φB at hφ0
      have hk := κH_pos
      rcases mul_eq_zero.1 hφ0 with h | h
      · linarith
      · linarith
    refine Or.inl ⟨hσ, ?_⟩
    have ht : t = -(4 * (wtr * Real.sin (2 * σ))) := by linarith
    rw [hs, ht, hσ, φB_cB, Real.cos_zero, mul_one]
    rfl
  · -- the imaginary sheet `s = θ`: the cap crossing
    push_cast at hk
    have hs : s = θB - wtε * (dT σ * Real.cos (φB σ)) := by linarith
    rw [hs, WI_of_le (by unfold θB; linarith)] at he2
    have hre := congrArg Complex.re he2
    have him := congrArg Complex.im he2
    simp only [liq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    have hsin : Real.sin (2 * σ) = 0 := by
      have h0 : wtr * Real.sin (2 * σ) = 0 := by linarith
      exact (mul_eq_zero.1 h0).resolve_left wtr_pos'.ne'
    have hσ := hookB_sin_pin h1 h2 hsin
    refine Or.inr ⟨hσ, ?_⟩
    have ht : t = 4 * (dT σ * Real.sin (φB σ)) := by linarith
    rw [hs, ht, hσ]
    rfl
  · push_cast at hk
    unfold θB at hk
    linarith

/-! ### The four coincidences, and the exhaustive law -/

theorem tw_ptA : twistedLongitude (cA : Real.Angle) = spanMap ptA := by
  have hp := pi_gt'
  rw [tw_hookA cA_mem.1 cA_mem.2, φA_cA, Real.cos_zero, Real.sin_zero, spanMap_apply]
  have hW : WI ptA.1 = liq := by
    apply WI_of_le
    show θA + wtε * dT cA ≤ 3 / 8 - 1 / 128
    have := dT_le cA
    rw [lonD_eq] at this
    unfold θA wtε
    linarith
  refine Prod.ext ?_ ?_
  · show (((θA + wtε * (dT cA * 1)) : ℝ) : Real.Angle) = ((ptA.1 : ℝ) : Real.Angle)
    rw [mul_one]
    rfl
  · rw [hW]
    show ((dT cA * 0 : ℝ) : ℂ) + ((wtr * Real.sin (2 * cA) : ℝ) : ℂ) * Complex.I =
      ((4 * (wtr * Real.sin (2 * cA)) : ℝ) : ℂ) * liq
    unfold liq
    push_cast
    ring

theorem tw_ptB : twistedLongitude (cB : Real.Angle) = spanMap ptB := by
  have hp := pi_gt'
  rw [tw_hookB cB_mem.1 cB_mem.2, φB_cB, Real.cos_zero, Real.sin_zero, spanMap_apply]
  have hW : WI ptB.1 = lq := by
    apply WI_of_ge
    show 3 / 8 + 1 / 128 ≤ θB - wtε * dT cB + 2 * π
    have := dT_le cB
    rw [lonD_eq] at this
    unfold θB wtε
    linarith
  refine Prod.ext ?_ ?_
  · show (((θB - wtε * (dT cB * 1)) : ℝ) : Real.Angle) = ((ptB.1 : ℝ) : Real.Angle)
    rw [mul_one]
    show (((θB - wtε * dT cB) : ℝ) : Real.Angle) = ((θB - wtε * dT cB + 2 * π : ℝ) : Real.Angle)
    rw [Real.Angle.coe_add _ (2 * π), Real.Angle.coe_two_pi, add_zero]
  · rw [hW]
    show ((dT cB * 0 : ℝ) : ℂ) * Complex.I - ((wtr * Real.sin (2 * cB) : ℝ) : ℂ) =
      ((-(4 * (wtr * Real.sin (2 * cB))) : ℝ) : ℂ) * lq
    unfold lq
    push_cast
    ring

theorem tw_ptC : twistedLongitude ((3 * π / 2 : ℝ) : Real.Angle) = spanMap ptC := by
  have hp := pi_gt'
  obtain ⟨h1, h2⟩ := three_halves_mem
  rw [tw_hookA h1.le h2.le, sin_three_pi, spanMap_apply]
  have hW : WI ptC.1 = lq := by
    apply WI_of_ge
    show 3 / 8 + 1 / 128 ≤ θA + wtε * (dT (3 * π / 2) * Real.cos (φA (3 * π / 2))) + 2 * π
    obtain ⟨hφ1, hφ2⟩ := φA_mem h1.le h2.le
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
    have := dT_pos (3 * π / 2)
    have : 0 ≤ wtε * (dT (3 * π / 2) * Real.cos (φA (3 * π / 2))) := by unfold wtε; positivity
    unfold θA
    linarith
  refine Prod.ext ?_ ?_
  · show (((θA + wtε * (dT (3 * π / 2) * Real.cos (φA (3 * π / 2)))) : ℝ) : Real.Angle) =
      ((θA + wtε * (dT (3 * π / 2) * Real.cos (φA (3 * π / 2))) + 2 * π : ℝ) : Real.Angle)
    rw [Real.Angle.coe_add _ (2 * π), Real.Angle.coe_two_pi, add_zero]
  · rw [hW]
    show ((dT (3 * π / 2) * Real.sin (φA (3 * π / 2)) : ℝ) : ℂ) + ((wtr * 0 : ℝ) : ℂ) * Complex.I =
      ((4 * (dT (3 * π / 2) * Real.sin (φA (3 * π / 2))) : ℝ) : ℂ) * lq
    unfold lq
    push_cast
    ring

theorem tw_ptD : twistedLongitude ((5 * π / 2 : ℝ) : Real.Angle) = spanMap ptD := by
  have hp := pi_gt'
  obtain ⟨h1, h2⟩ := five_halves_mem
  rw [tw_hookB h1.le h2.le, sin_five_pi, spanMap_apply]
  have hW : WI ptD.1 = liq := by
    apply WI_of_le
    show θB - wtε * (dT (5 * π / 2) * Real.cos (φB (5 * π / 2))) ≤ 3 / 8 - 1 / 128
    obtain ⟨hφ1, hφ2⟩ := φB_mem h1.le h2.le
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
    have := dT_pos (5 * π / 2)
    have : 0 ≤ wtε * (dT (5 * π / 2) * Real.cos (φB (5 * π / 2))) := by unfold wtε; positivity
    unfold θB
    linarith
  refine Prod.ext rfl ?_
  rw [hW]
  show ((dT (5 * π / 2) * Real.sin (φB (5 * π / 2)) : ℝ) : ℂ) * Complex.I - ((wtr * 0 : ℝ) : ℂ) =
    ((4 * (dT (5 * π / 2) * Real.sin (φB (5 * π / 2))) : ℝ) : ℂ) * liq
  unfold liq
  push_cast
  ring

/-- **The exhaustive law** for the proposed zero-framed longitude. -/
theorem twistedLongitude_eq_spanMap_iff (u : Real.Angle) (p : ℝ × ℝ) (hp : p ∈ spanDomain) :
    twistedLongitude u = spanMap p ↔
      (u = (cA : Real.Angle) ∧ p = ptA) ∨ (u = (cB : Real.Angle) ∧ p = ptB) ∨
        (u = ((3 * π / 2 : ℝ) : Real.Angle) ∧ p = ptC) ∨ (u = ((5 * π / 2 : ℝ) : Real.Angle) ∧ p = ptD) := by
  constructor
  · intro he
    obtain ⟨σ, hs1, hs2, rfl⟩ : ∃ σ : ℝ, sW4 < σ ∧ σ ≤ sW4 + 2 * π ∧ (σ : Real.Angle) = u :=
      ⟨sOf u, (sOf_mem u).1, (sOf_mem u).2, coe_sOf u⟩
    rcases lt_or_ge σ sW1 with h1 | h1
    · exact absurd he (tw_arcI_ne hs1 h1 hp)
    rcases le_or_gt σ sW2 with h2 | h2
    · rcases tw_hookA_eq h1 h2 hp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rcases lt_or_ge σ sW3 with h3 | h3
    · exact absurd he (tw_arcIII_ne h2 h3 hp)
    · rcases tw_hookB_eq h3 hs2 hp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact tw_ptA
    · exact tw_ptB
    · exact tw_ptC
    · exact tw_ptD

/-! ### Nonvacuity: all four parameters lie in the capsule -/

/-- A shrunken hook point lies inside its cap: `4 d cos φ ≤ √(1 - (4 d sin φ)²)` once `16 d² ≤ 1`. -/
theorem shrunk_in_cap {d φ : ℝ} (_hd0 : 0 ≤ d) (hd : 16 * d ^ 2 ≤ 1) (_hc : 0 ≤ Real.cos φ) :
    wtε * (d * Real.cos φ) ≤ spanCap (4 * (d * Real.sin φ)) := by
  unfold spanCap wtε spanD
  have hpy := Real.sin_sq_add_cos_sq φ
  have hx : (4 * d * Real.cos φ) ^ 2 ≤ 1 - (4 * (d * Real.sin φ)) ^ 2 := by nlinarith
  have := Real.abs_le_sqrt hx
  have hle : 4 * d * Real.cos φ ≤ Real.sqrt (1 - (4 * (d * Real.sin φ)) ^ 2) := (le_abs_self _).trans this
  nlinarith

theorem ptA_mem : ptA ∈ spanDomain := by
  have hp := pi_gt'
  have hw := wtr_pos'
  have hd := dT_le cA
  have hdp := dT_pos cA
  rw [lonD_eq] at hd
  refine mem_spanDomain.2 ⟨?_, ?_, ?_⟩
  · show |4 * (wtr * Real.sin (2 * cA))| ≤ 1
    rw [abs_le]
    have := Real.neg_one_le_sin (2 * cA)
    have := Real.sin_le_one (2 * cA)
    unfold wtr at hw ⊢
    constructor <;> nlinarith
  · show spanA - spanCap (4 * (wtr * Real.sin (2 * cA))) ≤ θA + wtε * dT cA
    have := spanCap_nonneg (4 * (wtr * Real.sin (2 * cA)))
    unfold spanA θA wtε
    nlinarith
  · show θA + wtε * dT cA ≤ spanB + spanCap (4 * (wtr * Real.sin (2 * cA)))
    have := spanCap_nonneg (4 * (wtr * Real.sin (2 * cA)))
    unfold spanB θA wtε
    nlinarith

theorem ptB_mem : ptB ∈ spanDomain := by
  have hp := pi_gt'
  have hw := wtr_pos'
  have hd := dT_le cB
  have hdp := dT_pos cB
  rw [lonD_eq] at hd
  refine mem_spanDomain.2 ⟨?_, ?_, ?_⟩
  · show |-(4 * (wtr * Real.sin (2 * cB)))| ≤ 1
    rw [abs_neg, abs_le]
    have := Real.neg_one_le_sin (2 * cB)
    have := Real.sin_le_one (2 * cB)
    unfold wtr at hw ⊢
    constructor <;> nlinarith
  · show spanA - spanCap (-(4 * (wtr * Real.sin (2 * cB)))) ≤ θB - wtε * dT cB + 2 * π
    have := spanCap_nonneg (-(4 * (wtr * Real.sin (2 * cB))))
    unfold spanA θB wtε
    nlinarith
  · show θB - wtε * dT cB + 2 * π ≤ spanB + spanCap (-(4 * (wtr * Real.sin (2 * cB))))
    have := spanCap_nonneg (-(4 * (wtr * Real.sin (2 * cB))))
    unfold spanB θB wtε
    nlinarith

theorem ptC_mem : ptC ∈ spanDomain := by
  have hp := pi_gt'
  obtain ⟨h1, h2⟩ := three_halves_mem
  obtain ⟨hφ1, hφ2⟩ := φA_mem h1.le h2.le
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  have hd := dT_three
  have hw := wtr_pos'
  have hd0 : 0 ≤ dT (3 * π / 2) := (dT_pos _).le
  have hd16 : 16 * dT (3 * π / 2) ^ 2 ≤ 1 := by rw [hd]; unfold wtr; norm_num
  refine mem_spanDomain.2 ⟨?_, ?_, ?_⟩
  · show |4 * (dT (3 * π / 2) * Real.sin (φA (3 * π / 2)))| ≤ 1
    rw [abs_le]
    have := Real.neg_one_le_sin (φA (3 * π / 2))
    have := Real.sin_le_one (φA (3 * π / 2))
    rw [hd]
    unfold wtr
    constructor <;> nlinarith
  · show spanA - spanCap (4 * (dT (3 * π / 2) * Real.sin (φA (3 * π / 2)))) ≤
      θA + wtε * (dT (3 * π / 2) * Real.cos (φA (3 * π / 2))) + 2 * π
    have := spanCap_nonneg (4 * (dT (3 * π / 2) * Real.sin (φA (3 * π / 2))))
    have : 0 ≤ wtε * (dT (3 * π / 2) * Real.cos (φA (3 * π / 2))) := by unfold wtε; positivity
    unfold spanA θA
    linarith
  · show θA + wtε * (dT (3 * π / 2) * Real.cos (φA (3 * π / 2))) + 2 * π ≤
      spanB + spanCap (4 * (dT (3 * π / 2) * Real.sin (φA (3 * π / 2))))
    have := shrunk_in_cap hd0 hd16 hc
    unfold spanB θA
    linarith

theorem ptD_mem : ptD ∈ spanDomain := by
  have hp := pi_gt'
  obtain ⟨h1, h2⟩ := five_halves_mem
  obtain ⟨hφ1, hφ2⟩ := φB_mem h1.le h2.le
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  have hd := dT_five
  have hw := wtr_pos'
  have hd0 : 0 ≤ dT (5 * π / 2) := (dT_pos _).le
  have hd16 : 16 * dT (5 * π / 2) ^ 2 ≤ 1 := by rw [hd]; unfold wtr; norm_num
  refine mem_spanDomain.2 ⟨?_, ?_, ?_⟩
  · show |4 * (dT (5 * π / 2) * Real.sin (φB (5 * π / 2)))| ≤ 1
    rw [abs_le]
    have := Real.neg_one_le_sin (φB (5 * π / 2))
    have := Real.sin_le_one (φB (5 * π / 2))
    rw [hd]
    unfold wtr
    constructor <;> nlinarith
  · show spanA - spanCap (4 * (dT (5 * π / 2) * Real.sin (φB (5 * π / 2)))) ≤
      θB - wtε * (dT (5 * π / 2) * Real.cos (φB (5 * π / 2)))
    have := shrunk_in_cap hd0 hd16 hc
    unfold spanA θB
    linarith
  · show θB - wtε * (dT (5 * π / 2) * Real.cos (φB (5 * π / 2))) ≤
      spanB + spanCap (4 * (dT (5 * π / 2) * Real.sin (φB (5 * π / 2))))
    have := spanCap_nonneg (4 * (dT (5 * π / 2) * Real.sin (φB (5 * π / 2))))
    have : 0 ≤ wtε * (dT (5 * π / 2) * Real.cos (φB (5 * π / 2))) := by unfold wtε; positivity
    unfold spanB θB
    linarith

/-! ### Local signs from actual derivatives of the real lifted pieces -/

/-- Real lift `(θ, Re w, Im w)` of hook A of the twisted longitude. -/
def liftA (σ : ℝ) : ℝ × ℝ × ℝ :=
  (θA + wtε * (dT σ * Real.cos (φA σ)), dT σ * Real.sin (φA σ), wtr * Real.sin (2 * σ))

/-- Real lift of hook B of the twisted longitude. -/
def liftB (σ : ℝ) : ℝ × ℝ × ℝ :=
  (θB - wtε * (dT σ * Real.cos (φB σ)), -(wtr * Real.sin (2 * σ)), dT σ * Real.sin (φB σ))

theorem tw_hookA_lift {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) :
    twistedLongitude (σ : Real.Angle) = ofLift (liftA σ) := by
  rw [tw_hookA h1 h2]
  rfl

theorem tw_hookB_lift {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) :
    twistedLongitude (σ : Real.Angle) = ofLift (liftB σ) := by
  rw [tw_hookB h1 h2]
  refine Prod.ext rfl ?_
  show ((dT σ * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I - ((wtr * Real.sin (2 * σ) : ℝ) : ℂ) =
    ((-(wtr * Real.sin (2 * σ)) : ℝ) : ℂ) + ((dT σ * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I
  push_cast
  ring

theorem hasDerivAt_two_mul (σ : ℝ) : HasDerivAt (fun x : ℝ => 2 * x) 2 σ := by
  simpa using (hasDerivAt_id σ).const_mul (2 : ℝ)

theorem hasDerivAt_dT (σ : ℝ) : HasDerivAt dT (wtr * (-Real.sin (2 * σ) * 2)) σ :=
  (((Real.hasDerivAt_cos (2 * σ)).comp σ (hasDerivAt_two_mul σ)).const_mul wtr).const_add (1 / 4)

theorem hasDerivAt_wsin (σ : ℝ) :
    HasDerivAt (fun x => wtr * Real.sin (2 * x)) (wtr * (Real.cos (2 * σ) * 2)) σ :=
  ((Real.hasDerivAt_sin (2 * σ)).comp σ (hasDerivAt_two_mul σ)).const_mul wtr

/-- The actual derivative vector of `liftA`. -/
def vA (σ : ℝ) : ℝ × ℝ × ℝ :=
  (wtε * (wtr * (-Real.sin (2 * σ) * 2) * Real.cos (φA σ) + dT σ * (-Real.sin (φA σ) * -κH)),
    wtr * (-Real.sin (2 * σ) * 2) * Real.sin (φA σ) + dT σ * (Real.cos (φA σ) * -κH),
    wtr * (Real.cos (2 * σ) * 2))

/-- The actual derivative vector of `liftB`. -/
def vB (σ : ℝ) : ℝ × ℝ × ℝ :=
  (-(wtε * (wtr * (-Real.sin (2 * σ) * 2) * Real.cos (φB σ) + dT σ * (-Real.sin (φB σ) * κH))),
    -(wtr * (Real.cos (2 * σ) * 2)),
    wtr * (-Real.sin (2 * σ) * 2) * Real.sin (φB σ) + dT σ * (Real.cos (φB σ) * κH))

theorem hasDerivAt_liftA (σ : ℝ) : HasDerivAt liftA (vA σ) σ := by
  have hc := (Real.hasDerivAt_cos (φA σ)).comp σ (hasDerivAt_φA σ)
  have hs := (Real.hasDerivAt_sin (φA σ)).comp σ (hasDerivAt_φA σ)
  exact ((((hasDerivAt_dT σ).mul hc).const_mul wtε).const_add θA).prodMk
    (((hasDerivAt_dT σ).mul hs).prodMk (hasDerivAt_wsin σ))

theorem hasDerivAt_liftB (σ : ℝ) : HasDerivAt liftB (vB σ) σ := by
  have hc := (Real.hasDerivAt_cos (φB σ)).comp σ (hasDerivAt_φB σ)
  have hs := (Real.hasDerivAt_sin (φB σ)).comp σ (hasDerivAt_φB σ)
  exact ((((hasDerivAt_dT σ).mul hc).const_mul wtε).const_sub θB).prodMk
    ((hasDerivAt_wsin σ).neg.prodMk ((hasDerivAt_dT σ).mul hs))

theorem liftA_tip : liftA cA = sheetLiftI ptA := by
  simp only [liftA, sheetLiftI, ptA, φA_cA, Real.cos_zero, Real.sin_zero]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem liftB_tip : liftB cB = sheetLiftR ptB := by
  simp only [liftB, sheetLiftR, ptB, φB_cB, Real.cos_zero, Real.sin_zero]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem liftA_cap : liftA (3 * π / 2) = sheetLiftR ptC := by
  simp only [liftA, sheetLiftR, ptC, sin_three_pi]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem liftB_cap : liftB (5 * π / 2) = sheetLiftI ptD := by
  simp only [liftB, sheetLiftI, ptD, sin_five_pi]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- The four oriented volumes `det3 (∂s, ∂t, ℓ')` in `(θ, Re w, Im w)`, with the chain oriented by `(s, t)`. -/
theorem det3_tipA : det3 (1, 0, 0) (0, 0, 1 / 4) (vA cA) = κH * dT cA / 4 := by
  simp only [det3, vA, φA_cA, Real.cos_zero, Real.sin_zero]
  ring

theorem det3_tipB : det3 (1, 0, 0) (0, 1 / 4, 0) (vB cB) = κH * dT cB / 4 := by
  simp only [det3, vB, φB_cB, Real.cos_zero, Real.sin_zero]
  ring

theorem det3_capA : det3 (1, 0, 0) (0, 1 / 4, 0) (vA (3 * π / 2)) = -(wtr / 2) := by
  simp only [det3, vA, cos_three_pi]
  ring

theorem det3_capB : det3 (1, 0, 0) (0, 0, 1 / 4) (vB (5 * π / 2)) = -(wtr / 2) := by
  simp only [det3, vB, cos_five_pi]
  ring

/-- **Local crossing certificates.** At each of the four exhaustive coincidences:
* the actual chart piece is a real lift with an actual `HasDerivAt`;
* the chain is the matching lifted sheet (imaginary sheet `s ≤ 3/8 - 1/128` at A and D, real sheet on the branch
  `θ = s - 2π` at B and C), whose partials are proved in `WhiteheadLongitudeIntersection`;
* the lifted points agree;
* the oriented volume is `+κH·d_A/4`, `+κH·d_B/4`, `-wtr/2`, `-wtr/2`.

So the local signs are `+1, +1, -1, -1`, and the algebraic count is `0`. Compare the original's `+1, +1` (receipt 36). -/
theorem twist_crossing_certificates :
    (∀ σ, sW1 ≤ σ → σ ≤ sW2 → twistedLongitude (σ : Real.Angle) = ofLift (liftA σ)) ∧
    (∀ σ, sW3 ≤ σ → σ ≤ sW4 + 2 * π → twistedLongitude (σ : Real.Angle) = ofLift (liftB σ)) ∧
    (∀ σ, HasDerivAt liftA (vA σ) σ) ∧ (∀ σ, HasDerivAt liftB (vB σ) σ) ∧
    (sW1 < cA ∧ cA < sW2) ∧ (sW3 < cB ∧ cB < sW4 + 2 * π) ∧
    (sW1 < 3 * π / 2 ∧ 3 * π / 2 < sW2) ∧ (sW3 < 5 * π / 2 ∧ 5 * π / 2 < sW4 + 2 * π) ∧
    liftA cA = sheetLiftI ptA ∧ liftB cB = sheetLiftR ptB ∧
    liftA (3 * π / 2) = sheetLiftR ptC ∧ liftB (5 * π / 2) = sheetLiftI ptD ∧
    0 < det3 (1, 0, 0) (0, 0, 1 / 4) (vA cA) ∧ 0 < det3 (1, 0, 0) (0, 1 / 4, 0) (vB cB) ∧
    det3 (1, 0, 0) (0, 1 / 4, 0) (vA (3 * π / 2)) < 0 ∧ det3 (1, 0, 0) (0, 0, 1 / 4) (vB (5 * π / 2)) < 0 := by
  have hk := κH_pos
  have hw := wtr_pos'
  have hL := LH_pos
  refine ⟨fun σ h1 h2 => tw_hookA_lift h1 h2, fun σ h1 h2 => tw_hookB_lift h1 h2, hasDerivAt_liftA,
    hasDerivAt_liftB, ⟨?_, ?_⟩, ⟨?_, ?_⟩, three_halves_mem, five_halves_mem, liftA_tip, liftB_tip, liftA_cap,
    liftB_cap, ?_, ?_, ?_, ?_⟩
  · unfold cA; linarith
  · rw [sW2_eq]; linarith
  · unfold cB; linarith
  · rw [sW4_eq]; linarith
  · rw [det3_tipA]; have := dT_pos cA; positivity
  · rw [det3_tipB]; have := dT_pos cB; positivity
  · rw [det3_capA]; linarith
  · rw [det3_capB]; linarith

/-! ### The packet's exact forms: source law, distinct source points, and boundary bookkeeping -/

/-- **CP1 (exact packet form).** The source angles at which the twisted longitude meets the spanning chain. -/
theorem twistedLongitude_source_law (u : Real.Angle) :
    (∃ p ∈ spanDomain, twistedLongitude u = spanMap p) ↔
      u = (cA : Real.Angle) ∨ u = (cB : Real.Angle) ∨ u = ((3 * Real.pi / 2 : ℝ) : Real.Angle) ∨
        u = ((5 * Real.pi / 2 : ℝ) : Real.Angle) := by
  constructor
  · rintro ⟨p, hp, he⟩
    rcases (twistedLongitude_eq_spanMap_iff u p hp).1 he with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨ptA, ptA_mem, tw_ptA⟩
    · exact ⟨ptB, ptB_mem, tw_ptB⟩
    · exact ⟨ptC, ptC_mem, tw_ptC⟩
    · exact ⟨ptD, ptD_mem, tw_ptD⟩

theorem angle_ne_of_sub {x y : ℝ} (h0 : x - y ≠ 0) (h1 : -(2 * π) < x - y) (h2 : x - y < 2 * π) :
    (x : Real.Angle) ≠ (y : Real.Angle) := by
  intro h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hp := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  have hk1' : k < 1 := by exact_mod_cast hk1
  have hk2' : -1 < k := by exact_mod_cast hk2
  have hk0 : k = 0 := by omega
  subst hk0
  apply h0
  rw [hk]
  simp

/-- The four source points are pairwise distinct angles. -/
theorem source_points_distinct :
    (cA : Real.Angle) ≠ (cB : Real.Angle) ∧ (cA : Real.Angle) ≠ ((3 * π / 2 : ℝ) : Real.Angle) ∧
      (cA : Real.Angle) ≠ ((5 * π / 2 : ℝ) : Real.Angle) ∧ (cB : Real.Angle) ≠ ((3 * π / 2 : ℝ) : Real.Angle) ∧
      (cB : Real.Angle) ≠ ((5 * π / 2 : ℝ) : Real.Angle) ∧
      ((3 * π / 2 : ℝ) : Real.Angle) ≠ ((5 * π / 2 : ℝ) : Real.Angle) := by
  have hp := pi_gt'
  have ha := cA_eq
  have hb : cB = 5 * π / 2 - 3 / 16 := by unfold cB sW3 LH; ring
  refine ⟨angle_ne_of_sub ?_ ?_ ?_, angle_ne_of_sub ?_ ?_ ?_, angle_ne_of_sub ?_ ?_ ?_, angle_ne_of_sub ?_ ?_ ?_,
    angle_ne_of_sub ?_ ?_ ?_, angle_ne_of_sub ?_ ?_ ?_⟩ <;> (try rw [ha]) <;> (try rw [hb]) <;>
    first | (intro h; nlinarith) | linarith

/-- The literal radial coordinate of the boundary packet is orientation-compatible with `(s, t)`: it is the affine
map `(s, t) ↦ (s - π) + t·i`, whose linear part is the identity of `ℝ² = ℂ`. -/
theorem radial_affine (s t : ℝ) : BoundaryParam.radial (s, t) = ((s - π : ℝ) : ℂ) + (t : ℂ) * Complex.I := rfl

/-- The local sign of an oriented volume. -/
def locSign (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem locSign_of_pos {x : ℝ} (h : 0 < x) : locSign x = 1 := by simp [locSign, h]
theorem locSign_of_neg {x : ℝ} (h : x < 0) : locSign x = -1 := by
  simp [locSign, h, not_lt.2 h.le]

/-- **CP2 comparison with the boundary orientation.**
* The actual boundary `coreBoundaryParam` has a continuous `radial` lift decreasing by `2π` per period: it is
  clockwise for the `(s, t)` orientation (`radial_affine`), i.e. boundary degree `-1`, matching the local
  `core_edge_orientation`.
* Against the same `(s, t)`-oriented sheets, the actual local signs of the twisted longitude sum to `0`, while the
  original longitude's (receipt 36 volumes, reused) sum to `2`.

The classical linking/intersection theorem, which would turn these into `lk = 0` and `|lk| = 2`, is NOT claimed. -/
theorem twist_boundary_bookkeeping :
    (∃ β : ℝ → ℝ, Continuous β ∧
      (∀ s : ℝ, (β s : Real.Angle) =
        (Complex.arg (BoundaryParam.radial (BoundaryParam.coreBoundaryParam (s : Real.Angle)).val) : Real.Angle)) ∧
      (∀ s : ℝ, β (s + 2 * Real.pi) = β s - 2 * Real.pi)) ∧
    locSign (det3 (1, 0, 0) (0, 0, 1 / 4) (vA cA)) + locSign (det3 (1, 0, 0) (0, 1 / 4, 0) (vB cB)) +
      locSign (det3 (1, 0, 0) (0, 1 / 4, 0) (vA (3 * π / 2))) +
        locSign (det3 (1, 0, 0) (0, 0, 1 / 4) (vB (5 * π / 2))) = 0 ∧
    locSign (det3 (1, 0, 0) (0, 0, 1 / 4) (0, -(κH * lonD), 0)) +
      locSign (det3 (1, 0, 0) (0, 1 / 4, 0) (0, 0, κH * lonD)) = 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4⟩ := twist_crossing_certificates
  obtain ⟨-, -, -, -, -, -, -, hA, hpos⟩ := tipA_certificate
  obtain ⟨-, -, -, -, -, -, -, hB, -⟩ := tipB_certificate
  refine ⟨BoundaryParam.exists_clockwise_boundary_lift, ?_, ?_⟩
  · rw [locSign_of_pos h1, locSign_of_pos h2, locSign_of_neg h3, locSign_of_neg h4]
    norm_num
  · rw [hA, hB, locSign_of_pos hpos]
    norm_num

end Poincare4D.BingShrinking.Whitehead.TwistedLongitude
#print axioms Poincare4D.BingShrinking.Whitehead.TwistedLongitude.twistedLongitude_eq_spanMap_iff
#print axioms Poincare4D.BingShrinking.Whitehead.TwistedLongitude.twist_crossing_certificates
#print axioms Poincare4D.BingShrinking.Whitehead.TwistedLongitude.twistedLongitude_source_law
#print axioms Poincare4D.BingShrinking.Whitehead.TwistedLongitude.source_points_distinct
#print axioms Poincare4D.BingShrinking.Whitehead.TwistedLongitude.twist_boundary_bookkeeping
