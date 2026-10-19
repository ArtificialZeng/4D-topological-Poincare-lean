import WhiteheadSpanningDisk

/-!
# The literal `ζ = 1` longitude of the original Whitehead tube against the spanning chain

Packet `claude-longitude-span-intersection` (integration `d8c3d02c`). All coordinates are the ORIGINAL
`BingShrinking.Whitehead` ones: the chart `tubeChart` of `WhiteheadTube` and the spanning map `spanMap` on the capsule
`spanDomain` of `WhiteheadSpanningDisk`. No linking statement is assumed or claimed.

With `d = 1/4 + wtr` (`lonD`), `tipA = θA + wtε * d` and `tipB = θB - wtε * d`:

* **CP1** (`tubeChart_cA_one`, `tubeChart_cB_one`, `tipA_mem_spanDomain`, `tipB_mem_spanDomain`): the two hook tips of the
  original longitude `u ↦ tubeChart (u, 1)` at the source hook centres `cA`, `cB` are `spanMap (tipA, 0)` and
  `spanMap (tipB + 2π, 0)`, both with parameters in `spanDomain`.
* **CP2** (`tubeChart_one_eq_spanMap_iff`): these are the ONLY coincidences, exhaustively over every source angle and
  every capsule parameter. Piece by piece:
  - arcs I and III never meet their own radial sheet: the `Re + Im` sum of the frame offset has the wrong sign;
  - in the overlap window the other sheet lies on the other coordinate axis;
  - an enlarged hook misses its own cap: the cap inequality would force `16 d² ≤ 1`;
  - on the other sheet `sin φ = 0`, i.e. the tip.

Not claimed: oriented boundary degree, derivative/orientation signs (CP3), any linking number, nonexistence of the
frozen CP2 of `ActualSignedCofaceContract`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real

/-! ### Constants -/

/-- The enlarged hook radius `d = 1/4 + wtr` of the `ζ = 1` longitude. -/
def lonD : ℝ := 1 / 4 + wtr

/-- Target angle of the hook-A tip of the `ζ = 1` longitude. -/
def tipA : ℝ := θA + wtε * lonD

/-- Target angle of the hook-B tip of the `ζ = 1` longitude. -/
def tipB : ℝ := θB - wtε * lonD

theorem lonD_eq : lonD = 65 / 256 := by unfold lonD wtr; norm_num
theorem tipA_eq : tipA = 1 / 8 + 1 / 8192 := by unfold tipA θA wtε lonD wtr; norm_num
theorem tipB_eq : tipB = -(1 / 8) - 1 / 8192 := by unfold tipB θB wtε lonD wtr; norm_num
theorem wtr_pos' : (0 : ℝ) < wtr := by unfold wtr; norm_num

theorem cA_mem : sW1 ≤ cA ∧ cA ≤ sW2 := by
  have h := LH_pos
  constructor
  · unfold cA; linarith
  · rw [sW2_eq]; linarith

theorem cB_mem : sW3 ≤ cB ∧ cB ≤ sW4 + 2 * π := by
  have h := LH_pos
  constructor
  · unfold cB; linarith
  · rw [sW4_eq]; linarith

theorem φA_cA : φA cA = 0 := by unfold φA; ring
theorem φB_cB : φB cB = 0 := by unfold φB; ring

/-! ### The original chart at the transverse point `ζ = 1`, piece by piece -/

theorem frameMap_false_one (α : ℝ) : frameMap α false 1 = Complex.exp ((α : ℂ) * Complex.I) := by
  simp [frameMap]

theorem frameMap_true_one (α : ℝ) : frameMap α true 1 = Complex.exp ((α : ℂ) * Complex.I) := by
  simp [frameMap]

theorem tubeChart_one_arcI {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) :
    tubeChart ((σ : Real.Angle), 1) =
      ((ΘI σ : Real.Angle), WI (ΘI σ) + (wtr : ℂ) * Complex.exp ((AI (ΘI σ) : ℂ) * Complex.I)) := by
  have hp := pi_gt'
  rw [tubeChart_apply]
  rcases le_or_gt σ mI with h | h
  · rw [tubeF_Ia (p := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl h1 h,
      pIa_apply (x := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl
        (by rw [cIa_eq]; unfold sW4 at h1; linarith) (by rw [cIa_eq]; unfold mI at h; linarith)]
    simp only [arcMap, frameMap_false_one]
  · rw [tubeF_Ib (p := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl h h2,
      pIb_apply (x := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl
        (by rw [cIb_eq]; unfold mI at h; linarith) (by rw [cIb_eq]; unfold sW1 at h2; linarith)]
    simp only [arcMap, frameMap_false_one]

theorem arcIII_frame (θ : ℝ) :
    WIII θ + (wtr : ℂ) * frameMap (AIII θ) true 1 =
      -WI θ - (wtr : ℂ) * Complex.exp ((AI θ : ℂ) * Complex.I) := by
  rw [frameMap_true_one]
  unfold WIII AIII
  rw [show (((π + AI θ : ℝ)) : ℂ) * Complex.I = (π : ℂ) * Complex.I + (AI θ : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem tubeChart_one_arcIII {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) :
    tubeChart ((σ : Real.Angle), 1) =
      ((ΘIII σ : Real.Angle), -WI (ΘIII σ) - (wtr : ℂ) * Complex.exp ((AI (ΘIII σ) : ℂ) * Complex.I)) := by
  have hp := pi_gt'
  rw [tubeChart_apply]
  rcases le_or_gt σ mIII with h | h
  · rw [tubeF_IIIa (p := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl h1 h,
      pIIIa_apply (x := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl
        (by rw [cIIIa_eq]; unfold sW2 at h1; linarith) (by rw [cIIIa_eq]; unfold mIII at h; linarith)]
    simp only [arcMap, arcIII_frame]
  · rw [tubeF_IIIb (p := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl h h2,
      pIIIb_apply (x := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl
        (by rw [cIIIb_eq]; unfold mIII at h; linarith) (by rw [cIIIb_eq]; unfold sW3 at h2; linarith)]
    simp only [arcMap, arcIII_frame]

theorem tubeChart_one_hookA {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) :
    tubeChart ((σ : Real.Angle), 1) =
      (((θA + wtε * (lonD * Real.cos (φA σ)) : ℝ) : Real.Angle), ((lonD * Real.sin (φA σ) : ℝ) : ℂ)) := by
  obtain ⟨hc1, hc2⟩ := abs_sub_cA_le h1 h2
  rw [tubeChart_apply, tubeF_HA (p := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl h1 h2,
    pHA_apply (x := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl hc1 hc2]
  refine Prod.ext ?_ ?_
  · show (θA : Real.Angle) + ((wtε * ((1 / 4 + wtr * (1 : ℂ).re) * Real.cos (φA σ)) : ℝ) : Real.Angle) = _
    rw [Complex.one_re, mul_one, ← Real.Angle.coe_add]
    rfl
  · show (((1 / 4 + wtr * (1 : ℂ).re) * Real.sin (φA σ) : ℝ) : ℂ) + ((wtr * (1 : ℂ).im : ℝ) : ℂ) * Complex.I = _
    rw [Complex.one_re, Complex.one_im, mul_one, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    rfl

theorem tubeChart_one_hookB {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) :
    tubeChart ((σ : Real.Angle), 1) =
      (((θB - wtε * (lonD * Real.cos (φB σ)) : ℝ) : Real.Angle),
        ((lonD * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨hc1, hc2⟩ := abs_sub_cB_le h1 h2
  rw [tubeChart_apply, tubeF_HB (p := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl h1 h2,
    pHB_apply (x := ((σ : Real.Angle), (1 : ℂ))) (s := σ) rfl hc1 hc2]
  refine Prod.ext ?_ ?_
  · show (θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * (1 : ℂ).re) * Real.cos (φB σ)) : ℝ) : Real.Angle) = _
    rw [Complex.one_re, mul_one, ← Real.Angle.coe_add]
    congr 1
    unfold lonD
    ring
  · show (((1 / 4 + wtr * (1 : ℂ).re) * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I - ((wtr * (1 : ℂ).im : ℝ) : ℂ) = _
    rw [Complex.one_re, Complex.one_im, mul_one, mul_zero, Complex.ofReal_zero, sub_zero]
    rfl

/-! ### CP1: the two hook tips -/

/-- **CP1, hook A.** -/
theorem tubeChart_cA_one : tubeChart ((cA : Real.Angle), 1) = spanMap (tipA, 0) := by
  rw [tubeChart_one_hookA cA_mem.1 cA_mem.2, φA_cA, Real.cos_zero, Real.sin_zero, spanMap_apply]
  refine Prod.ext ?_ ?_
  · show (((θA + wtε * (lonD * 1)) : ℝ) : Real.Angle) = ((tipA : ℝ) : Real.Angle)
    rw [mul_one]
    rfl
  · show (((lonD * 0 : ℝ)) : ℂ) = (((0 : ℝ)) : ℂ) * WI tipA
    simp

/-- **CP1, hook B.** -/
theorem tubeChart_cB_one : tubeChart ((cB : Real.Angle), 1) = spanMap (tipB + 2 * π, 0) := by
  rw [tubeChart_one_hookB cB_mem.1 cB_mem.2, φB_cB, Real.cos_zero, Real.sin_zero, spanMap_apply]
  refine Prod.ext ?_ ?_
  · show (((θB - wtε * (lonD * 1)) : ℝ) : Real.Angle) = ((tipB + 2 * π : ℝ) : Real.Angle)
    rw [mul_one, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    rfl
  · show (((lonD * 0 : ℝ)) : ℂ) * Complex.I = (((0 : ℝ)) : ℂ) * WI (tipB + 2 * π)
    simp

theorem tipA_mem_spanDomain : (tipA, (0 : ℝ)) ∈ spanDomain := by
  have hp := pi_gt'
  refine mem_spanDomain.2 ⟨?_, ?_, ?_⟩
  · show |(0 : ℝ)| ≤ 1
    simp
  · show spanA - spanCap 0 ≤ tipA
    rw [spanCap_zero, tipA_eq]
    unfold spanA spanD
    norm_num
  · show tipA ≤ spanB + spanCap 0
    rw [spanCap_zero, tipA_eq]
    unfold spanB spanD
    linarith

theorem tipB_mem_spanDomain : (tipB + 2 * π, (0 : ℝ)) ∈ spanDomain := by
  have hp := pi_gt'
  refine mem_spanDomain.2 ⟨?_, ?_, ?_⟩
  · show |(0 : ℝ)| ≤ 1
    simp
  · show spanA - spanCap 0 ≤ tipB + 2 * π
    rw [spanCap_zero, tipB_eq]
    unfold spanA spanD
    linarith
  · show tipB + 2 * π ≤ spanB + spanCap 0
    rw [spanCap_zero, tipB_eq]
    unfold spanB spanD
    linarith

/-- The two source tips are distinct angles. -/
theorem cA_ne_cB : (cA : Real.Angle) ≠ (cB : Real.Angle) := by
  intro h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have he : cA - cB = -π := by unfold cA cB sW1 sW3; ring
  rw [he] at hk
  have hp := Real.pi_pos
  have hk' : (2 : ℝ) * k = -1 := by nlinarith
  have hk'' : (2 : ℤ) * k = -1 := by exact_mod_cast hk'
  omega

/-! ### Elementary exclusions -/

/-- If `x - y = 2πk` with `|x - y| < 4π`, then `k ∈ {-1, 0, 1}`. -/
theorem int_mem_of_abs_lt {x y : ℝ} {k : ℤ} (hk : x - y = 2 * π * k) (h1 : -(4 * π) < x - y)
    (h2 : x - y < 4 * π) : k = -1 ∨ k = 0 ∨ k = 1 := by
  have hp := Real.pi_pos
  have hk1 : (k : ℝ) < 2 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hk2 : (-2 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  have hk1' : k < 2 := by exact_mod_cast hk1
  have hk2' : -2 < k := by exact_mod_cast hk2
  omega

theorem AI_nonneg (θ : ℝ) : 0 ≤ AI θ := by
  unfold AI
  have := clamp01_le_one (2 * (θ - 1 / 2))
  have hp := Real.pi_pos
  nlinarith

theorem AI_le (θ : ℝ) : AI θ ≤ π / 2 := by
  unfold AI
  have := clamp01_nonneg (2 * (θ - 1 / 2))
  have hp := Real.pi_pos
  nlinarith

theorem cos_add_sin_AI_pos (θ : ℝ) : 0 < Real.cos (AI θ) + Real.sin (AI θ) := by
  have h0 := AI_nonneg θ
  have h1 := AI_le θ
  have hp := Real.pi_pos
  have hc : 0 ≤ Real.cos (AI θ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  have hs : 0 ≤ Real.sin (AI θ) := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hsq := Real.sin_sq_add_cos_sq (AI θ)
  nlinarith [mul_nonneg hc hs]

/-- Arc I never meets its own radial sheet. -/
theorem arcI_own_sheet {θ t : ℝ} (ht : t ≤ 1)
    (h : (t : ℂ) * WI θ = WI θ + (wtr : ℂ) * Complex.exp ((AI θ : ℂ) * Complex.I)) : False := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
    add_zero] at hre him
  rw [WI_re] at hre
  rw [WI_im] at him
  have hsum : t / 4 = 1 / 4 + wtr * (Real.cos (AI θ) + Real.sin (AI θ)) := by linear_combination hre + him
  have hpos := mul_pos wtr_pos' (cos_add_sin_AI_pos θ)
  linarith

/-- Arc III never meets its own radial sheet. -/
theorem arcIII_own_sheet {θ t : ℝ} (ht : -1 ≤ t)
    (h : (t : ℂ) * WI θ = -WI θ - (wtr : ℂ) * Complex.exp ((AI θ : ℂ) * Complex.I)) : False := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
    sub_zero, add_zero] at hre him
  rw [WI_re] at hre
  rw [WI_im] at him
  have hsum : t / 4 = -(1 / 4) - wtr * (Real.cos (AI θ) + Real.sin (AI θ)) := by linear_combination hre + him
  have hpos := mul_pos wtr_pos' (cos_add_sin_AI_pos θ)
  linarith

/-- An enlarged hook misses its own cap: the cap inequality forces `16 d² ≤ 1`. -/
theorem hook_cap_false {φ t : ℝ} (hφ1 : -(π / 2) ≤ φ) (hφ2 : φ ≤ π / 2) (ht : t = 4 * lonD * Real.sin φ)
    (htt : |t| ≤ 1) (hle : wtε * (lonD * Real.cos φ) ≤ spanCap t) : False := by
  have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  obtain ⟨ht1, ht2⟩ := abs_le.1 htt
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  unfold spanCap at hle
  have hd := lonD_eq
  have h4 : 4 * lonD * Real.cos φ ≤ Real.sqrt (1 - t ^ 2) := by
    unfold wtε spanD at hle
    nlinarith
  have h0 : 0 ≤ 4 * lonD * Real.cos φ := by rw [hd]; positivity
  have hsq : (4 * lonD * Real.cos φ) ^ 2 ≤ 1 - t ^ 2 := by
    nlinarith [Real.sq_sqrt h1t, Real.sqrt_nonneg (1 - t ^ 2)]
  rw [ht, hd] at hsq
  have hpy := Real.sin_sq_add_cos_sq φ
  nlinarith

/-! ### CP2 piece by piece -/

theorem ΘI_bounds {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) : -(15 / 128) < ΘI σ ∧ ΘI σ < 2 * π + 15 / 128 := by
  unfold ΘI
  unfold sW4 at h1
  unfold sW1 at h2
  constructor <;> linarith

theorem ΘIII_bounds {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) :
    -(15 / 128) < ΘIII σ ∧ ΘIII σ < 2 * π + 15 / 128 := by
  unfold ΘIII
  unfold sW2 at h1
  unfold sW3 at h2
  constructor <;> linarith

/-- Arc I of the `ζ = 1` longitude misses the whole spanning chain. -/
theorem arcI_ne_spanMap {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) {p : ℝ × ℝ} (hp : p ∈ spanDomain) :
    tubeChart ((σ : Real.Angle), 1) ≠ spanMap p := by
  intro he
  obtain ⟨s, t⟩ := p
  have hpi := pi_gt'
  obtain ⟨hθ1, hθ2⟩ := ΘI_bounds h1 h2
  obtain ⟨htt, -, -⟩ := mem_spanDomain.1 hp
  obtain ⟨hs1, hs2⟩ := spanDomain_bounds hp
  change -(1 / 8) ≤ s at hs1
  change s ≤ 2 * π + 1 / 8 at hs2
  change |t| ≤ 1 at htt
  rw [tubeChart_one_arcI h1 h2, spanMap_apply] at he
  have he1 : ((ΘI σ : ℝ) : Real.Angle) = ((s : ℝ) : Real.Angle) := congrArg Prod.fst he
  have he2 : (t : ℂ) * WI s = WI (ΘI σ) + (wtr : ℂ) * Complex.exp ((AI (ΘI σ) : ℂ) * Complex.I) :=
    (congrArg Prod.snd he).symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he1
  rcases int_mem_of_abs_lt hk (by linarith) (by linarith) with rfl | rfl | rfl
  · -- the other sheet `s = θ + 2π`, on the real axis
    push_cast at hk
    have hs : s = ΘI σ + 2 * π := by linarith
    rw [hs, WI_of_ge (by linarith), WI_of_le (by linarith), AI_of_le (by linarith)] at he2
    have him := congrArg Complex.im he2
    simp [lq, liq] at him
    have := wtr_pos'
    linarith
  · -- the own sheet
    push_cast at hk
    have hs : s = ΘI σ := by linarith
    rw [hs] at he2
    exact arcI_own_sheet (abs_le.1 htt).2 he2
  · -- the other sheet `s = θ - 2π`, on the imaginary axis
    push_cast at hk
    have hs : s = ΘI σ - 2 * π := by linarith
    rw [hs, WI_of_le (by linarith), WI_of_ge (by linarith), AI_of_ge (by linarith)] at he2
    have hre := congrArg Complex.re he2
    simp [lq, liq] at hre
    have := wtr_pos'
    linarith

/-- Arc III of the `ζ = 1` longitude misses the whole spanning chain. -/
theorem arcIII_ne_spanMap {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) {p : ℝ × ℝ} (hp : p ∈ spanDomain) :
    tubeChart ((σ : Real.Angle), 1) ≠ spanMap p := by
  intro he
  obtain ⟨s, t⟩ := p
  have hpi := pi_gt'
  obtain ⟨hθ1, hθ2⟩ := ΘIII_bounds h1 h2
  obtain ⟨htt, -, -⟩ := mem_spanDomain.1 hp
  obtain ⟨hs1, hs2⟩ := spanDomain_bounds hp
  change -(1 / 8) ≤ s at hs1
  change s ≤ 2 * π + 1 / 8 at hs2
  change |t| ≤ 1 at htt
  rw [tubeChart_one_arcIII h1 h2, spanMap_apply] at he
  have he1 : ((ΘIII σ : ℝ) : Real.Angle) = ((s : ℝ) : Real.Angle) := congrArg Prod.fst he
  have he2 : (t : ℂ) * WI s = -WI (ΘIII σ) - (wtr : ℂ) * Complex.exp ((AI (ΘIII σ) : ℂ) * Complex.I) :=
    (congrArg Prod.snd he).symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he1
  rcases int_mem_of_abs_lt hk (by linarith) (by linarith) with rfl | rfl | rfl
  · push_cast at hk
    have hs : s = ΘIII σ + 2 * π := by linarith
    rw [hs, WI_of_ge (by linarith), WI_of_le (by linarith), AI_of_le (by linarith)] at he2
    have him := congrArg Complex.im he2
    simp [lq, liq] at him
    have := wtr_pos'
    linarith
  · push_cast at hk
    have hs : s = ΘIII σ := by linarith
    rw [hs] at he2
    exact arcIII_own_sheet (abs_le.1 htt).1 he2
  · push_cast at hk
    have hs : s = ΘIII σ - 2 * π := by linarith
    rw [hs, WI_of_le (by linarith), WI_of_ge (by linarith), AI_of_ge (by linarith)] at he2
    have hre := congrArg Complex.re he2
    simp [lq, liq] at hre
    have := wtr_pos'
    linarith

/-- Hook A meets the spanning chain only at its tip, on the imaginary sheet. -/
theorem hookA_eq_spanMap {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) {p : ℝ × ℝ} (hp : p ∈ spanDomain)
    (he : tubeChart ((σ : Real.Angle), 1) = spanMap p) : σ = cA ∧ p = (tipA, 0) := by
  obtain ⟨s, t⟩ := p
  have hpi := pi_gt'
  obtain ⟨hφ1, hφ2⟩ := φA_mem h1 h2
  have hc0 : 0 ≤ Real.cos (φA σ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  have hc1 : Real.cos (φA σ) ≤ 1 := Real.cos_le_one _
  have hd := lonD_eq
  obtain ⟨htt, -, hsB⟩ := mem_spanDomain.1 hp
  obtain ⟨hs1, hs2⟩ := spanDomain_bounds hp
  change -(1 / 8) ≤ s at hs1
  change s ≤ 2 * π + 1 / 8 at hs2
  change |t| ≤ 1 at htt
  change s ≤ spanB + spanCap t at hsB
  rw [tubeChart_one_hookA h1 h2, spanMap_apply] at he
  have he1 : ((θA + wtε * (lonD * Real.cos (φA σ)) : ℝ) : Real.Angle) = ((s : ℝ) : Real.Angle) :=
    congrArg Prod.fst he
  have he2 : ((lonD * Real.sin (φA σ) : ℝ) : ℂ) = (t : ℂ) * WI s := congrArg Prod.snd he
  have hθ1 : θA ≤ θA + wtε * (lonD * Real.cos (φA σ)) := by
    have : 0 ≤ wtε * (lonD * Real.cos (φA σ)) := by rw [hd]; unfold wtε; positivity
    linarith
  have hθ2 : θA + wtε * (lonD * Real.cos (φA σ)) ≤ tipA := by
    unfold tipA
    have : wtε * (lonD * Real.cos (φA σ)) ≤ wtε * lonD := by
      rw [hd]; unfold wtε; nlinarith
    linarith
  rw [tipA_eq] at hθ2
  unfold θA at hθ1 hθ2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he1
  rcases int_mem_of_abs_lt hk (by unfold θA; linarith) (by unfold θA; linarith) with rfl | rfl | rfl
  · -- the real sheet `s = θ + 2π`: the enlarged hook would lie in its own cap
    push_cast at hk
    have hs : s = θA + wtε * (lonD * Real.cos (φA σ)) + 2 * π := by linarith
    rw [hs, WI_of_ge (by unfold θA; linarith)] at he2
    have hre := congrArg Complex.re he2
    simp [lq] at hre
    change lonD * Real.sin (φA σ) = t * 4⁻¹ at hre
    refine (hook_cap_false hφ1 hφ2 (t := t) (by linarith) htt ?_).elim
    rw [hs] at hsB
    unfold spanB at hsB
    unfold θA at hsB
    linarith
  · -- the imaginary sheet `s = θ`: only the tip
    push_cast at hk
    have hs : s = θA + wtε * (lonD * Real.cos (φA σ)) := by linarith
    rw [hs, WI_of_le (by unfold θA; linarith)] at he2
    have hre := congrArg Complex.re he2
    have him := congrArg Complex.im he2
    simp [liq] at hre him
    have hsin : Real.sin (φA σ) = 0 := by
      rcases hre with h | h
      · rw [hd] at h; norm_num at h
      · exact h
    have hφ0 : φA σ = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 hsin
    have hσ : σ = cA := by
      unfold φA at hφ0
      have hk := κH_pos
      have : σ - cA = 0 := by
        rcases mul_eq_zero.1 hφ0 with h | h
        · linarith
        · exact h
      linarith
    refine ⟨hσ, ?_⟩
    have ht0 : t = 0 := by linarith
    rw [hσ, φA_cA, Real.cos_zero, mul_one] at hs
    rw [hs, ht0]
    rfl
  · push_cast at hk
    unfold θA at hk
    linarith

/-- Hook B meets the spanning chain only at its tip, on the real sheet. -/
theorem hookB_eq_spanMap {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) {p : ℝ × ℝ} (hp : p ∈ spanDomain)
    (he : tubeChart ((σ : Real.Angle), 1) = spanMap p) : σ = cB ∧ p = (tipB + 2 * π, 0) := by
  obtain ⟨s, t⟩ := p
  have hpi := pi_gt'
  obtain ⟨hφ1, hφ2⟩ := φB_mem h1 h2
  have hc0 : 0 ≤ Real.cos (φB σ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  have hc1 : Real.cos (φB σ) ≤ 1 := Real.cos_le_one _
  have hd := lonD_eq
  obtain ⟨htt, hsA, -⟩ := mem_spanDomain.1 hp
  obtain ⟨hs1, hs2⟩ := spanDomain_bounds hp
  change -(1 / 8) ≤ s at hs1
  change s ≤ 2 * π + 1 / 8 at hs2
  change |t| ≤ 1 at htt
  change spanA - spanCap t ≤ s at hsA
  rw [tubeChart_one_hookB h1 h2, spanMap_apply] at he
  have he1 : ((θB - wtε * (lonD * Real.cos (φB σ)) : ℝ) : Real.Angle) = ((s : ℝ) : Real.Angle) :=
    congrArg Prod.fst he
  have he2 : ((lonD * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I = (t : ℂ) * WI s := congrArg Prod.snd he
  have hθ1 : θB - wtε * (lonD * Real.cos (φB σ)) ≤ θB := by
    have : 0 ≤ wtε * (lonD * Real.cos (φB σ)) := by rw [hd]; unfold wtε; positivity
    linarith
  have hθ2 : tipB ≤ θB - wtε * (lonD * Real.cos (φB σ)) := by
    unfold tipB
    have : wtε * (lonD * Real.cos (φB σ)) ≤ wtε * lonD := by
      rw [hd]; unfold wtε; nlinarith
    linarith
  rw [tipB_eq] at hθ2
  unfold θB at hθ1 hθ2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he1
  rcases int_mem_of_abs_lt hk (by unfold θB; linarith) (by unfold θB; linarith) with rfl | rfl | rfl
  · -- the real sheet `s = θ + 2π`: only the tip
    push_cast at hk
    have hs : s = θB - wtε * (lonD * Real.cos (φB σ)) + 2 * π := by linarith
    rw [hs, WI_of_ge (by unfold θB; linarith)] at he2
    have hre := congrArg Complex.re he2
    have him := congrArg Complex.im he2
    simp [lq] at hre him
    have hsin : Real.sin (φB σ) = 0 := by
      rcases him with h | h
      · rw [hd] at h; norm_num at h
      · exact h
    have hφ0 : φB σ = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 hsin
    have hσ : σ = cB := by
      unfold φB at hφ0
      have hk := κH_pos
      have : σ - cB = 0 := by
        rcases mul_eq_zero.1 hφ0 with h | h
        · linarith
        · exact h
      linarith
    refine ⟨hσ, ?_⟩
    have ht0 : t = 0 := by linarith
    rw [hσ, φB_cB, Real.cos_zero, mul_one] at hs
    rw [hs, ht0]
    rfl
  · -- the imaginary sheet `s = θ`: the enlarged hook would lie in its own cap
    push_cast at hk
    have hs : s = θB - wtε * (lonD * Real.cos (φB σ)) := by linarith
    rw [hs, WI_of_le (by unfold θB; linarith)] at he2
    have him := congrArg Complex.im he2
    simp [liq] at him
    change lonD * Real.sin (φB σ) = t * 4⁻¹ at him
    refine (hook_cap_false hφ1 hφ2 (t := t) (by linarith) htt ?_).elim
    rw [hs] at hsA
    unfold spanA at hsA
    unfold θB at hsA
    linarith
  · push_cast at hk
    unfold θB at hk
    linarith

/-! ### CP2: the exhaustive law -/

/-- **CP2.** The original `ζ = 1` longitude meets the spanning chain exactly at the two hook tips. -/
theorem tubeChart_one_eq_spanMap_iff (u : Real.Angle) (p : ℝ × ℝ) (hp : p ∈ spanDomain) :
    tubeChart (u, 1) = spanMap p ↔
      (u = (cA : Real.Angle) ∧ p = (tipA, 0)) ∨ (u = (cB : Real.Angle) ∧ p = (tipB + 2 * π, 0)) := by
  constructor
  · intro he
    obtain ⟨σ, hs1, hs2, rfl⟩ : ∃ σ : ℝ, sW4 < σ ∧ σ ≤ sW4 + 2 * π ∧ (σ : Real.Angle) = u :=
      ⟨sOf u, (sOf_mem u).1, (sOf_mem u).2, coe_sOf u⟩
    rcases lt_or_ge σ sW1 with h1 | h1
    · exact absurd he (arcI_ne_spanMap hs1 h1 hp)
    rcases le_or_gt σ sW2 with h2 | h2
    · obtain ⟨rfl, rfl⟩ := hookA_eq_spanMap h1 h2 hp he
      exact Or.inl ⟨rfl, rfl⟩
    rcases lt_or_ge σ sW3 with h3 | h3
    · exact absurd he (arcIII_ne_spanMap h2 h3 hp)
    · obtain ⟨rfl, rfl⟩ := hookB_eq_spanMap h3 hs2 hp he
      exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact tubeChart_cA_one
    · exact tubeChart_cB_one

/-- **Global nonvacuity.** Both literal pairs are genuine coincidences with capsule parameters, at distinct angles. -/
theorem longitude_span_nonvacuous :
    (tipA, (0 : ℝ)) ∈ spanDomain ∧ tubeChart ((cA : Real.Angle), 1) = spanMap (tipA, 0) ∧
      (tipB + 2 * π, (0 : ℝ)) ∈ spanDomain ∧ tubeChart ((cB : Real.Angle), 1) = spanMap (tipB + 2 * π, 0) ∧
        (cA : Real.Angle) ≠ (cB : Real.Angle) :=
  ⟨tipA_mem_spanDomain, tubeChart_cA_one, tipB_mem_spanDomain, tubeChart_cB_one, cA_ne_cB⟩

end Poincare4D.BingShrinking.Whitehead

#print axioms Poincare4D.BingShrinking.Whitehead.tubeChart_one_eq_spanMap_iff
#print axioms Poincare4D.BingShrinking.Whitehead.longitude_span_nonvacuous
