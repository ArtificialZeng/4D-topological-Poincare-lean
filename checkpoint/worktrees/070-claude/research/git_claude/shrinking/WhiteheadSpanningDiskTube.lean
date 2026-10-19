import WhiteheadSpanningDiskHeight

/-!
# Where the original clasp disk meets the original tube: collars and hatched disks

Freedman 1982, p. 407: "We may assume that each `Δ^j_k ∩ (⋃ b)` consists of a collar `c^j_k` on `∂Δ^j_k` and various
closed subdisks `ω`", `δ^j_k = Δ^j_k - int c^j_k`, and on the "hatched disks" (preimages of the solid tori, Diagram 6.1)
the level function takes prescribed values. For the original tube `tubeSet R = tubeChart '' (univ ×ˢ closedBall 0 R)`
(`0 ≤ R ≤ 2`; the existing product charts use `R = 2`) this file computes `Δ⁻¹(tubeSet R)` on the capsule EXACTLY
(`spanMap_mem_tubeSet_iff`): it is the union of

* the side collars `collarI R`, `collarIII R` (`(1 ∓ t) ‖WI s‖ ≤ R · wtr`, `a < s < b`; arc I and arc III);
* the cap collars `collarA R` (`b ≤ s`, `(1/4 - R · wtr)² ≤ ((s - b)/wtε)² + (t/4)²`; hook A) and `collarB R` (the same
  with `a - s`, `s ≤ a`; hook B);
* the two hatched disks `hatchA R = {(8192 (s - 1/8))² + (64 t)² ≤ R²}`, where the lower sheet crosses the tube at
  the tip of hook A, and `hatchB R = {(8192 (s - (2π - 1/8)))² + (64 t)² ≤ R²}`, where the upper sheet crosses it at
  the tip of hook B.

The proof runs through the six pieces of the original chart at an arbitrary cross-section point
(`tubeChart_arcI`, `tubeChart_arcIII`, `tubeChart_hookA`, `tubeChart_hookB`) and the angle coincidences
`coe_eq_cases`. Not claimed: the collar removal, the identification of the collars' inner edges with a longitude of
the tube boundary, box levels or a level function; nothing here concerns the actual Casson handle.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real

/-! ### The original chart at an arbitrary cross-section point -/

/-- The closed tube of source radius `R` about the original core. -/
def tubeSet (R : ℝ) : Set (Real.Angle × ℂ) := tubeChart '' (univ ×ˢ closedBall (0 : ℂ) R)

theorem wtr_pos : 0 < wtr := by norm_num [wtr]

theorem tubeChart_arcI {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) (ζ : ℂ) :
    tubeChart ((σ : Real.Angle), ζ) = arcMap WI AI false (ΘI σ) ζ := by
  have hp := pi_gt'
  rw [tubeChart_apply]
  rcases le_or_gt σ mI with h | h
  · rw [tubeF_Ia (p := ((σ : Real.Angle), ζ)) (s := σ) rfl h1 h,
      pIa_apply (x := ((σ : Real.Angle), ζ)) (s := σ) rfl
        (by rw [cIa_eq]; unfold sW4 at h1; linarith) (by rw [cIa_eq]; unfold mI at h; linarith)]
  · rw [tubeF_Ib (p := ((σ : Real.Angle), ζ)) (s := σ) rfl h h2,
      pIb_apply (x := ((σ : Real.Angle), ζ)) (s := σ) rfl
        (by rw [cIb_eq]; unfold mI at h; linarith) (by rw [cIb_eq]; unfold sW1 at h2; linarith)]

theorem tubeChart_arcIII {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) (ζ : ℂ) :
    tubeChart ((σ : Real.Angle), ζ) = arcMap WIII AIII true (ΘIII σ) ζ := by
  have hp := pi_gt'
  rw [tubeChart_apply]
  rcases le_or_gt σ mIII with h | h
  · rw [tubeF_IIIa (p := ((σ : Real.Angle), ζ)) (s := σ) rfl h1 h,
      pIIIa_apply (x := ((σ : Real.Angle), ζ)) (s := σ) rfl
        (by rw [cIIIa_eq]; unfold sW2 at h1; linarith) (by rw [cIIIa_eq]; unfold mIII at h; linarith)]
  · rw [tubeF_IIIb (p := ((σ : Real.Angle), ζ)) (s := σ) rfl h h2,
      pIIIb_apply (x := ((σ : Real.Angle), ζ)) (s := σ) rfl
        (by rw [cIIIb_eq]; unfold mIII at h; linarith) (by rw [cIIIb_eq]; unfold sW3 at h2; linarith)]

theorem tubeChart_hookA {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) (ζ : ℂ) :
    tubeChart ((σ : Real.Angle), ζ) =
      ((θA : Real.Angle) + ((wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ)) : ℝ) : Real.Angle),
        (((1 / 4 + wtr * ζ.re) * Real.sin (φA σ) : ℝ) : ℂ) + ((wtr * ζ.im : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨hc1, hc2⟩ := abs_sub_cA_le h1 h2
  rw [tubeChart_apply, tubeF_HA (p := ((σ : Real.Angle), ζ)) (s := σ) rfl h1 h2,
    pHA_apply (x := ((σ : Real.Angle), ζ)) (s := σ) rfl hc1 hc2]

theorem tubeChart_hookB {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) (ζ : ℂ) :
    tubeChart ((σ : Real.Angle), ζ) =
      ((θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φB σ)) : ℝ) : Real.Angle),
        (((1 / 4 + wtr * ζ.re) * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I - ((wtr * ζ.im : ℝ) : ℂ)) := by
  obtain ⟨hc1, hc2⟩ := abs_sub_cB_le h1 h2
  rw [tubeChart_apply, tubeF_HB (p := ((σ : Real.Angle), ζ)) (s := σ) rfl h1 h2,
    pHB_apply (x := ((σ : Real.Angle), ζ)) (s := σ) rfl hc1 hc2]

/-- Two reals with the same angle and difference in `(-4π, 4π)` differ by `-2π`, `0` or `2π`. -/
theorem coe_eq_cases {x y : ℝ} (h : (x : Real.Angle) = y) (h1 : x - y < 4 * π) (h2 : -(4 * π) < x - y) :
    x = y - 2 * π ∨ x = y ∨ x = y + 2 * π := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hπ := Real.pi_pos
  have hk1 : k < 2 := by
    by_contra hc
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast not_lt.1 hc
    nlinarith [mul_le_mul_of_nonneg_left hk' hπ.le]
  have hk2 : -2 < k := by
    by_contra hc
    have hk' : (k : ℝ) ≤ -2 := by exact_mod_cast not_lt.1 hc
    nlinarith [mul_le_mul_of_nonneg_left hk' hπ.le]
  interval_cases k
  · left; push_cast at hk; linarith
  · right; left; push_cast at hk; linarith
  · right; right; push_cast at hk; linarith

/-! ### The six regions of the capsule -/

/-- The side collar along `t = 1` (arc I). -/
def collarI (R : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ spanDomain ∧ spanA < p.1 ∧ p.1 < spanB ∧ (1 - p.2) * ‖WI p.1‖ ≤ R * wtr}

/-- The side collar along `t = -1` (arc III). -/
def collarIII (R : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ spanDomain ∧ spanA < p.1 ∧ p.1 < spanB ∧ (1 + p.2) * ‖WI p.1‖ ≤ R * wtr}

/-- The cap collar along the right cap (hook A). -/
def collarA (R : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ spanDomain ∧ spanB ≤ p.1 ∧ (1 / 4 - R * wtr) ^ 2 ≤ ((p.1 - spanB) / wtε) ^ 2 + (p.2 / 4) ^ 2}

/-- The cap collar along the left cap (hook B). -/
def collarB (R : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ spanDomain ∧ p.1 ≤ spanA ∧ (1 / 4 - R * wtr) ^ 2 ≤ ((spanA - p.1) / wtε) ^ 2 + (p.2 / 4) ^ 2}

/-- The hatched disk of the lower sheet at the tip of hook A. -/
def hatchA (R : ℝ) : Set (ℝ × ℝ) := {p | (8192 * (p.1 - 1 / 8)) ^ 2 + (64 * p.2) ^ 2 ≤ R ^ 2}

/-- The hatched disk of the upper sheet at the tip of hook B. -/
def hatchB (R : ℝ) : Set (ℝ × ℝ) := {p | (8192 * (p.1 - (2 * π - 1 / 8))) ^ 2 + (64 * p.2) ^ 2 ≤ R ^ 2}

theorem mem_collarI {R : ℝ} {p : ℝ × ℝ} : p ∈ collarI R ↔
    p ∈ spanDomain ∧ spanA < p.1 ∧ p.1 < spanB ∧ (1 - p.2) * ‖WI p.1‖ ≤ R * wtr := Iff.rfl
theorem mem_collarIII {R : ℝ} {p : ℝ × ℝ} : p ∈ collarIII R ↔
    p ∈ spanDomain ∧ spanA < p.1 ∧ p.1 < spanB ∧ (1 + p.2) * ‖WI p.1‖ ≤ R * wtr := Iff.rfl
theorem mem_collarA {R : ℝ} {p : ℝ × ℝ} : p ∈ collarA R ↔
    p ∈ spanDomain ∧ spanB ≤ p.1 ∧ (1 / 4 - R * wtr) ^ 2 ≤ ((p.1 - spanB) / wtε) ^ 2 + (p.2 / 4) ^ 2 := Iff.rfl
theorem mem_collarB {R : ℝ} {p : ℝ × ℝ} : p ∈ collarB R ↔
    p ∈ spanDomain ∧ p.1 ≤ spanA ∧ (1 / 4 - R * wtr) ^ 2 ≤ ((spanA - p.1) / wtε) ^ 2 + (p.2 / 4) ^ 2 := Iff.rfl
theorem mem_hatchA {R : ℝ} {p : ℝ × ℝ} : p ∈ hatchA R ↔
    (8192 * (p.1 - 1 / 8)) ^ 2 + (64 * p.2) ^ 2 ≤ R ^ 2 := Iff.rfl
theorem mem_hatchB {R : ℝ} {p : ℝ × ℝ} : p ∈ hatchB R ↔
    (8192 * (p.1 - (2 * π - 1 / 8))) ^ 2 + (64 * p.2) ^ 2 ≤ R ^ 2 := Iff.rfl

/-! ### Each region lies over the tube -/

theorem spanMap_mem_tubeSet_of_collarI {R : ℝ} {p : ℝ × ℝ} (hp : p ∈ collarI R) : spanMap p ∈ tubeSet R := by
  have hπ := pi_gt'
  obtain ⟨hd, ha, hb, hc⟩ := mem_collarI.1 hp
  have ht1 : p.2 ≤ 1 := (abs_le.1 (mem_spanDomain.1 hd).1).2
  set c : ℝ := (1 - p.2) / wtr with hcdef
  have hc0 : 0 ≤ c := div_nonneg (by linarith) wtr_pos.le
  have hcw : wtr * c = 1 - p.2 := by rw [hcdef, mul_div_cancel₀ _ wtr_pos.ne']
  have h1 : sW4 < (p.1 + 3 * π - 3 / 4) / 4 := by unfold sW4; unfold spanA at ha; linarith
  have h2 : (p.1 + 3 * π - 3 / 4) / 4 < sW1 := by unfold sW1; unfold spanB at hb; linarith
  have hΘ : ΘI ((p.1 + 3 * π - 3 / 4) / 4) = p.1 := by unfold ΘI; ring
  refine ⟨((((p.1 + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle), frameInv (AI p.1) false (-(c : ℂ) * WI p.1)),
    ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_frameInv, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc0, hcdef, div_mul_eq_mul_div, div_le_iff₀ wtr_pos]
    exact hc
  · rw [tubeChart_arcI h1 h2, hΘ]
    show ((p.1 : Real.Angle), WI p.1 + (wtr : ℂ) * frameMap (AI p.1) false
        (frameInv (AI p.1) false (-(c : ℂ) * WI p.1))) = ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1)
    rw [frameMap_frameInv]
    have hcwC : (wtr : ℂ) * (c : ℂ) = 1 - (p.2 : ℂ) := by
      rw [← Complex.ofReal_mul, hcw]; push_cast; ring
    congr 1
    linear_combination (-(WI p.1)) * hcwC

theorem spanMap_mem_tubeSet_of_collarIII {R : ℝ} {p : ℝ × ℝ} (hp : p ∈ collarIII R) :
    spanMap p ∈ tubeSet R := by
  have hπ := pi_gt'
  obtain ⟨hd, ha, hb, hc⟩ := mem_collarIII.1 hp
  have ht1 : -1 ≤ p.2 := (abs_le.1 (mem_spanDomain.1 hd).1).1
  set c : ℝ := (1 + p.2) / wtr with hcdef
  have hc0 : 0 ≤ c := div_nonneg (by linarith) wtr_pos.le
  have hcw : wtr * c = 1 + p.2 := by rw [hcdef, mul_div_cancel₀ _ wtr_pos.ne']
  have h1 : sW2 < (9 * π - 3 / 4 - p.1) / 4 := by unfold sW2; unfold spanB at hb; linarith
  have h2 : (9 * π - 3 / 4 - p.1) / 4 < sW3 := by unfold sW3; unfold spanA at ha; linarith
  have hΘ : ΘIII ((9 * π - 3 / 4 - p.1) / 4) = p.1 := by unfold ΘIII; ring
  refine ⟨((((9 * π - 3 / 4 - p.1) / 4 : ℝ) : Real.Angle), frameInv (AIII p.1) true ((c : ℂ) * WI p.1)),
    ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_frameInv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc0, hcdef, div_mul_eq_mul_div, div_le_iff₀ wtr_pos]
    exact hc
  · rw [tubeChart_arcIII h1 h2, hΘ]
    show ((p.1 : Real.Angle), WIII p.1 + (wtr : ℂ) * frameMap (AIII p.1) true
        (frameInv (AIII p.1) true ((c : ℂ) * WI p.1))) = ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1)
    rw [frameMap_frameInv]
    have hcwC : (wtr : ℂ) * (c : ℂ) = 1 + (p.2 : ℂ) := by
      rw [← Complex.ofReal_mul, hcw]; push_cast; ring
    congr 1
    unfold WIII
    linear_combination (WI p.1) * hcwC

/-- Polar coordinates of a point `(X, Y)` with `X ≥ 0` (the right half-plane), radius at least `ρ₀ > 0`. -/
theorem exists_hook_polar {X Y ρ₀ : ℝ} (hX : 0 ≤ X) (hρ₀ : 0 < ρ₀) (h : ρ₀ ^ 2 ≤ X ^ 2 + Y ^ 2) :
    ∃ ρ φ : ℝ, ρ₀ ≤ ρ ∧ ρ ^ 2 = X ^ 2 + Y ^ 2 ∧ -(π / 2) ≤ φ ∧ φ ≤ π / 2 ∧
      ρ * Real.cos φ = X ∧ ρ * Real.sin φ = Y := by
  set ρ := Real.sqrt (X ^ 2 + Y ^ 2) with hρdef
  have hρ : ρ₀ ≤ ρ := (Real.le_sqrt' hρ₀).2 h
  have hρpos : 0 < ρ := lt_of_lt_of_le hρ₀ hρ
  have hρne : ρ ≠ 0 := hρpos.ne'
  have hρsq : ρ ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have hYρ : |Y| ≤ ρ := Real.abs_le_sqrt (by nlinarith [sq_nonneg X])
  obtain ⟨hY1, hY2⟩ := abs_le.1 hYρ
  have hq1 : -1 ≤ Y / ρ := by rw [le_div_iff₀ hρpos]; linarith
  have hq2 : Y / ρ ≤ 1 := by rw [div_le_one hρpos]; exact hY2
  refine ⟨ρ, Real.arcsin (Y / ρ), hρ, hρsq, Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _, ?_, ?_⟩
  · rw [Real.cos_arcsin]
    have e : 1 - (Y / ρ) ^ 2 = (X / ρ) ^ 2 := by
      rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 hρne), sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hρne)]
      linarith
    rw [e, Real.sqrt_sq (div_nonneg hX hρpos.le), mul_comm, div_mul_cancel₀ _ hρne]
  · rw [Real.sin_arcsin hq1 hq2, mul_comm, div_mul_cancel₀ _ hρne]

theorem wtε_pos : 0 < wtε := by norm_num [wtε]

/-- The source parameter of hook A with polar angle `φ`. -/
theorem hookA_param {φ : ℝ} (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) :
    sW1 ≤ cA - φ / κH ∧ cA - φ / κH ≤ sW2 ∧ φA (cA - φ / κH) = φ := by
  have hk := κH_pos
  have hm := κH_mul_LH
  have hq1 : φ / κH ≤ LH / 2 := by rw [div_le_iff₀ hk]; nlinarith
  have hq2 : -(LH / 2) ≤ φ / κH := by rw [le_div_iff₀ hk]; nlinarith
  refine ⟨by unfold cA; linarith, by rw [sW2_eq]; linarith, ?_⟩
  have e' : -κH * (cA - φ / κH - cA) = φ / κH * κH := by ring
  unfold φA
  rw [e', div_mul_cancel₀ _ hk.ne']

/-- The source parameter of hook B with polar angle `φ`. -/
theorem hookB_param {φ : ℝ} (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) :
    sW3 ≤ cB + φ / κH ∧ cB + φ / κH ≤ sW4 + 2 * π ∧ φB (cB + φ / κH) = φ := by
  have hk := κH_pos
  have hm := κH_mul_LH
  have hq1 : φ / κH ≤ LH / 2 := by rw [div_le_iff₀ hk]; nlinarith
  have hq2 : -(LH / 2) ≤ φ / κH := by rw [le_div_iff₀ hk]; nlinarith
  refine ⟨by unfold cB; linarith, by rw [sW4_eq]; linarith, ?_⟩
  have e' : κH * (cB + φ / κH - cB) = φ / κH * κH := by ring
  unfold φB
  rw [e', div_mul_cancel₀ _ hk.ne']

/-- On a cap, `ρ ≤ 1/4`: the capsule lies inside the outer half-ellipse of the hook. -/
theorem cap_radius_le {X t : ℝ} (ht : |t| ≤ 1) (hX : 0 ≤ X) (hXc : wtε * X ≤ spanCap t) :
    X ^ 2 + (t / 4) ^ 2 ≤ (1 / 4) ^ 2 := by
  have hs : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.1 ht]
  have h1 : X ≤ Real.sqrt (1 - t ^ 2) / 4 := by
    unfold spanCap spanD at hXc; unfold wtε at hXc; linarith
  have h2 : X ^ 2 ≤ (Real.sqrt (1 - t ^ 2) / 4) ^ 2 := pow_le_pow_left₀ hX h1 2
  rw [div_pow, Real.sq_sqrt hs] at h2
  nlinarith

theorem spanMap_mem_tubeSet_of_collarA {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ collarA R) :
    spanMap p ∈ tubeSet R := by
  have hπ := pi_gt'
  obtain ⟨hd, hb, hc⟩ := mem_collarA.1 hp
  obtain ⟨ht, -, hu⟩ := mem_spanDomain.1 hd
  have hρ₀ : 0 < 1 / 4 - R * wtr := by unfold wtr; linarith
  have hX0 : 0 ≤ (p.1 - spanB) / wtε := div_nonneg (sub_nonneg.2 hb) wtε_pos.le
  obtain ⟨ρ, φ, hρ, hρsq, hφ1, hφ2, hX, hY⟩ := exists_hook_polar hX0 hρ₀ hc
  have hXc : wtε * ((p.1 - spanB) / wtε) ≤ spanCap p.2 := by
    rw [mul_div_cancel₀ _ wtε_pos.ne']; linarith
  have hρle : ρ ≤ 1 / 4 := by
    have := cap_radius_le ht hX0 hXc
    nlinarith
  obtain ⟨h1, h2, hφA⟩ := hookA_param hφ1 hφ2
  have hWs : WI p.1 = lq := WI_of_ge (by unfold spanB at hb; linarith)
  refine ⟨(((cA - φ / κH : ℝ) : Real.Angle), (((ρ - 1 / 4) / wtr : ℝ) : ℂ)), ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos wtr_pos,
      div_le_iff₀ wtr_pos, abs_le]
    constructor <;> linarith
  · rw [tubeChart_hookA h1 h2, hφA, Complex.ofReal_re, Complex.ofReal_im]
    have e1 : 1 / 4 + wtr * ((ρ - 1 / 4) / wtr) = ρ := by
      rw [mul_div_cancel₀ _ wtr_pos.ne']; ring
    rw [e1]
    show _ = ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1)
    rw [hWs]
    refine Prod.ext ?_ ?_
    · show (θA : Real.Angle) + ((wtε * (ρ * Real.cos φ) : ℝ) : Real.Angle) = (p.1 : Real.Angle)
      rw [← Real.Angle.coe_add, hX, mul_div_cancel₀ _ wtε_pos.ne',
        show θA + (p.1 - spanB) = p.1 - 2 * π by unfold θA spanB; ring,
        Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
    · show (((ρ * Real.sin φ : ℝ)) : ℂ) + ((wtr * 0 : ℝ) : ℂ) * Complex.I = (p.2 : ℂ) * lq
      rw [hY, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, lq]
      push_cast
      ring

theorem spanMap_mem_tubeSet_of_collarB {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ collarB R) :
    spanMap p ∈ tubeSet R := by
  have hπ := pi_gt'
  obtain ⟨hd, ha, hc⟩ := mem_collarB.1 hp
  obtain ⟨ht, hl, -⟩ := mem_spanDomain.1 hd
  have hρ₀ : 0 < 1 / 4 - R * wtr := by unfold wtr; linarith
  have hX0 : 0 ≤ (spanA - p.1) / wtε := div_nonneg (sub_nonneg.2 ha) wtε_pos.le
  obtain ⟨ρ, φ, hρ, hρsq, hφ1, hφ2, hX, hY⟩ := exists_hook_polar hX0 hρ₀ hc
  have hXc : wtε * ((spanA - p.1) / wtε) ≤ spanCap p.2 := by
    rw [mul_div_cancel₀ _ wtε_pos.ne']; linarith
  have hρle : ρ ≤ 1 / 4 := by
    have := cap_radius_le ht hX0 hXc
    nlinarith
  obtain ⟨h1, h2, hφB⟩ := hookB_param hφ1 hφ2
  have hWs : WI p.1 = liq := WI_of_le (by unfold spanA at ha; linarith)
  refine ⟨(((cB + φ / κH : ℝ) : Real.Angle), (((ρ - 1 / 4) / wtr : ℝ) : ℂ)), ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos wtr_pos,
      div_le_iff₀ wtr_pos, abs_le]
    constructor <;> linarith
  · rw [tubeChart_hookB h1 h2, hφB, Complex.ofReal_re, Complex.ofReal_im]
    have e1 : 1 / 4 + wtr * ((ρ - 1 / 4) / wtr) = ρ := by
      rw [mul_div_cancel₀ _ wtr_pos.ne']; ring
    rw [e1]
    show _ = ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1)
    rw [hWs]
    refine Prod.ext ?_ ?_
    · show (θB : Real.Angle) + ((-wtε * (ρ * Real.cos φ) : ℝ) : Real.Angle) = (p.1 : Real.Angle)
      rw [← Real.Angle.coe_add, hX]
      congr 1
      rw [neg_mul, mul_div_cancel₀ _ wtε_pos.ne']
      unfold θB spanA; ring
    · show (((ρ * Real.sin φ : ℝ)) : ℂ) * Complex.I - ((wtr * 0 : ℝ) : ℂ) = (p.2 : ℂ) * liq
      rw [hY, mul_zero, Complex.ofReal_zero, sub_zero, liq]
      push_cast
      ring

theorem spanMap_mem_tubeSet_of_hatchA {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ hatchA R) :
    spanMap p ∈ tubeSet R := by
  have hπ := pi_gt'
  have hh := mem_hatchA.1 hp
  have hs : |8192 * (p.1 - 1 / 8)| ≤ R := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (64 * p.2)]) hR0 |> abs_le.2
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hWs : WI p.1 = liq := WI_of_le (by linarith)
  have hφ : φA cA = 0 := by unfold φA; ring
  refine ⟨((cA : Real.Angle), ⟨8192 * (p.1 - 1 / 8), 64 * p.2⟩), ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_def, Complex.normSq_mk,
      show Real.sqrt (8192 * (p.1 - 1 / 8) * (8192 * (p.1 - 1 / 8)) + 64 * p.2 * (64 * p.2)) =
        Real.sqrt ((8192 * (p.1 - 1 / 8)) ^ 2 + (64 * p.2) ^ 2) by ring_nf]
    calc Real.sqrt ((8192 * (p.1 - 1 / 8)) ^ 2 + (64 * p.2) ^ 2) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hh
      _ = R := Real.sqrt_sq hR0
  · have hA1 : sW1 ≤ cA := by unfold cA; have := LH_pos; linarith
    have hA2 : cA ≤ sW2 := by rw [sW2_eq]; have := LH_pos; linarith
    rw [tubeChart_hookA hA1 hA2, hφ, Real.cos_zero, Real.sin_zero]
    show _ = ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1)
    rw [hWs]
    refine Prod.ext ?_ ?_
    · show (θA : Real.Angle) + ((wtε * ((1 / 4 + wtr * (8192 * (p.1 - 1 / 8))) * 1) : ℝ) : Real.Angle) =
        (p.1 : Real.Angle)
      rw [← Real.Angle.coe_add]
      congr 1
      unfold θA wtε wtr; ring
    · show ((((1 / 4 + wtr * (8192 * (p.1 - 1 / 8))) * 0 : ℝ)) : ℂ) + ((wtr * (64 * p.2) : ℝ) : ℂ) * Complex.I =
        (p.2 : ℂ) * liq
      unfold wtr liq
      push_cast
      ring

theorem spanMap_mem_tubeSet_of_hatchB {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ hatchB R) :
    spanMap p ∈ tubeSet R := by
  have hπ := pi_gt'
  have hh := mem_hatchB.1 hp
  have hs : |8192 * (p.1 - (2 * π - 1 / 8))| ≤ R :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (64 * p.2)]) hR0 |> abs_le.2
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hWs : WI p.1 = lq := WI_of_ge (by linarith)
  have hφ : φB cB = 0 := by unfold φB; ring
  refine ⟨((cB : Real.Angle), ⟨-(8192 * (p.1 - (2 * π - 1 / 8))), -(64 * p.2)⟩), ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_def, Complex.normSq_mk,
      show Real.sqrt (-(8192 * (p.1 - (2 * π - 1 / 8))) * -(8192 * (p.1 - (2 * π - 1 / 8))) +
          -(64 * p.2) * -(64 * p.2)) = Real.sqrt ((8192 * (p.1 - (2 * π - 1 / 8))) ^ 2 + (64 * p.2) ^ 2) by
        ring_nf]
    calc Real.sqrt ((8192 * (p.1 - (2 * π - 1 / 8))) ^ 2 + (64 * p.2) ^ 2) ≤ Real.sqrt (R ^ 2) :=
          Real.sqrt_le_sqrt hh
      _ = R := Real.sqrt_sq hR0
  · have hB1 : sW3 ≤ cB := by unfold cB; have := LH_pos; linarith
    have hB2 : cB ≤ sW4 + 2 * π := by rw [sW4_eq]; have := LH_pos; linarith
    rw [tubeChart_hookB hB1 hB2, hφ, Real.cos_zero, Real.sin_zero]
    show _ = ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1)
    rw [hWs]
    refine Prod.ext ?_ ?_
    · show (θB : Real.Angle) +
          ((-wtε * ((1 / 4 + wtr * -(8192 * (p.1 - (2 * π - 1 / 8)))) * 1) : ℝ) : Real.Angle) =
        (p.1 : Real.Angle)
      rw [← Real.Angle.coe_add,
        show θB + -wtε * ((1 / 4 + wtr * -(8192 * (p.1 - (2 * π - 1 / 8)))) * 1) = p.1 - 2 * π by
          unfold θB wtε wtr; ring,
        Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
    · show ((((1 / 4 + wtr * -(8192 * (p.1 - (2 * π - 1 / 8)))) * 0 : ℝ)) : ℂ) * Complex.I -
          ((wtr * -(64 * p.2) : ℝ) : ℂ) = (p.2 : ℂ) * lq
      unfold wtr lq
      push_cast
      ring

/-! ### Every point over the tube lies in one of the regions -/

theorem mem_regions_of_spanMap_mem_tubeSet {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ spanDomain)
    (h : spanMap p ∈ tubeSet R) :
    p ∈ collarI R ∨ p ∈ collarIII R ∨ p ∈ collarA R ∨ p ∈ collarB R ∨ p ∈ hatchA R ∨ p ∈ hatchB R := by
  have hπ := pi_gt'
  obtain ⟨⟨u, ζ⟩, ⟨-, hζ'⟩, hxp⟩ := h
  have hζ : ‖ζ‖ ≤ R := mem_closedBall_zero_iff.1 hζ'
  obtain ⟨σ, hs1, hs2, rfl⟩ : ∃ σ : ℝ, sW4 < σ ∧ σ ≤ sW4 + 2 * π ∧ (σ : Real.Angle) = u :=
    ⟨sOf u, (sOf_mem u).1, (sOf_mem u).2, coe_sOf u⟩
  obtain ⟨hb1, hb2⟩ := spanDomain_bounds hp
  obtain ⟨ht, -, -⟩ := mem_spanDomain.1 hp
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨hre1, hre2⟩ := abs_le.1 (Complex.abs_re_le_norm ζ)
  have hRw : R * wtr ≤ 1 / 128 := by unfold wtr; linarith
  change tubeChart ((σ : Real.Angle), ζ) = ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1) at hxp
  rcases lt_or_ge σ sW1 with h1 | h1
  · -- arc I
    rw [tubeChart_arcI hs1 h1] at hxp
    have hang : ((ΘI σ : ℝ) : Real.Angle) = p.1 := congrArg Prod.fst hxp
    have hw : WI (ΘI σ) + (wtr : ℂ) * frameMap (AI (ΘI σ)) false ζ = (p.2 : ℂ) * WI p.1 :=
      congrArg Prod.snd hxp
    have hΘ1 : spanA < ΘI σ := by unfold ΘI spanA; unfold sW4 at hs1; linarith
    have hΘ2 : ΘI σ < spanB := by unfold ΘI spanB; unfold sW1 at h1; linarith
    have hF := Complex.abs_re_le_norm (frameMap (AI (ΘI σ)) false ζ)
    have hG := Complex.abs_im_le_norm (frameMap (AI (ΘI σ)) false ζ)
    rw [norm_frameMap] at hF hG
    obtain ⟨hF1, hF2⟩ := abs_le.1 hF
    obtain ⟨hG1, hG2⟩ := abs_le.1 hG
    unfold spanA at hΘ1
    unfold spanB at hΘ2
    rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
    · exfalso
      have hWp : WI p.1 = lq := WI_of_ge (by linarith)
      have hWq : WI (ΘI σ) = liq := WI_of_le (by linarith)
      rw [hWp, hWq] at hw
      have hi := congrArg Complex.im hw
      simp only [Complex.add_im, Complex.im_ofReal_mul, liq_im_eq, lq_im_eq] at hi
      unfold wtr at hi
      nlinarith
    · left
      refine mem_collarI.2 ⟨hp, by unfold spanA; linarith, by unfold spanB; linarith, ?_⟩
      rw [e] at hw
      have e2 : (wtr : ℂ) * frameMap (AI p.1) false ζ = ((p.2 - 1 : ℝ) : ℂ) * WI p.1 := by
        push_cast; linear_combination hw
      have e3 := congrArg norm e2
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_frameMap, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos wtr_pos, abs_of_nonpos (by linarith : p.2 - 1 ≤ 0)] at e3
      nlinarith [mul_le_mul_of_nonneg_left hζ wtr_pos.le]
    · exfalso
      have hWp : WI p.1 = liq := WI_of_le (by linarith)
      have hWq : WI (ΘI σ) = lq := WI_of_ge (by linarith)
      rw [hWp, hWq] at hw
      have hr := congrArg Complex.re hw
      simp only [Complex.add_re, Complex.re_ofReal_mul, liq_re_eq, lq_re_eq] at hr
      unfold wtr at hr
      nlinarith
  · rcases le_or_gt σ sW2 with h2 | h2
    · -- hook A
      rw [tubeChart_hookA h1 h2 ζ] at hxp
      obtain ⟨hφ1, hφ2⟩ := φA_mem h1 h2
      set φ := φA σ with hφdef
      set ρ := 1 / 4 + wtr * ζ.re with hρdef
      have hρ1 : 1 / 4 - R * wtr ≤ ρ := by
        rw [hρdef]; nlinarith [mul_le_mul_of_nonneg_left hre1 wtr_pos.le, mul_le_mul_of_nonneg_left hζ wtr_pos.le]
      have hρ2 : ρ ≤ 1 / 4 + R * wtr := by
        rw [hρdef]; nlinarith [mul_le_mul_of_nonneg_left hre2 wtr_pos.le, mul_le_mul_of_nonneg_left hζ wtr_pos.le]
      have hρpos : 0 < ρ := by linarith
      have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
      have hcos1 := Real.cos_le_one φ
      have hang : ((θA + wtε * (ρ * Real.cos φ) : ℝ) : Real.Angle) = p.1 := by
        rw [Real.Angle.coe_add]; exact congrArg Prod.fst hxp
      have hw : ((ρ * Real.sin φ : ℝ) : ℂ) + ((wtr * ζ.im : ℝ) : ℂ) * Complex.I = (p.2 : ℂ) * WI p.1 :=
        congrArg Prod.snd hxp
      have hθ1 : 0 ≤ wtε * (ρ * Real.cos φ) := mul_nonneg wtε_pos.le (mul_nonneg hρpos.le hcos)
      have hθ2 : wtε * (ρ * Real.cos φ) ≤ wtε * ρ :=
        mul_le_mul_of_nonneg_left (by nlinarith) wtε_pos.le
      unfold θA wtε at hang hθ1 hθ2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · -- the right cap: collar A
        right; right; left
        have hWp : WI p.1 = lq := WI_of_ge (by linarith)
        rw [hWp] at hw
        have hr := congrArg Complex.re hw
        simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
          lq_re_eq] at hr
        refine mem_collarA.2 ⟨hp, by unfold spanB; linarith, ?_⟩
        have hX : (p.1 - spanB) / wtε = ρ * Real.cos φ := by
          rw [div_eq_iff wtε_pos.ne']; unfold spanB wtε; linarith
        have hY : p.2 / 4 = ρ * Real.sin φ := by linarith
        rw [hX, hY, show (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 by
          have := Real.cos_sq_add_sin_sq φ; linear_combination ρ ^ 2 * this]
        exact pow_le_pow_left₀ (by unfold wtr; linarith) hρ1 2
      · -- the tip of hook A on the lower sheet: hatch A
        right; right; right; right; left
        have hWp : WI p.1 = liq := WI_of_le (by linarith)
        rw [hWp] at hw
        have hr := congrArg Complex.re hw
        have hi := congrArg Complex.im hw
        simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
          liq_re_eq] at hr
        simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add,
          liq_im_eq] at hi
        have hsin : Real.sin φ = 0 := (mul_eq_zero.1 hr).resolve_left hρpos.ne'
        have hφ0 : φ = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 hsin
        rw [hφ0, Real.cos_zero, mul_one] at e
        have hre' : ζ.re = 8192 * (p.1 - 1 / 8) := by
          rw [← e, hρdef]; unfold wtr; ring
        have him' : ζ.im = 64 * p.2 := by unfold wtr at hi; linarith
        refine mem_hatchA.2 ?_
        rw [← hre', ← him', show ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring]
        exact pow_le_pow_left₀ (norm_nonneg ζ) hζ 2
      · exfalso
        unfold wtr at hρ2
        linarith
    · rcases lt_or_ge σ sW3 with h3 | h3
      · -- arc III
        rw [tubeChart_arcIII h2 h3] at hxp
        have hang : ((ΘIII σ : ℝ) : Real.Angle) = p.1 := congrArg Prod.fst hxp
        have hw : WIII (ΘIII σ) + (wtr : ℂ) * frameMap (AIII (ΘIII σ)) true ζ = (p.2 : ℂ) * WI p.1 :=
          congrArg Prod.snd hxp
        unfold WIII at hw
        have hΘ1 : spanA < ΘIII σ := by unfold ΘIII spanA; unfold sW3 at h3; linarith
        have hΘ2 : ΘIII σ < spanB := by unfold ΘIII spanB; unfold sW2 at h2; linarith
        have hF := Complex.abs_re_le_norm (frameMap (AIII (ΘIII σ)) true ζ)
        have hG := Complex.abs_im_le_norm (frameMap (AIII (ΘIII σ)) true ζ)
        rw [norm_frameMap] at hF hG
        obtain ⟨hF1, hF2⟩ := abs_le.1 hF
        obtain ⟨hG1, hG2⟩ := abs_le.1 hG
        unfold spanA at hΘ1
        unfold spanB at hΘ2
        rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
        · exfalso
          have hWp : WI p.1 = lq := WI_of_ge (by linarith)
          have hWq : WI (ΘIII σ) = liq := WI_of_le (by linarith)
          rw [hWp, hWq] at hw
          have hi := congrArg Complex.im hw
          simp only [Complex.add_im, Complex.neg_im, Complex.im_ofReal_mul, liq_im_eq, lq_im_eq] at hi
          unfold wtr at hi
          nlinarith
        · right; left
          refine mem_collarIII.2 ⟨hp, by unfold spanA; linarith, by unfold spanB; linarith, ?_⟩
          rw [e] at hw
          have e2 : (wtr : ℂ) * frameMap (AIII p.1) true ζ = ((p.2 + 1 : ℝ) : ℂ) * WI p.1 := by
            push_cast; linear_combination hw
          have e3 := congrArg norm e2
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_frameMap, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos wtr_pos, abs_of_nonneg (by linarith : 0 ≤ p.2 + 1)] at e3
          nlinarith [mul_le_mul_of_nonneg_left hζ wtr_pos.le]
        · exfalso
          have hWp : WI p.1 = liq := WI_of_le (by linarith)
          have hWq : WI (ΘIII σ) = lq := WI_of_ge (by linarith)
          rw [hWp, hWq] at hw
          have hr := congrArg Complex.re hw
          simp only [Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, liq_re_eq, lq_re_eq] at hr
          unfold wtr at hr
          nlinarith
      · -- hook B
        rw [tubeChart_hookB h3 hs2 ζ] at hxp
        obtain ⟨hφ1, hφ2⟩ := φB_mem h3 hs2
        set φ := φB σ with hφdef
        set ρ := 1 / 4 + wtr * ζ.re with hρdef
        have hρ1 : 1 / 4 - R * wtr ≤ ρ := by
          rw [hρdef]; nlinarith [mul_le_mul_of_nonneg_left hre1 wtr_pos.le, mul_le_mul_of_nonneg_left hζ wtr_pos.le]
        have hρ2 : ρ ≤ 1 / 4 + R * wtr := by
          rw [hρdef]; nlinarith [mul_le_mul_of_nonneg_left hre2 wtr_pos.le, mul_le_mul_of_nonneg_left hζ wtr_pos.le]
        have hρpos : 0 < ρ := by linarith
        have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
        have hcos1 := Real.cos_le_one φ
        have hang : ((θB + -wtε * (ρ * Real.cos φ) : ℝ) : Real.Angle) = p.1 := by
          rw [Real.Angle.coe_add]; exact congrArg Prod.fst hxp
        have hw : ((ρ * Real.sin φ : ℝ) : ℂ) * Complex.I - ((wtr * ζ.im : ℝ) : ℂ) = (p.2 : ℂ) * WI p.1 :=
          congrArg Prod.snd hxp
        have hθ1 : 0 ≤ wtε * (ρ * Real.cos φ) := mul_nonneg wtε_pos.le (mul_nonneg hρpos.le hcos)
        have hθ2 : wtε * (ρ * Real.cos φ) ≤ wtε * ρ :=
          mul_le_mul_of_nonneg_left (by nlinarith) wtε_pos.le
        unfold θB wtε at hang hθ1 hθ2
        rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
        · -- the tip of hook B on the upper sheet: hatch B
          right; right; right; right; right
          have hWp : WI p.1 = lq := WI_of_ge (by linarith)
          rw [hWp] at hw
          have hr := congrArg Complex.re hw
          have hi := congrArg Complex.im hw
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_sub,
            lq_re_eq] at hr
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, sub_zero,
            lq_im_eq] at hi
          have hsin : Real.sin φ = 0 := (mul_eq_zero.1 (by linarith : ρ * Real.sin φ = 0)).resolve_left hρpos.ne'
          have hφ0 : φ = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 hsin
          rw [hφ0, Real.cos_zero, mul_one] at e
          have hre' : ζ.re = -(8192 * (p.1 - (2 * π - 1 / 8))) := by
            have e' : p.1 = -(15 / 128) + -(1 / 32) * ρ + 2 * π := by linarith
            rw [e', hρdef]; unfold wtr; ring
          have him' : ζ.im = -(64 * p.2) := by unfold wtr at hr; linarith
          refine mem_hatchB.2 ?_
          rw [show (8192 * (p.1 - (2 * π - 1 / 8))) ^ 2 + (64 * p.2) ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 by
              rw [hre', him']; ring,
            show ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
          exact pow_le_pow_left₀ (norm_nonneg ζ) hζ 2
        · -- the left cap: collar B
          right; right; right; left
          have hWp : WI p.1 = liq := WI_of_le (by linarith)
          rw [hWp] at hw
          have hi := congrArg Complex.im hw
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, sub_zero,
            liq_im_eq] at hi
          refine mem_collarB.2 ⟨hp, by unfold spanA; linarith, ?_⟩
          have hX : (spanA - p.1) / wtε = ρ * Real.cos φ := by
            rw [div_eq_iff wtε_pos.ne']; unfold spanA wtε; linarith
          have hY : p.2 / 4 = ρ * Real.sin φ := by linarith
          rw [hX, hY, show (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 by
            have := Real.cos_sq_add_sin_sq φ; linear_combination ρ ^ 2 * this]
          exact pow_le_pow_left₀ (by unfold wtr; linarith) hρ1 2
        · exfalso
          linarith

/-- **The exact tube pattern**: a point of the capsule lies over the original tube of radius `R` iff it lies in one
of the two side collars, the two cap collars or the two hatched disks. -/
theorem spanMap_mem_tubeSet_iff {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ spanDomain) :
    spanMap p ∈ tubeSet R ↔
      p ∈ collarI R ∨ p ∈ collarIII R ∨ p ∈ collarA R ∨ p ∈ collarB R ∨ p ∈ hatchA R ∨ p ∈ hatchB R := by
  refine ⟨mem_regions_of_spanMap_mem_tubeSet hR hp, ?_⟩
  rintro (h | h | h | h | h | h)
  · exact spanMap_mem_tubeSet_of_collarI h
  · exact spanMap_mem_tubeSet_of_collarIII h
  · exact spanMap_mem_tubeSet_of_collarA hR h
  · exact spanMap_mem_tubeSet_of_collarB hR h
  · exact spanMap_mem_tubeSet_of_hatchA hR0 hR h
  · exact spanMap_mem_tubeSet_of_hatchB hR0 hR h

end Poincare4D.BingShrinking.Whitehead
