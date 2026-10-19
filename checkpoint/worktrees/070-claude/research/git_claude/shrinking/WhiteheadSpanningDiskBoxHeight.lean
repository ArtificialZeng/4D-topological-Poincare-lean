import WhiteheadSpanningDiskCollarRetained

/-!
# A box-avoiding height on the truncated clasp disk (next consumer after CL-WHITEHEAD-COLLAR-TRUNCATION)

Freedman 1982, p. 408: `d = δ + θ(δ)` with `θ = 0` on `∂δ`, where (a) on the paired clasp arcs `θ` is increasing on
one and decreasing on the other, (b) "on hatched disks `θ` assumes one of 2 values" outside the box levels, and
(c) the range of `θ` is bounded. Here, for any exit value `W > 0`, `θ = boxHeight W = boxPhi W ∘ spanHeight 1`,
where `boxPhi W` is `0` on `[-1/20, 1/20]`, linear up to `±W` at `±1/12` and constant beyond, and
`boxLift W L = heightLift (L + θ)`. Proved for every `0 < R ≤ 2`, base level `L` and box half-width `0 ≤ w < W`:

* `boxHeight_of_truncEdge`: `θ = 0` on the parameter boundary `truncEdge R` of the truncated disk
  (from `|spanHeight 1| ≤ 1/20` there, `abs_spanHeight_truncEdge`);
* `boxHeight_of_hatchLow`, `boxHeight_of_hatchHigh` ((b)): `θ = -W` on the lower and `θ = W` on the upper hatched
  disk (from `spanHeight 1 ≤ -1/12`, resp. `≥ 1/12`, there); `abs_boxHeight_le` ((c)): `|θ| ≤ W`;
* `boxHeight_clasp_antitoneOn`, `boxHeight_clasp_shift_antitoneOn` ((a)): `θ` is antitone in `r` along both clasp
  arcs `r ↦ (r, 0)` and `r ↦ (r + 2π, 0)`, i.e. decreasing inward from the boundary end of the lower arc and
  increasing inward from the boundary end of the upper arc (strictly so for `spanHeight 1`);
* `injOn_boxLift`: the lift is injective on the whole capsule (clasp gap
  `spanHeight 1 (r + 2π, 0) - spanHeight 1 (r, 0) > 1/10`, `spanHeight_clasp_gap`, which needs only `2 ≤ π ≤ 4`);
  `isClosedEmbedding_boxLift`, `nonempty_homeomorph_boxDisk`: `d` is an embedded closed disk;
* `boxLift_image_truncEdge`: `∂d` is the original inner-circle longitude `u ↦ tubeChart (u, R·ν(u))` at level `L`;
  `boxLift_image_spanHatchLow/High`: the lifted hatched disks are the original meridian disks at the hook tips
  `cA`, `cB`, at the levels `L - W`, `L + W`; `boxLift_image_inter_tube`: `d ∩ (tube_R × ℝ)` is exactly these three
  horizontal pieces (cf. the sub-induction hypothesis (II), p. 408);
* `boxLift_image_inter_spanBox`: `d` meets the closed box `tube_R × [L - w, L + w]` EXACTLY in `∂d`;
  `disjoint_boxLift_image_spanOpenBox`: `d` misses the open box `tubeChart '' (univ × ball 0 R) × (L - w, L + w)`;
* `box_avoiding_height_contract` bundles all of the above.

The numbers `L`, `w`, `W` are universally quantified parameters, not axioms or buffers: their actual values (the
box's middle level and half-width in the product-radial stages, and the Cantor exit levels
`±½((1/3)^(k+1) + r')`) are not fixed here. Local flatness, Cantor descendants, properties (1)–(4) and anything
about the actual Casson handle are not claimed.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology Filter

/-! ### Numerical bounds for the base height `spanHeight 1` -/

theorem spanHeight_one_eq (p : ℝ × ℝ) : spanHeight 1 p = spanX p * (1 - spanX p ^ 2) * (1 - p.2 ^ 2) := by
  unfold spanHeight; ring

/-- `|x (1 - x²)| ≤ 2/5` on `[-1, 1]` (the true maximum is `2/(3√3) ≈ 0.385`). -/
theorem abs_cubic_le {x : ℝ} (hx : |x| ≤ 1) : |x * (1 - x ^ 2)| ≤ 2 / 5 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (x + 29 / 50)) (by linarith : (0 : ℝ) ≤ 29 / 25 - x)]
  · nlinarith [mul_nonneg (sq_nonneg (x - 29 / 50)) (by linarith : (0 : ℝ) ≤ x + 29 / 25)]

theorem spanHalf_le (t : ℝ) : spanHalf t ≤ π + 1 / 8 := by
  rw [spanHalf_eq]; have := spanCap_le t; unfold spanD at this; linarith

theorem spanHalf_ge (t : ℝ) : π + 15 / 128 ≤ spanHalf t := by
  rw [spanHalf_eq]; have := spanCap_nonneg t; linarith

theorem spanX_mul (p : ℝ × ℝ) : spanX p * spanHalf p.2 = p.1 - π := by
  unfold spanX; rw [div_mul_cancel₀ _ (spanHalf_pos p.2).ne', spanMid_eq]

/-- **On the parameter boundary, `|spanHeight 1| ≤ 1/20`.** -/
theorem abs_spanHeight_truncEdge {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ truncEdge R) :
    |spanHeight 1 p| ≤ 1 / 20 := by
  have hπ := pi_gt'
  have hpd : p ∈ spanDomain := (truncEdge_subset_truncDisk hR0 hR hp).1
  have hx := abs_spanX_le hpd
  have ht := (mem_spanDomain.1 hpd).1
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hT : 0 ≤ 1 - p.2 ^ 2 := by nlinarith
  have hX : 0 ≤ 1 - spanX p ^ 2 := by nlinarith
  rw [spanHeight_one_eq, abs_mul, abs_of_nonneg hT]
  obtain ⟨h1, h2, h3⟩ := hp
  rcases lt_or_ge spanA p.1 with hs | hs
  · rcases lt_or_ge p.1 spanB with hs' | hs'
    · -- the sides: `|t| ≥ 15/16`
      rw [truncHalf_of_mem hs hs'] at h3
      have h15 := truncHalf_side_pos hR p.1
      have ht15 : 15 / 16 ≤ |p.2| := by rw [h3]; exact h15
      have hT' : 1 - p.2 ^ 2 ≤ 31 / 256 := by
        have : (15 / 16) ^ 2 ≤ p.2 ^ 2 := by rw [← sq_abs p.2]; exact pow_le_pow_left₀ (by norm_num) ht15 2
        linarith
      have hc := abs_cubic_le hx
      calc |spanX p * (1 - spanX p ^ 2)| * (1 - p.2 ^ 2) ≤ 2 / 5 * (31 / 256) :=
            mul_le_mul hc hT' hT (by norm_num)
        _ ≤ 1 / 20 := by norm_num
    · -- the right cap: `spanX ≥ 39/40`
      have hw := spanHalf_pos p.2
      have hxm := spanX_mul p
      have hxlo : 39 / 40 ≤ spanX p := by
        by_contra hc
        push Not at hc
        have hw2 := spanHalf_le p.2
        have : spanX p * spanHalf p.2 < 39 / 40 * spanHalf p.2 := mul_lt_mul_of_pos_right hc hw
        unfold spanB at hs'
        nlinarith
      have hX' : 1 - spanX p ^ 2 ≤ 1 / 20 := by nlinarith
      calc |spanX p * (1 - spanX p ^ 2)| * (1 - p.2 ^ 2) ≤ 1 * (1 / 20) * 1 := by
            rw [abs_mul, abs_of_nonneg hX]
            exact mul_le_mul (mul_le_mul hx hX' hX zero_le_one) (by nlinarith) hT (by norm_num)
        _ = 1 / 20 := by norm_num
  · -- the left cap: `spanX ≤ -39/40`
    have hw := spanHalf_pos p.2
    have hxm := spanX_mul p
    have hxhi : spanX p ≤ -(39 / 40) := by
      by_contra hc
      push Not at hc
      have hw2 := spanHalf_le p.2
      have : -(39 / 40) * spanHalf p.2 < spanX p * spanHalf p.2 := mul_lt_mul_of_pos_right hc hw
      unfold spanA at hs
      nlinarith
    have hX' : 1 - spanX p ^ 2 ≤ 1 / 20 := by nlinarith
    calc |spanX p * (1 - spanX p ^ 2)| * (1 - p.2 ^ 2) ≤ 1 * (1 / 20) * 1 := by
          rw [abs_mul, abs_of_nonneg hX]
          exact mul_le_mul (mul_le_mul hx hX' hX zero_le_one) (by nlinarith) hT (by norm_num)
      _ = 1 / 20 := by norm_num

/-- `y - y³ ≥ 9/100` on `[17/20, 19/20]` (concavity: the minimum is at an end point). -/
theorem cubic_ge_of_mem {y : ℝ} (h1 : 17 / 20 ≤ y) (h2 : y ≤ 19 / 20) : 9 / 100 ≤ y * (1 - y ^ 2) := by
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (by linarith : (0 : ℝ) ≤ y + 9 / 5)]

/-- The hatch computation: `spanX ∈ [-19/20, -17/20]` and `|t| ≤ 1/32` give `spanHeight 1 ≤ -1/12`. -/
theorem spanHeight_le_of_bounds {p : ℝ × ℝ} (hx1 : -(19 / 20) ≤ spanX p) (hx2 : spanX p ≤ -(17 / 20))
    (ht : |p.2| ≤ 1 / 32) : spanHeight 1 p ≤ -(1 / 12) := by
  rw [spanHeight_one_eq]
  have hc := cubic_ge_of_mem (y := -spanX p) (by linarith) (by linarith)
  have hcub : spanX p * (1 - spanX p ^ 2) = -((-spanX p) * (1 - (-spanX p) ^ 2)) := by ring
  have hT1 : 1023 / 1024 ≤ 1 - p.2 ^ 2 := by
    have : p.2 ^ 2 ≤ (1 / 32) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    linarith
  rw [hcub]
  nlinarith

theorem spanHeight_ge_of_bounds {p : ℝ × ℝ} (hx1 : 17 / 20 ≤ spanX p) (hx2 : spanX p ≤ 19 / 20)
    (ht : |p.2| ≤ 1 / 32) : 1 / 12 ≤ spanHeight 1 p := by
  rw [spanHeight_one_eq]
  have hc := cubic_ge_of_mem hx1 hx2
  have hT1 : 1023 / 1024 ≤ 1 - p.2 ^ 2 := by
    have : p.2 ^ 2 ≤ (1 / 32) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    linarith
  nlinarith

/-- **On the lower hatched disk, `spanHeight 1 ≤ -1/12`.** -/
theorem spanHeight_of_hatchLow {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ spanHatchLow R) :
    spanHeight 1 p ≤ -(1 / 12) := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  obtain ⟨h1, h2⟩ := spanHatchLow_bounds hR hp
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have hw := spanHalf_pos p.2
  have hw1 := spanHalf_le p.2
  have hw2 := spanHalf_ge p.2
  have hxm := spanX_mul p
  refine spanHeight_le_of_bounds ?_ ?_ h2
  · by_contra hc
    push Not at hc
    have : spanX p * spanHalf p.2 < -(19 / 20) * spanHalf p.2 := mul_lt_mul_of_pos_right hc hw
    nlinarith
  · by_contra hc
    push Not at hc
    have : -(17 / 20) * spanHalf p.2 < spanX p * spanHalf p.2 := mul_lt_mul_of_pos_right hc hw
    nlinarith

/-- **On the upper hatched disk, `spanHeight 1 ≥ 1/12`.** -/
theorem spanHeight_of_hatchHigh {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ spanHatchHigh R) :
    1 / 12 ≤ spanHeight 1 p := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  obtain ⟨h1, h2⟩ := spanHatchHigh_bounds hR hp
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have hw := spanHalf_pos p.2
  have hw1 := spanHalf_le p.2
  have hw2 := spanHalf_ge p.2
  have hxm := spanX_mul p
  refine spanHeight_ge_of_bounds ?_ ?_ h2
  · by_contra hc
    push Not at hc
    have : spanX p * spanHalf p.2 < 17 / 20 * spanHalf p.2 := mul_lt_mul_of_pos_right hc hw
    nlinarith
  · by_contra hc
    push Not at hc
    have : 19 / 20 * spanHalf p.2 < spanX p * spanHalf p.2 := mul_lt_mul_of_pos_right hc hw
    nlinarith

/-- **The clasp gap**: on every clasp pair the upper point is higher by more than `1/10`. -/
theorem spanHeight_clasp_gap {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8)) :
    1 / 10 < spanHeight 1 (r + 2 * π, 0) - spanHeight 1 (r, 0) := by
  have hπ2 := pi_gt'
  have hπ4 := pi_lt'
  obtain ⟨hr1, hr2⟩ := hr
  have hW : 0 < π + 1 / 8 := by linarith
  have hW' : π + 1 / 8 ≠ 0 := hW.ne'
  rw [spanHeight_clasp_shift_eq, spanHeight_clasp_eq, one_mul, one_mul]
  have e : (r + π) / (π + 1 / 8) * (1 - ((r + π) / (π + 1 / 8)) ^ 2) -
      (r - π) / (π + 1 / 8) * (1 - ((r - π) / (π + 1 / 8)) ^ 2) =
      2 * π * ((π + 1 / 8) ^ 2 - 3 * r ^ 2 - π ^ 2) / (π + 1 / 8) ^ 3 := by
    field_simp
    ring
  rw [e, lt_div_iff₀ (pow_pos hW 3)]
  have hr3 : r ^ 2 ≤ 1 / 64 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hπ2) (sub_nonneg.2 hπ4)) (by linarith : (0 : ℝ) ≤ π),
    mul_nonneg (sub_nonneg.2 hπ2) (sub_nonneg.2 hπ4)]

theorem spanHeight_clasp_nonpos {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8)) : spanHeight 1 (r, 0) ≤ 0 := by
  have hπ := pi_gt'
  obtain ⟨hr1, hr2⟩ := hr
  rw [spanHeight_clasp_eq, one_mul]
  have hW : 0 < π + 1 / 8 := by linarith
  have ha : -1 ≤ (r - π) / (π + 1 / 8) := by rw [le_div_iff₀ hW]; linarith
  have hb : (r - π) / (π + 1 / 8) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le
  exact mul_nonpos_of_nonpos_of_nonneg hb (by nlinarith)

theorem spanHeight_clasp_shift_nonneg {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8)) :
    0 ≤ spanHeight 1 (r + 2 * π, 0) := by
  have hπ := pi_gt'
  obtain ⟨hr1, hr2⟩ := hr
  rw [spanHeight_clasp_shift_eq, one_mul]
  have hW : 0 < π + 1 / 8 := by linarith
  have ha : (r + π) / (π + 1 / 8) ≤ 1 := by rw [div_le_one hW]; linarith
  have hb : 0 ≤ (r + π) / (π + 1 / 8) := div_nonneg (by linarith) hW.le
  exact mul_nonneg hb (by nlinarith)

/-! ### Monotonicity along the two clasp arcs (Freedman's condition (a)) -/

/-- `x (1 - x²)` is strictly decreasing where `|x| ≥ 3/5`. -/
theorem cubic_lt_of_lt {x x' : ℝ} (h : x < x') (hx : 1 < x ^ 2 + x * x' + x' ^ 2) :
    x' * (1 - x' ^ 2) < x * (1 - x ^ 2) := by
  have key : x * (1 - x ^ 2) - x' * (1 - x' ^ 2) = (x' - x) * (x ^ 2 + x * x' + x' ^ 2 - 1) := by ring
  have := mul_pos (sub_pos.2 h) (sub_pos.2 hx)
  linarith

/-- Along the lower clasp arc `r ↦ (r, 0)` the base height is strictly decreasing. -/
theorem spanHeight_clasp_strictAntiOn :
    StrictAntiOn (fun r : ℝ => spanHeight 1 (r, 0)) (Icc (-(1 / 8)) (1 / 8)) := by
  intro r _ r' hr' hlt
  show spanHeight 1 (r', 0) < spanHeight 1 (r, 0)
  rw [spanHeight_clasp_eq, spanHeight_clasp_eq, one_mul, one_mul]
  have hπ := pi_gt'
  have hW : 0 < π + 1 / 8 := by linarith
  have hxx : (r - π) / (π + 1 / 8) < (r' - π) / (π + 1 / 8) := div_lt_div_of_pos_right (by linarith) hW
  have hx' : (r' - π) / (π + 1 / 8) ≤ -(3 / 5) := by rw [div_le_iff₀ hW]; linarith [hr'.2]
  exact cubic_lt_of_lt hxx (by nlinarith)

/-- Along the upper clasp arc `r ↦ (r + 2π, 0)` the base height is strictly decreasing in `r` too. -/
theorem spanHeight_clasp_shift_strictAntiOn :
    StrictAntiOn (fun r : ℝ => spanHeight 1 (r + 2 * π, 0)) (Icc (-(1 / 8)) (1 / 8)) := by
  intro r hr r' _ hlt
  show spanHeight 1 (r' + 2 * π, 0) < spanHeight 1 (r + 2 * π, 0)
  rw [spanHeight_clasp_shift_eq, spanHeight_clasp_shift_eq, one_mul, one_mul]
  have hπ := pi_gt'
  have hW : 0 < π + 1 / 8 := by linarith
  have hxx : (r + π) / (π + 1 / 8) < (r' + π) / (π + 1 / 8) := div_lt_div_of_pos_right (by linarith) hW
  have hx : 3 / 5 ≤ (r + π) / (π + 1 / 8) := by rw [le_div_iff₀ hW]; linarith [hr.1]
  exact cubic_lt_of_lt hxx (by nlinarith)

/-! ### The box-avoiding height -/

theorem clamp01_pos_of_pos {x : ℝ} (h : 0 < x) : 0 < clamp01 x :=
  lt_max_of_lt_right (lt_min one_pos h)

theorem clamp01_mono {x y : ℝ} (h : x ≤ y) : clamp01 x ≤ clamp01 y :=
  max_le_max le_rfl (min_le_min le_rfl h)

/-- The exit profile: `0` on `[-1/20, 1/20]`, linear up to `±W` at `±1/12`, constant `±W` beyond. -/
def boxPhi (W x : ℝ) : ℝ := W * (clamp01 ((x - 1 / 20) * 30) - clamp01 ((-x - 1 / 20) * 30))

theorem continuous_boxPhi (W : ℝ) : Continuous (boxPhi W) :=
  continuous_const.mul ((continuous_clamp01.comp ((continuous_id.sub continuous_const).mul continuous_const)).sub
    (continuous_clamp01.comp ((continuous_neg.sub continuous_const).mul continuous_const)))

theorem boxPhi_of_abs_le {W x : ℝ} (h : |x| ≤ 1 / 20) : boxPhi W x = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [boxPhi, clamp01_of_nonpos (by linarith), clamp01_of_nonpos (by linarith), sub_zero, mul_zero]

theorem boxPhi_of_ge {W x : ℝ} (h : 1 / 12 ≤ x) : boxPhi W x = W := by
  rw [boxPhi, clamp01_of_one_le (by linarith), clamp01_of_nonpos (by linarith), sub_zero, mul_one]

theorem boxPhi_of_le {W x : ℝ} (h : x ≤ -(1 / 12)) : boxPhi W x = -W := by
  rw [boxPhi, clamp01_of_nonpos (by linarith), clamp01_of_one_le (by linarith), zero_sub, mul_neg, mul_one]

theorem boxPhi_of_nonneg {W x : ℝ} (hx : 0 ≤ x) : boxPhi W x = W * clamp01 ((x - 1 / 20) * 30) := by
  rw [boxPhi, clamp01_of_nonpos (by linarith : (-x - 1 / 20) * 30 ≤ 0), sub_zero]

theorem boxPhi_of_nonpos {W x : ℝ} (hx : x ≤ 0) : boxPhi W x = -(W * clamp01 ((-x - 1 / 20) * 30)) := by
  rw [boxPhi, clamp01_of_nonpos (by linarith : (x - 1 / 20) * 30 ≤ 0), zero_sub, mul_neg]

theorem abs_boxPhi_le {W : ℝ} (hW : 0 ≤ W) (x : ℝ) : |boxPhi W x| ≤ W := by
  rcases le_total 0 x with hx | hx
  · rw [boxPhi_of_nonneg hx, abs_of_nonneg (mul_nonneg hW (clamp01_nonneg _))]
    exact mul_le_of_le_one_right hW (clamp01_le_one _)
  · rw [boxPhi_of_nonpos hx, abs_neg, abs_of_nonneg (mul_nonneg hW (clamp01_nonneg _))]
    exact mul_le_of_le_one_right hW (clamp01_le_one _)

theorem monotone_boxPhi {W : ℝ} (hW : 0 ≤ W) : Monotone (boxPhi W) := by
  intro x y hxy
  unfold boxPhi
  have h1 : clamp01 ((x - 1 / 20) * 30) ≤ clamp01 ((y - 1 / 20) * 30) := clamp01_mono (by linarith)
  have h2 : clamp01 ((-y - 1 / 20) * 30) ≤ clamp01 ((-x - 1 / 20) * 30) := clamp01_mono (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) hW

/-- `boxPhi W` strictly separates any `a ≤ 0 ≤ b` that are more than `1/10` apart. -/
theorem boxPhi_lt_of_gap {W a b : ℝ} (hW : 0 < W) (ha : a ≤ 0) (hb : 0 ≤ b) (hab : 1 / 10 < b - a) :
    boxPhi W a < boxPhi W b := by
  rw [boxPhi_of_nonpos ha, boxPhi_of_nonneg hb]
  rcases lt_or_ge (1 / 20) b with h | h
  · have h1 := mul_pos hW (clamp01_pos_of_pos (by linarith : (0 : ℝ) < (b - 1 / 20) * 30))
    have h2 := mul_nonneg hW.le (clamp01_nonneg ((-a - 1 / 20) * 30))
    linarith
  · have h1 := mul_pos hW (clamp01_pos_of_pos (by linarith : (0 : ℝ) < (-a - 1 / 20) * 30))
    have h2 := mul_nonneg hW.le (clamp01_nonneg ((b - 1 / 20) * 30))
    linarith

/-- **The box-avoiding height** `θ = boxPhi W ∘ spanHeight 1` on the clasp-disk parameters. -/
def boxHeight (W : ℝ) (p : ℝ × ℝ) : ℝ := boxPhi W (spanHeight 1 p)

theorem continuous_boxHeight (W : ℝ) : Continuous (boxHeight W) :=
  (continuous_boxPhi W).comp (continuous_spanHeight 1)

/-- `θ = 0` on the parameter boundary `∂δ` of the truncated disk. -/
theorem boxHeight_of_truncEdge (W : ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) {p : ℝ × ℝ}
    (hp : p ∈ truncEdge R) : boxHeight W p = 0 :=
  boxPhi_of_abs_le (abs_spanHeight_truncEdge hR0 hR hp)

/-- **(b), lower hatched disk:** `θ = -W` there. -/
theorem boxHeight_of_hatchLow (W : ℝ) {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ spanHatchLow R) :
    boxHeight W p = -W :=
  boxPhi_of_le (spanHeight_of_hatchLow hR hp)

/-- **(b), upper hatched disk:** `θ = W` there. -/
theorem boxHeight_of_hatchHigh (W : ℝ) {R : ℝ} (hR : R ≤ 2) {p : ℝ × ℝ} (hp : p ∈ spanHatchHigh R) :
    boxHeight W p = W :=
  boxPhi_of_ge (spanHeight_of_hatchHigh hR hp)

/-- **(c):** the range of `θ` lies in `[-W, W]`. -/
theorem abs_boxHeight_le {W : ℝ} (hW : 0 ≤ W) (p : ℝ × ℝ) : |boxHeight W p| ≤ W :=
  abs_boxPhi_le hW _

/-- **(a), lower arc:** `θ` is antitone in `r` along `r ↦ (r, 0)`, i.e. decreasing from the boundary end
`r = -1/8` inward. -/
theorem boxHeight_clasp_antitoneOn {W : ℝ} (hW : 0 ≤ W) :
    AntitoneOn (fun r : ℝ => boxHeight W (r, 0)) (Icc (-(1 / 8)) (1 / 8)) :=
  fun _ ha _ hb hab => monotone_boxPhi hW (spanHeight_clasp_strictAntiOn.antitoneOn ha hb hab)

/-- **(a), upper arc:** `θ` is antitone in `r` along `r ↦ (r + 2π, 0)`, i.e. increasing from the boundary end
`r = 1/8` inward. -/
theorem boxHeight_clasp_shift_antitoneOn {W : ℝ} (hW : 0 ≤ W) :
    AntitoneOn (fun r : ℝ => boxHeight W (r + 2 * π, 0)) (Icc (-(1 / 8)) (1 / 8)) :=
  fun _ ha _ hb hab => monotone_boxPhi hW (spanHeight_clasp_shift_strictAntiOn.antitoneOn ha hb hab)

/-- On every clasp pair the upper sheet is strictly higher. -/
theorem boxHeight_clasp_lt {W : ℝ} (hW : 0 < W) {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8)) :
    boxHeight W (r, 0) < boxHeight W (r + 2 * π, 0) :=
  boxPhi_lt_of_gap hW (spanHeight_clasp_nonpos hr) (spanHeight_clasp_shift_nonneg hr) (spanHeight_clasp_gap hr)

/-! ### The lifted disk `d = δ + θ(δ)` -/

/-- The lift `p ↦ (s, L + θ(p), t·W(s))` of the clasp disk at base level `L`. -/
def boxLift (W L : ℝ) : ℝ × ℝ → Ambient := heightLift fun p => L + boxHeight W p

theorem continuous_boxLift (W L : ℝ) : Continuous (boxLift W L) :=
  continuous_heightLift (continuous_const.add (continuous_boxHeight W))

theorem boxLift_proj (W L : ℝ) (p : ℝ × ℝ) : ((boxLift W L p).1, (boxLift W L p).2.2) = spanMap p := rfl

theorem boxLift_level (W L : ℝ) (p : ℝ × ℝ) : (boxLift W L p).2.1 = L + boxHeight W p := rfl

/-- **The lift is injective on the whole capsule** (the clasp double points are separated). -/
theorem injOn_boxLift {W : ℝ} (hW : 0 < W) (L : ℝ) : InjOn (boxLift W L) spanDomain :=
  (injOn_heightLift_iff _).2 fun r hr h => by
    have h' : L + boxHeight W (r, 0) = L + boxHeight W (r + 2 * π, 0) := h
    have := boxHeight_clasp_lt hW hr
    linarith

theorem truncDisk_subset_spanDomain (R : ℝ) : truncDisk R ⊆ spanDomain := fun _ h => h.1

/-- **`d` is an embedded disk:** the lift restricted to the compact truncated disk is a closed embedding. -/
theorem isClosedEmbedding_boxLift {R W : ℝ} (hR0 : 0 ≤ R) (hR2 : R ≤ 2) (hW : 0 < W) (L : ℝ) :
    IsClosedEmbedding fun p : truncDisk R => boxLift W L p := by
  have : CompactSpace (truncDisk R) := isCompact_iff_compactSpace.1 (isCompact_truncDisk hR0 hR2)
  refine ((continuous_boxLift W L).comp continuous_subtype_val).isClosedEmbedding fun a b h => ?_
  exact Subtype.ext (injOn_boxLift hW L (truncDisk_subset_spanDomain R a.2) (truncDisk_subset_spanDomain R b.2) h)

/-- `d` is homeomorphic to the closed unit disk. -/
theorem nonempty_homeomorph_boxDisk {R W : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (hW : 0 < W) (L : ℝ) :
    Nonempty (closedBall (0 : ℂ) 1 ≃ₜ boxLift W L '' truncDisk R) := by
  obtain ⟨e, -⟩ := exists_truncated_original_disk R hR hR2
  have hemb := (isClosedEmbedding_boxLift hR.le hR2 hW L).isEmbedding
  exact ⟨e.trans (hemb.toHomeomorph.trans (Homeomorph.setCongr (Set.image_eq_range _ _).symm))⟩

/-- **`∂d` is the original inner-circle longitude `u ↦ tubeChart (u, R·ν(u))`, at level `L`.** -/
theorem boxLift_image_truncEdge {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (W L : ℝ) :
    boxLift W L '' truncEdge R =
      range fun u : Real.Angle => (((tubeChart (u, (R : ℂ) * collarNormal u)).1, L,
        (tubeChart (u, (R : ℂ) * collarNormal u)).2) : Ambient) := by
  have hE : truncEdge R = range (innerCircleMap R) := by rw [truncEdge_eq hR hR2, range_innerCircleMap]
  rw [hE, ← Set.range_comp]
  refine congrArg Set.range (funext fun u => ?_)
  have hb := boxHeight_of_truncEdge W hR.le hR2 (hE ▸ mem_range_self u : innerCircleMap R u ∈ truncEdge R)
  have hs := spanMap_innerCircleMap hR hR2 u
  show (((innerCircleMap R u).1 : Real.Angle), L + boxHeight W (innerCircleMap R u),
    ((innerCircleMap R u).2 : ℂ) * WI (innerCircleMap R u).1) = _
  rw [hb, add_zero, ← hs]
  rfl

/-- **(b) geometrically:** the lifted lower hatched disk is the original meridian disk at the tip `cA` of hook A,
placed at the level `L - W`. -/
theorem boxLift_image_spanHatchLow {R : ℝ} (hR : R ≤ 2) (W L : ℝ) :
    boxLift W L '' spanHatchLow R =
      (fun y : Real.Angle × ℂ => ((y.1, L - W, y.2) : Ambient)) ''
        (tubeChart '' ({(cA : Real.Angle)} ×ˢ closedBall (0 : ℂ) R)) := by
  rw [← spanMap_image_spanHatchLow hR, Set.image_image]
  refine Set.image_congr fun p hp => ?_
  show ((p.1 : Real.Angle), L + boxHeight W p, (p.2 : ℂ) * WI p.1) = ((p.1 : Real.Angle), L - W, (p.2 : ℂ) * WI p.1)
  rw [boxHeight_of_hatchLow W hR hp, ← sub_eq_add_neg]

/-- The lifted upper hatched disk is the original meridian disk at the tip `cB` of hook B, at the level `L + W`. -/
theorem boxLift_image_spanHatchHigh {R : ℝ} (hR : R ≤ 2) (W L : ℝ) :
    boxLift W L '' spanHatchHigh R =
      (fun y : Real.Angle × ℂ => ((y.1, L + W, y.2) : Ambient)) ''
        (tubeChart '' ({(cB : Real.Angle)} ×ˢ closedBall (0 : ℂ) R)) := by
  rw [← spanMap_image_spanHatchHigh hR, Set.image_image]
  refine Set.image_congr fun p hp => ?_
  show ((p.1 : Real.Angle), L + boxHeight W p, (p.2 : ℂ) * WI p.1) = ((p.1 : Real.Angle), L + W, (p.2 : ℂ) * WI p.1)
  rw [boxHeight_of_hatchHigh W hR hp]

/-- **The lifted disk over the tube is horizontal:** `d ∩ (tube_R × ℝ)` is `∂d` (level `L`) together with the two
lifted hatched disks (levels `L - W` and `L + W`), cf. Freedman's sub-induction hypothesis (II) on p. 408. -/
theorem boxLift_image_inter_tube {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (W L : ℝ) :
    boxLift W L '' truncDisk R ∩ {x | (x.1, x.2.2) ∈ spanClosedTube R} =
      boxLift W L '' truncEdge R ∪ boxLift W L '' spanHatchLow R ∪ boxLift W L '' spanHatchHigh R := by
  rw [← Set.image_union, ← Set.image_union, ← truncDisk_inter_preimage hR hR2]
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    exact ⟨p, ⟨hp, hx⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hx⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, hx⟩

/-! ### Avoiding the box -/

/-- The closed box: the closed `R`-tube about the original core, times the level interval `[L - w, L + w]`. -/
def spanBox (R L w : ℝ) : Set Ambient := {x | (x.1, x.2.2) ∈ spanClosedTube R ∧ x.2.1 ∈ Icc (L - w) (L + w)}

/-- The open box: the open `R`-tube about the original core, times `(L - w, L + w)`. -/
def spanOpenBox (R L w : ℝ) : Set Ambient :=
  {x | (x.1, x.2.2) ∈ tubeChart '' (univ ×ˢ ball (0 : ℂ) R) ∧ x.2.1 ∈ Ioo (L - w) (L + w)}

theorem boxLift_mem_spanBox_iff {R L w W : ℝ} {p : ℝ × ℝ} :
    boxLift W L p ∈ spanBox R L w ↔ spanMap p ∈ spanClosedTube R ∧ |boxHeight W p| ≤ w := by
  show spanMap p ∈ spanClosedTube R ∧ L + boxHeight W p ∈ Icc (L - w) (L + w) ↔ _
  rw [mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩

/-- **`d` meets the closed box exactly in `∂d`**, for every box half-width `0 ≤ w < W`. -/
theorem boxLift_image_inter_spanBox {R W w : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (hw : 0 ≤ w) (hwW : w < W)
    (L : ℝ) : boxLift W L '' truncDisk R ∩ spanBox R L w = boxLift W L '' truncEdge R := by
  have hW : 0 < W := hw.trans_lt hwW
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hb⟩
    obtain ⟨hT, hH⟩ := boxLift_mem_spanBox_iff.1 hb
    have hmem : p ∈ truncDisk R ∩ spanMap ⁻¹' spanClosedTube R := ⟨hp, hT⟩
    rw [truncDisk_inter_preimage hR hR2] at hmem
    rcases hmem with (h | h) | h
    · exact ⟨p, h, rfl⟩
    · rw [boxHeight_of_hatchLow W hR2 h, abs_neg, abs_of_pos hW] at hH
      exact absurd hH (not_le.2 hwW)
    · rw [boxHeight_of_hatchHigh W hR2 h, abs_of_pos hW] at hH
      exact absurd hH (not_le.2 hwW)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, truncEdge_subset_truncDisk hR.le hR2 hp, rfl⟩, boxLift_mem_spanBox_iff.2 ⟨?_, ?_⟩⟩
    · exact spanMap_mem_spanClosedTube_of_collarSet hR2 (truncEdge_subset_collarSet hR hR2 hp)
    · rw [boxHeight_of_truncEdge W hR.le hR2 hp, abs_zero]
      exact hw

theorem mem_tubeChart_source_of_norm_le {R : ℝ} (hR2 : R ≤ 2) {x : Real.Angle × ℂ} (hx : ‖x.2‖ ≤ R) :
    x ∈ tubeChart.source :=
  mem_tubeChart_source (by unfold wtR; linarith)

/-- **`d` misses the open box.** -/
theorem disjoint_boxLift_image_spanOpenBox {R W w : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (hw : 0 ≤ w) (hwW : w < W)
    (L : ℝ) : Disjoint (boxLift W L '' truncDisk R) (spanOpenBox R L w) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨⟨y, ⟨hy1, hy2⟩, hyx⟩, hl⟩
  have hclosed : x ∈ spanBox R L w :=
    ⟨⟨y, ⟨hy1, mem_closedBall.2 (mem_ball.1 hy2).le⟩, hyx⟩, Ioo_subset_Icc_self hl⟩
  have hx' : x ∈ boxLift W L '' truncEdge R := boxLift_image_inter_spanBox hR hR2 hw hwW L ▸ ⟨hx, hclosed⟩
  rw [boxLift_image_truncEdge hR hR2 W L] at hx'
  obtain ⟨u, rfl⟩ := hx'
  have hyR : ‖y.2‖ < R := mem_ball_zero_iff.1 hy2
  have hnu := norm_inner_normal hR u
  have heq : tubeChart y = tubeChart (u, (R : ℂ) * collarNormal u) := hyx
  have := tubeChart.injOn (mem_tubeChart_source_of_norm_le hR2 hyR.le)
    (mem_tubeChart_source_of_norm_le hR2 hnu.le) heq
  rw [this, hnu] at hyR
  exact lt_irrefl _ hyR

/-! ### Assembled statement -/

/-- **The box-avoiding height on the truncated original clasp disk, assembled.** For `0 < R ≤ 2`, any base level
`L`, box half-width `0 ≤ w` and exit value `W > w`, the continuous height `θ = boxHeight W` vanishes on `∂δ`, takes
the two values `∓W` on the lower/upper hatched disks (Freedman (b)), has range in `[-W, W]` ((c)), is monotone along
both clasp arcs in opposite inward senses ((a)), and the lifted disk `d = boxLift W L '' δ` is an embedded disk whose
boundary is the original inner-circle longitude at level `L`, whose hatched parts are the two original meridian
disks at the levels `L ∓ W`, which meets the closed box `tube_R × [L - w, L + w]` exactly in `∂d` and misses the open
box; over the tube, `d` consists exactly of these three horizontal pieces. -/
theorem box_avoiding_height_contract {R W w : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (hw : 0 ≤ w) (hwW : w < W)
    (L : ℝ) :
    Continuous (boxHeight W) ∧
    (∀ p ∈ truncEdge R, boxHeight W p = 0) ∧
    (∀ p ∈ spanHatchLow R, boxHeight W p = -W) ∧
    (∀ p ∈ spanHatchHigh R, boxHeight W p = W) ∧
    (∀ p, |boxHeight W p| ≤ W) ∧
    AntitoneOn (fun r : ℝ => boxHeight W (r, 0)) (Icc (-(1 / 8)) (1 / 8)) ∧
    AntitoneOn (fun r : ℝ => boxHeight W (r + 2 * π, 0)) (Icc (-(1 / 8)) (1 / 8)) ∧
    InjOn (boxLift W L) spanDomain ∧
    IsClosedEmbedding (fun p : truncDisk R => boxLift W L p) ∧
    Nonempty (closedBall (0 : ℂ) 1 ≃ₜ boxLift W L '' truncDisk R) ∧
    boxLift W L '' truncEdge R =
      range (fun u : Real.Angle => (((tubeChart (u, (R : ℂ) * collarNormal u)).1, L,
        (tubeChart (u, (R : ℂ) * collarNormal u)).2) : Ambient)) ∧
    boxLift W L '' spanHatchLow R = (fun y : Real.Angle × ℂ => ((y.1, L - W, y.2) : Ambient)) ''
      (tubeChart '' ({(cA : Real.Angle)} ×ˢ closedBall (0 : ℂ) R)) ∧
    boxLift W L '' spanHatchHigh R = (fun y : Real.Angle × ℂ => ((y.1, L + W, y.2) : Ambient)) ''
      (tubeChart '' ({(cB : Real.Angle)} ×ˢ closedBall (0 : ℂ) R)) ∧
    boxLift W L '' truncDisk R ∩ {x | (x.1, x.2.2) ∈ spanClosedTube R} =
      boxLift W L '' truncEdge R ∪ boxLift W L '' spanHatchLow R ∪ boxLift W L '' spanHatchHigh R ∧
    boxLift W L '' truncDisk R ∩ spanBox R L w = boxLift W L '' truncEdge R ∧
    Disjoint (boxLift W L '' truncDisk R) (spanOpenBox R L w) := by
  have hW : 0 < W := hw.trans_lt hwW
  exact ⟨continuous_boxHeight W, fun p hp => boxHeight_of_truncEdge W hR.le hR2 hp,
    fun p hp => boxHeight_of_hatchLow W hR2 hp, fun p hp => boxHeight_of_hatchHigh W hR2 hp,
    abs_boxHeight_le hW.le, boxHeight_clasp_antitoneOn hW.le, boxHeight_clasp_shift_antitoneOn hW.le,
    injOn_boxLift hW L, isClosedEmbedding_boxLift hR.le hR2 hW L, nonempty_homeomorph_boxDisk hR hR2 hW L,
    boxLift_image_truncEdge hR hR2 W L, boxLift_image_spanHatchLow hR2 W L, boxLift_image_spanHatchHigh hR2 W L,
    boxLift_image_inter_tube hR hR2 W L, boxLift_image_inter_spanBox hR hR2 hw hwW L, disjoint_boxLift_image_spanOpenBox hR hR2 hw hwW L⟩

end Poincare4D.BingShrinking.Whitehead
