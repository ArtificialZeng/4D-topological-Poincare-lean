import HalfCollarTarget

/-!
# CL-ACTUAL-LOCAL-ARC-HALF-COLLAR: algebra of the regularized collar

**Depth zero is the original formula.**
- `smoothMax 0 = max · 0` and `smoothGraph 0 = BoundaryLocalFlowbox.graph`.
- `smoothWeight 0 = BoundaryPeriodicLocal.weight`, by case analysis at `±gap/2`.
- `collarRadius1/2 0 = firstRadius/secondRadius`.
- `collarBase 0 = baseHomeomorph` and `collarAngle 0 = angleMap`.
- Hence `collarReal_zero`: at `d = 0`, `collarReal` is the original
  `polarMap (localCoordinates (lineMap L R (2τ), Re ζ, Im ζ))`.

**Inverse identities.**
- The regularized base and angle maps are inverted exactly, for every depth `d`, by their explicit inverses. This is
  algebraic and uses `epsilon² = 1`.
- The radial map `(σ, d) ↦ (ρ₁, ρ₂)` is a bijection of `ℝ²`, with the explicit inverse
  `σ = ρ₁ − ρ₂`, `d = (−2m + √(m² + 3σ²))/3` (`collarRadialInv_radius`, `collarRadius_radialInv`).
  - `d ≥ 0` when `min(ρ₁, ρ₂) ≤ normalRadius`, and `d > 0` when the inequality is strict.
  - At depth `d ≥ 0` the radii satisfy `normalRadius − d ≤ ρᵢ ≤ normalRadius + |σ|`, and one radius is
    `≤ normalRadius − d/2`.
- The phases: `argAt c (r e^{ia}) = a` for `r > 0`, `|a − c| < π`; and `‖z‖ e^{i argAt c z} = z` for every `z`.

**The whole collar.**
- `collarReal_collarInv`: the explicit inverse is a right inverse on ALL of `Ambient`.
- `collarInv_collarReal`: it is a left inverse wherever both radii are positive and the phases lie in their
  windows.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

/-! ### Depth zero is the original formula -/

theorem smoothMax_zero (t : ℝ) : smoothMax 0 t = max t 0 := by
  unfold smoothMax
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_nonpos h, max_eq_right h]; ring

theorem smoothGraph_zero (t : ℝ) : smoothGraph 0 t = BoundaryLocalFlowbox.graph t := by
  unfold smoothGraph BoundaryLocalFlowbox.graph
  rw [smoothMax_zero, smoothMax_zero]

theorem gap_val : gap = 1 / 8 := by
  unfold gap; norm_num [portRadius, normalRadius]

theorem smoothWeight_zero (σ : ℝ) : smoothWeight 0 σ = BoundaryPeriodicLocal.weight σ := by
  unfold smoothWeight BoundaryPeriodicLocal.weight
  rw [zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  have hg := BoundaryPeriodicLocal.gap_pos
  rcases le_total (gap / 2) σ with h1 | h1
  · rw [abs_of_nonneg (by linarith : 0 ≤ σ - gap / 2), abs_of_nonneg (by linarith : 0 ≤ σ + gap / 2)]
    have : (gap / 2 - σ) / gap ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
    rw [max_eq_left this, min_eq_right zero_le_one]
    field_simp; ring
  · rcases le_total σ (-(gap / 2)) with h2 | h2
    · rw [abs_of_nonpos (by linarith : σ - gap / 2 ≤ 0), abs_of_nonpos (by linarith : σ + gap / 2 ≤ 0)]
      have : 1 ≤ (gap / 2 - σ) / gap := by rw [le_div_iff₀ hg]; linarith
      rw [max_eq_right (zero_le_one.trans this), min_eq_left this]
      field_simp; ring
    · rw [abs_of_nonpos (by linarith : σ - gap / 2 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ σ + gap / 2)]
      have h0 : 0 ≤ (gap / 2 - σ) / gap := div_nonneg (by linarith) hg.le
      have h1' : (gap / 2 - σ) / gap ≤ 1 := by rw [div_le_iff₀ hg]; linarith
      rw [max_eq_right h0, min_eq_right h1']
      field_simp; ring

theorem collarRadius1_zero (σ : ℝ) : collarRadius1 0 σ = LocalPlumbingBoundary.firstRadius normalRadius σ := by
  unfold collarRadius1 LocalPlumbingBoundary.firstRadius
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total 0 σ with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_nonpos h, max_eq_right h]; ring

theorem collarRadius2_zero (σ : ℝ) : collarRadius2 0 σ = LocalPlumbingBoundary.secondRadius normalRadius σ := by
  unfold collarRadius2 LocalPlumbingBoundary.secondRadius
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total 0 σ with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith : -σ ≤ 0)]; ring
  · rw [abs_of_nonpos h, max_eq_left (by linarith : 0 ≤ -σ)]; ring

theorem collarBase_zero (negative : Bool) (p : ℝ × ℝ) :
    collarBase negative 0 p = BoundaryPeriodicLocal.baseHomeomorph negative p := by
  cases negative
  · rfl
  · change _ = BoundaryPeriodicLocal.negativeBaseMap p
    unfold collarBase BoundaryPeriodicLocal.negativeBaseMap
    simp only [ite_true, smoothGraph_zero]

theorem collarAngle_zero (negative : Bool) (p : ℝ × ℝ × ℝ) :
    collarAngle negative 0 p = BoundaryPeriodicLocal.angleMap negative p := by
  unfold collarAngle BoundaryPeriodicLocal.angleMap
  rw [smoothWeight_zero]

/-! ### Components of the collar -/

/-- Longitudinal time. -/
def cS (negative : Bool) (p : (ℝ × ℂ) × ℝ) : ℝ :=
  AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * p.1.1)

/-- Base coordinates `(σ, θ)`. -/
def cB (negative : Bool) (p : (ℝ × ℂ) × ℝ) : ℝ × ℝ := collarBase negative p.2 (cS negative p, p.1.2.re)

/-- Angle coordinates `(σ, a₁, a₂)`. -/
def cA (negative : Bool) (p : (ℝ × ℂ) × ℝ) : ℝ × ℝ × ℝ :=
  collarAngle negative p.2 ((cB negative p).1, (cB negative p).2, p.1.2.im)

theorem collarReal_eq (negative : Bool) (p : (ℝ × ℂ) × ℝ) :
    collarReal negative p = (collarRadius1 p.2 (cA negative p).1 • (Circle.exp (cA negative p).2.1 : ℂ),
      collarRadius2 p.2 (cA negative p).1 • (Circle.exp (cA negative p).2.2 : ℂ)) := rfl

theorem cA_fst (negative : Bool) (p : (ℝ × ℂ) × ℝ) : (cA negative p).1 = (cB negative p).1 := rfl

theorem collarReal_zero (negative : Bool) (τ : ℝ) (ζ : ℂ) :
    collarReal negative ((τ, ζ), 0) = BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * τ), ζ.re, ζ.im)) := by
  rw [collarReal_eq]
  unfold cA cB
  simp only [collarAngle_zero, collarBase_zero, collarRadius1_zero, collarRadius2_zero]
  rfl

/-! ### Inverse identities -/

theorem epsilon_sq (negative : Bool) : epsilon negative * epsilon negative = 1 := by
  cases negative <;> norm_num [epsilon]

theorem collarBaseInv_base (negative : Bool) (d : ℝ) (p : ℝ × ℝ) :
    collarBaseInv negative d (collarBase negative d p) = p := by
  cases negative
  · simp only [collarBaseInv, collarBase, Bool.false_eq_true, ite_false]
    ext <;> simp
    ring
  · simp only [collarBaseInv, collarBase, ite_true]
    have ht : (smoothGraph d (p.1 + p.2 / 2) + p.1 + 3 * p.2 / 2) / 2 -
        (smoothGraph d (p.1 + p.2 / 2) - p.1 + p.2 / 2) / 2 = p.1 + p.2 / 2 := by ring
    rw [ht]
    ext <;> simp <;> ring

theorem collarBase_baseInv (negative : Bool) (d : ℝ) (p : ℝ × ℝ) :
    collarBase negative d (collarBaseInv negative d p) = p := by
  cases negative
  · simp only [collarBaseInv, collarBase, Bool.false_eq_true, ite_false]
    ext <;> simp
    ring
  · simp only [collarBaseInv, collarBase, ite_true]
    have ht : p.2 - p.1 - (p.2 + p.1 - smoothGraph d (p.2 - p.1)) / 2 +
        (p.2 + p.1 - smoothGraph d (p.2 - p.1)) / 2 = p.2 - p.1 := by ring
    rw [ht]
    ext <;> simp <;> ring

theorem collarAngleInv_angle (negative : Bool) (d : ℝ) (p : ℝ × ℝ × ℝ) :
    collarAngleInv negative d (collarAngle negative d p) = p := by
  have he := epsilon_sq negative
  have hv : -epsilon negative * p.2.1 + phaseConstant negative + (1 - smoothWeight d p.1) * p.2.2 +
      epsilon negative * (p.2.1 + epsilon negative * smoothWeight d p.1 * p.2.2) - phaseConstant negative = p.2.2 := by
    linear_combination smoothWeight d p.1 * p.2.2 * he
  simp only [collarAngleInv, collarAngle]
  rw [hv]
  ext <;> simp

theorem collarAngle_angleInv (negative : Bool) (d : ℝ) (p : ℝ × ℝ × ℝ) :
    collarAngle negative d (collarAngleInv negative d p) = p := by
  have he := epsilon_sq negative
  simp only [collarAngleInv, collarAngle]
  ext
  · rfl
  · simp only; ring
  · simp only
    linear_combination (smoothWeight d p.1 * (p.2.2 + epsilon negative * p.2.1 - phaseConstant negative)) * he

/-! ### The radial map -/

theorem sqrt_sum_bounds (σ d : ℝ) :
    |σ| ≤ Real.sqrt (σ ^ 2 + d ^ 2) ∧ |d| ≤ Real.sqrt (σ ^ 2 + d ^ 2) ∧
    Real.sqrt (σ ^ 2 + d ^ 2) ≤ |σ| + |d| := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg σ, abs_nonneg d, sq_abs σ, sq_abs d, mul_nonneg (abs_nonneg σ) (abs_nonneg d)]

theorem collarRadialInv_radius (σ d : ℝ) :
    collarRadialInv (collarRadius1 d σ) (collarRadius2 d σ) = (σ, d) := by
  set Q := Real.sqrt (σ ^ 2 + d ^ 2) with hQ
  have hQ2 : Q ^ 2 = σ ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨-, hdQ, -⟩ := sqrt_sum_bounds σ d
  have hdQ' : |d| ≤ Q := hdQ
  have hpos : 0 ≤ 2 * Q - d := by have := le_abs_self d; linarith [abs_nonneg d]
  unfold collarRadialInv collarRadius1 collarRadius2
  rw [← hQ]
  have hm : normalRadius + (σ + Q) / 2 - d + (normalRadius + (-σ + Q) / 2 - d) - 2 * normalRadius = Q - 2 * d := by
    ring
  have hs : normalRadius + (σ + Q) / 2 - d - (normalRadius + (-σ + Q) / 2 - d) = σ := by ring
  rw [hm, hs]
  have hS : Real.sqrt ((Q - 2 * d) ^ 2 + 3 * σ ^ 2) = 2 * Q - d := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hpos]
    nlinarith [hQ2]
  rw [hS]
  ext <;> simp
  ring

theorem collarRadius_radialInv (ρ₁ ρ₂ : ℝ) :
    collarRadius1 (collarRadialInv ρ₁ ρ₂).2 (collarRadialInv ρ₁ ρ₂).1 = ρ₁ ∧
    collarRadius2 (collarRadialInv ρ₁ ρ₂).2 (collarRadialInv ρ₁ ρ₂).1 = ρ₂ := by
  set m := ρ₁ + ρ₂ - 2 * normalRadius with hm
  set σ := ρ₁ - ρ₂ with hσ
  set S := Real.sqrt (m ^ 2 + 3 * σ ^ 2) with hS
  have hS2 : S ^ 2 = m ^ 2 + 3 * σ ^ 2 := Real.sq_sqrt (by positivity)
  have hSm : |m| ≤ S := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hd : (collarRadialInv ρ₁ ρ₂).2 = (S - 2 * m) / 3 := by
    unfold collarRadialInv; rw [← hm, ← hσ, ← hS]; ring
  have h1 : (collarRadialInv ρ₁ ρ₂).1 = σ := rfl
  have hQ : Real.sqrt (σ ^ 2 + ((S - 2 * m) / 3) ^ 2) = (2 * S - m) / 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by have := le_abs_self m; linarith [abs_nonneg m])]
    nlinarith [hS2]
  unfold collarRadius1 collarRadius2
  rw [hd, h1, hQ, hσ, hm]
  constructor <;> ring

theorem collarRadialInv_nonneg {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ normalRadius ∨ ρ₂ ≤ normalRadius) :
    0 ≤ (collarRadialInv ρ₁ ρ₂).2 := by
  unfold collarRadialInv
  set m := ρ₁ + ρ₂ - 2 * normalRadius with hm
  set σ := ρ₁ - ρ₂ with hσ
  have hmσ : m ≤ |σ| := by
    rcases h with h | h
    · have := neg_abs_le σ; rw [hm]; have : -σ ≤ |σ| := neg_le_abs σ; rw [hσ] at this; linarith
    · have := le_abs_self σ; rw [hm]; rw [hσ] at this; linarith
  have : 2 * m ≤ Real.sqrt (m ^ 2 + 3 * σ ^ 2) := by
    rcases le_or_gt m 0 with hm0 | hm0
    · linarith [Real.sqrt_nonneg (m ^ 2 + 3 * σ ^ 2)]
    · have : m ^ 2 ≤ σ ^ 2 := by rw [← sq_abs σ]; exact pow_le_pow_left₀ hm0.le hmσ 2
      calc 2 * m = Real.sqrt ((2 * m) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  linarith

theorem collarRadialInv_pos {ρ₁ ρ₂ : ℝ} (h : ρ₁ < normalRadius ∨ ρ₂ < normalRadius) :
    0 < (collarRadialInv ρ₁ ρ₂).2 := by
  unfold collarRadialInv
  set m := ρ₁ + ρ₂ - 2 * normalRadius with hm
  set σ := ρ₁ - ρ₂ with hσ
  have hmσ : m < |σ| := by
    rcases h with h | h
    · have : -σ ≤ |σ| := neg_le_abs σ; rw [hσ] at this; rw [hm]; linarith
    · have := le_abs_self σ; rw [hσ] at this; rw [hm]; linarith
  have : 2 * m < Real.sqrt (m ^ 2 + 3 * σ ^ 2) := by
    rcases lt_or_ge m 0 with hm0 | hm0
    · linarith [Real.sqrt_nonneg (m ^ 2 + 3 * σ ^ 2)]
    · rw [Real.lt_sqrt (by linarith)]
      have : m ^ 2 < σ ^ 2 := by rw [← sq_abs σ]; exact pow_lt_pow_left₀ hmσ hm0 two_ne_zero
      nlinarith
  linarith

/-- Bounds of the forward radii at nonnegative depth. -/
theorem collarRadius_bounds {d : ℝ} (hd : 0 ≤ d) (σ : ℝ) :
    normalRadius - d ≤ collarRadius1 d σ ∧ normalRadius - d ≤ collarRadius2 d σ ∧
    collarRadius1 d σ ≤ normalRadius + |σ| ∧ collarRadius2 d σ ≤ normalRadius + |σ| ∧
    (collarRadius1 d σ ≤ normalRadius - d / 2 ∨ collarRadius2 d σ ≤ normalRadius - d / 2) := by
  obtain ⟨h1, h2, h3⟩ := sqrt_sum_bounds σ d
  rw [abs_of_nonneg hd] at h2 h3
  have ha := le_abs_self σ
  have hb := neg_abs_le σ
  unfold collarRadius1 collarRadius2
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  rcases le_total 0 σ with hs | hs
  · right; rw [abs_of_nonneg hs] at h3; linarith
  · left; rw [abs_of_nonpos hs] at h3; linarith

theorem collarRadius_zero_ge (σ : ℝ) : normalRadius ≤ collarRadius1 0 σ ∧ normalRadius ≤ collarRadius2 0 σ := by
  rw [collarRadius1_zero, collarRadius2_zero]
  exact ⟨by unfold LocalPlumbingBoundary.firstRadius; linarith [le_max_right σ 0],
    by unfold LocalPlumbingBoundary.secondRadius; linarith [le_max_right (-σ) 0]⟩

/-! ### Phase windows -/

theorem circleExp_mul (a b : ℝ) : (Circle.exp a : ℂ) * (Circle.exp b : ℂ) = (Circle.exp (a + b) : ℂ) := by
  rw [Circle.exp_add, Circle.coe_mul]

theorem argAt_polar {c a r : ℝ} (hr : 0 < r) (ha : |a - c| < Real.pi) :
    argAt c (r • (Circle.exp a : ℂ)) = a := by
  unfold argAt
  rw [Complex.real_smul, mul_assoc, circleExp_mul, Complex.arg_real_mul _ hr, Circle.coe_exp,
    Complex.arg_exp_mul_I]
  have hmem : a + -c ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    obtain ⟨h1, h2⟩ := abs_lt.mp ha
    constructor <;> linarith
  rw [(toIocMod_eq_self Real.two_pi_pos).mpr hmem]
  ring

theorem norm_smul_argAt (c : ℝ) (z : ℂ) : ‖z‖ • (Circle.exp (argAt c z) : ℂ) = z := by
  unfold argAt
  have hn : ‖z * (Circle.exp (-c) : ℂ)‖ = ‖z‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  have key := Complex.norm_mul_exp_arg_mul_I (z * (Circle.exp (-c) : ℂ))
  rw [hn] at key
  rw [← circleExp_mul, Complex.real_smul, Circle.coe_exp (Complex.arg _)]
  calc (‖z‖ : ℂ) * ((Circle.exp c : ℂ) * Complex.exp (↑(Complex.arg (z * ↑(Circle.exp (-c)))) * Complex.I))
      = (Circle.exp c : ℂ) * ((‖z‖ : ℂ) * Complex.exp (↑(Complex.arg (z * ↑(Circle.exp (-c)))) * Complex.I)) := by ring
    _ = (Circle.exp c : ℂ) * (z * (Circle.exp (-c) : ℂ)) := by rw [key]
    _ = z := by rw [mul_comm z, ← mul_assoc, circleExp_mul, add_neg_cancel, Circle.exp_zero, Circle.coe_one, one_mul]

/-! ### The whole collar and its explicit inverse -/

theorem lineMap_real (L R x : ℝ) : AffineMap.lineMap L R x = L + x * (R - L) := by
  rw [AffineMap.lineMap_apply_ring']; ring

theorem right_sub_left_pos (negative : Bool) : 0 < rightParameter negative - leftParameter negative :=
  sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right negative)

/-- **The explicit inverse is a right inverse on all of `Ambient`.** -/
theorem collarReal_collarInv (negative : Bool) (c₁ c₂ : ℝ) (x : Ambient) :
    collarReal negative (collarInv negative c₁ c₂ x) = x := by
  set r := collarRadialInv ‖x.1‖ ‖x.2‖ with hr
  set a := collarAngleInv negative r.2 (r.1, argAt c₁ x.1, argAt c₂ x.2) with ha
  set b := collarBaseInv negative r.2 (a.1, a.2.1) with hb
  have hq : collarInv negative c₁ c₂ x =
      (((b.1 - leftParameter negative) / (rightParameter negative - leftParameter negative) / 2, ⟨b.2, a.2.2⟩), r.2) :=
    rfl
  have hRL := right_sub_left_pos negative
  have hs : cS negative (collarInv negative c₁ c₂ x) = b.1 := by
    rw [hq]; unfold cS; rw [lineMap_real]; field_simp; ring
  have hcB : cB negative (collarInv negative c₁ c₂ x) = (a.1, a.2.1) := by
    unfold cB
    rw [hs, hq]
    change collarBase negative r.2 (b.1, b.2) = _
    rw [hb, collarBase_baseInv]
  have ha1 : a.1 = r.1 := rfl
  have hcA : cA negative (collarInv negative c₁ c₂ x) = (r.1, argAt c₁ x.1, argAt c₂ x.2) := by
    unfold cA
    rw [hcB, hq]
    change collarAngle negative r.2 (a.1, a.2.1, a.2.2) = _
    rw [ha, collarAngle_angleInv]
  rw [collarReal_eq, hcA, hq]
  obtain ⟨h1, h2⟩ := collarRadius_radialInv ‖x.1‖ ‖x.2‖
  change (collarRadius1 r.2 r.1 • _, collarRadius2 r.2 r.1 • _) = x
  rw [hr, h1, h2, norm_smul_argAt, norm_smul_argAt]

/-- **The explicit inverse is a left inverse wherever the radii are positive and the phases lie in their
windows.** -/
theorem collarInv_collarReal (negative : Bool) (c₁ c₂ : ℝ) (p : (ℝ × ℂ) × ℝ)
    (h1 : 0 < collarRadius1 p.2 (cA negative p).1) (h2 : 0 < collarRadius2 p.2 (cA negative p).1)
    (hw1 : |(cA negative p).2.1 - c₁| < Real.pi) (hw2 : |(cA negative p).2.2 - c₂| < Real.pi) :
    collarInv negative c₁ c₂ (collarReal negative p) = p := by
  have hn1 : ‖(collarReal negative p).1‖ = collarRadius1 p.2 (cA negative p).1 := by
    rw [collarReal_eq]; change ‖collarRadius1 _ _ • _‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h1.le]
  have hn2 : ‖(collarReal negative p).2‖ = collarRadius2 p.2 (cA negative p).1 := by
    rw [collarReal_eq]; change ‖collarRadius2 _ _ • _‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h2.le]
  have hg1 : argAt c₁ (collarReal negative p).1 = (cA negative p).2.1 := by
    rw [collarReal_eq]; exact argAt_polar h1 hw1
  have hg2 : argAt c₂ (collarReal negative p).2 = (cA negative p).2.2 := by
    rw [collarReal_eq]; exact argAt_polar h2 hw2
  have hr : collarRadialInv ‖(collarReal negative p).1‖ ‖(collarReal negative p).2‖ = ((cA negative p).1, p.2) := by
    rw [hn1, hn2, collarRadialInv_radius]
  have ha : collarAngleInv negative p.2 (cA negative p) = ((cB negative p).1, (cB negative p).2, p.1.2.im) :=
    collarAngleInv_angle negative p.2 _
  have hb : collarBaseInv negative p.2 ((cB negative p).1, (cB negative p).2) = (cS negative p, p.1.2.re) :=
    collarBaseInv_base negative p.2 _
  have hRL := right_sub_left_pos negative
  unfold collarInv
  simp only [hr, hg1, hg2, ha, hb]
  refine Prod.ext (Prod.ext ?_ (Complex.ext rfl rfl)) rfl
  simp only [cS, lineMap_real]
  field_simp
  ring

end Poincare4D.ThreeStageSmoothAtlas
