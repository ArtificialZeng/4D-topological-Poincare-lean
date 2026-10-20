import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# E2.3: the torus core — twist profiles, shears, and the three-shear rotation near the corner

Same task (CL-ACTUAL-BOUNDARY-PSI), route `E2-TORUS-ROUTE.md`. The plane `ℂ` is the universal cover of the torus
`ℂ / (ℤ + ℤ i)`; the lattice points are the lifts of the corner (the outer circle of the model surface after the
chart of a later step).

* `stair δ`: the twist profile, equal to `n` on `[n - δ, n + δ]` and with `stair δ (y + 1) = stair δ y + 1`.
* `hShear g`, `vShear h`: the shears `z ↦ z + g (Im z)` and `z ↦ z + i h (Re z)`; homeomorphisms for every
  continuous profile.
* `paeth δ φ`: three shears with linear coefficients `tan (φ/2)`, `-sin φ`, `tan (φ/2)` near the lattice and the
  twist profile away from it (Paeth's rotation by three shears). `paeth_near`: near every lattice point it is a
  RIGID rotation by `-φ` (exactly), so no blow-up of the corner is needed; `paeth_zero` is the product of the three
  twists `T_a T_b T_a`, `paeth_pi_div_two` the quarter rotation `z ↦ -i z`.

Not claimed: the descent to the torus, the corner spirals, the chart, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TorusCore

open Complex Set

/-! ### The twist profile -/

/-- The shape on `[0, 1]`: `u` on `[0, δ]`, the line from `δ` down to `-δ` on `[δ, 1 - δ]`, `u - 1` on `[1 - δ, 1]`. -/
def twistShape (δ u : ℝ) : ℝ := min u (max (u - 1) (δ - (u - δ) * (2 * δ / (1 - 2 * δ))))

theorem continuous_twistShape (δ : ℝ) : Continuous (twistShape δ) := by
  unfold twistShape
  exact continuous_id.min ((continuous_id.sub continuous_const).max
    (continuous_const.sub ((continuous_id.sub continuous_const).mul continuous_const)))

section Shape

variable {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
include hδ hδ2

theorem slope_nonneg : 0 ≤ 2 * δ / (1 - 2 * δ) := div_nonneg (by linarith) (by linarith)

theorem slope_mul : (1 - 2 * δ) * (2 * δ / (1 - 2 * δ)) = 2 * δ := by
  field_simp [show (1 - 2 * δ) ≠ 0 by linarith]

theorem twistShape_of_le {u : ℝ} (hu : u ≤ δ) : twistShape δ u = u := by
  unfold twistShape
  have hc := slope_nonneg hδ hδ2
  have h1 : u ≤ δ - (u - δ) * (2 * δ / (1 - 2 * δ)) := by nlinarith
  exact min_eq_left (le_max_of_le_right h1)

theorem twistShape_of_ge {u : ℝ} (hu : 1 - δ ≤ u) : twistShape δ u = u - 1 := by
  unfold twistShape
  have hc := slope_nonneg hδ hδ2
  have hm := slope_mul hδ hδ2
  have h1 : δ - (u - δ) * (2 * δ / (1 - 2 * δ)) ≤ u - 1 := by nlinarith
  rw [max_eq_left h1]
  exact min_eq_right (by linarith)

theorem twistShape_zero : twistShape δ 0 = 0 := twistShape_of_le hδ hδ2 hδ.le

theorem twistShape_one : twistShape δ 1 = 0 := by
  rw [twistShape_of_ge hδ hδ2 (by linarith)]; ring

end Shape

/-- **The twist profile**: `y - twistShape δ (fract y)`. -/
def stair (δ y : ℝ) : ℝ := y - twistShape δ (Int.fract y)

theorem continuous_stair {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) : Continuous (stair δ) := by
  have h : Continuous (twistShape δ ∘ Int.fract) :=
    (continuous_twistShape δ).continuousOn.comp_fract''
      (by rw [twistShape_zero hδ hδ2, twistShape_one hδ hδ2])
  exact continuous_id.sub h

theorem stair_add_int (δ y : ℝ) (n : ℤ) : stair δ (y + n) = stair δ y + n := by
  unfold stair; rw [Int.fract_add_intCast]; ring

/-- Near every integer `n` the profile is the constant `n`. -/
theorem stair_of_near {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (n : ℤ) {y : ℝ} (h : |y - n| ≤ δ) :
    stair δ y = n := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold stair
  rcases le_or_gt (n : ℝ) y with hy | hy
  · have hfl : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨hy, by linarith⟩
    have hfr : Int.fract y = y - n := by rw [← Int.self_sub_floor, hfl]
    rw [hfr, twistShape_of_le hδ hδ2 (by linarith)]; ring
  · have hfl : ⌊y⌋ = n - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hfr : Int.fract y = y - n + 1 := by rw [← Int.self_sub_floor, hfl]; push_cast; ring
    rw [hfr, twistShape_of_ge hδ hδ2 (by linarith)]; ring

/-! ### Shears -/

/-- The horizontal shear by a profile of the imaginary part. -/
def hShear (g : ℝ → ℝ) (z : ℂ) : ℂ := z + (g z.im : ℂ)

/-- The vertical shear by a profile of the real part. -/
def vShear (h : ℝ → ℝ) (z : ℂ) : ℂ := z + (h z.re : ℂ) * I

@[simp] theorem hShear_re (g : ℝ → ℝ) (z : ℂ) : (hShear g z).re = z.re + g z.im := by simp [hShear]
@[simp] theorem hShear_im (g : ℝ → ℝ) (z : ℂ) : (hShear g z).im = z.im := by simp [hShear]
@[simp] theorem vShear_re (h : ℝ → ℝ) (z : ℂ) : (vShear h z).re = z.re := by simp [vShear]
@[simp] theorem vShear_im (h : ℝ → ℝ) (z : ℂ) : (vShear h z).im = z.im + h z.re := by simp [vShear]

theorem hShear_neg (g : ℝ → ℝ) (z : ℂ) : hShear (fun y => -g y) (hShear g z) = z := by
  apply Complex.ext <;> simp

theorem neg_hShear (g : ℝ → ℝ) (z : ℂ) : hShear g (hShear (fun y => -g y) z) = z := by
  apply Complex.ext <;> simp

theorem vShear_neg (h : ℝ → ℝ) (z : ℂ) : vShear (fun x => -h x) (vShear h z) = z := by
  apply Complex.ext <;> simp

theorem neg_vShear (h : ℝ → ℝ) (z : ℂ) : vShear h (vShear (fun x => -h x) z) = z := by
  apply Complex.ext <;> simp

/-- Joint continuity of a family of horizontal shears. -/
theorem continuous_hShear_family {T : Type*} [TopologicalSpace T] {g : T → ℝ → ℝ}
    (hg : Continuous (fun q : T × ℝ => g q.1 q.2)) :
    Continuous (fun q : T × ℂ => hShear (g q.1) q.2) := by
  unfold hShear
  have h1 : Continuous (fun q : T × ℂ => g q.1 q.2.im) :=
    hg.comp (continuous_fst.prodMk (Complex.continuous_im.comp continuous_snd))
  exact continuous_snd.add (Complex.continuous_ofReal.comp h1)

theorem continuous_vShear_family {T : Type*} [TopologicalSpace T] {h : T → ℝ → ℝ}
    (hh : Continuous (fun q : T × ℝ => h q.1 q.2)) :
    Continuous (fun q : T × ℂ => vShear (h q.1) q.2) := by
  unfold vShear
  have h1 : Continuous (fun q : T × ℂ => h q.1 q.2.re) :=
    hh.comp (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))
  exact continuous_snd.add ((Complex.continuous_ofReal.comp h1).mul continuous_const)

/-! ### The three-shear rotation -/

/-- `tan (φ / 2)`, written as `sin φ / (1 + cos φ)`. -/
def halfTan (φ : ℝ) : ℝ := Real.sin φ / (1 + Real.cos φ)

/-- The horizontal profile: linear coefficient `tan (φ/2)` near the integers, the twist elsewhere. -/
def gA (δ φ y : ℝ) : ℝ := halfTan φ * y + (1 - halfTan φ) * stair δ y

/-- The vertical profile: linear coefficient `-sin φ` near the integers, the inverse twist elsewhere. -/
def hB (δ φ x : ℝ) : ℝ := -(Real.sin φ * x + (1 - Real.sin φ) * stair δ x)

/-- Paeth's three shears. -/
def paeth (δ φ : ℝ) (z : ℂ) : ℂ := hShear (gA δ φ) (vShear (hB δ φ) (hShear (gA δ φ) z))

theorem halfTan_mul_sin {φ : ℝ} (hφ : 0 ≤ Real.cos φ) : halfTan φ * Real.sin φ = 1 - Real.cos φ := by
  unfold halfTan
  have hpos : 0 < 1 + Real.cos φ := by linarith
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq φ]

theorem halfTan_mul_one_add_cos {φ : ℝ} (hφ : 0 ≤ Real.cos φ) :
    halfTan φ * (1 + Real.cos φ) = Real.sin φ := by
  unfold halfTan
  have hpos : 0 < 1 + Real.cos φ := by linarith
  field_simp

theorem gA_near {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (φ : ℝ) (n : ℤ) {y : ℝ} (h : |y| ≤ δ) :
    gA δ φ (n + y) = n + halfTan φ * y := by
  unfold gA
  rw [stair_of_near hδ hδ2 n (by simpa using h)]; ring

theorem hB_near {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (φ : ℝ) (n : ℤ) {x : ℝ} (h : |x| ≤ δ) :
    hB δ φ (n + x) = -n - Real.sin φ * x := by
  unfold hB
  rw [stair_of_near hδ hδ2 n (by simpa using h)]; ring

/-- **Near every lattice point the three shears are a rigid rotation by `-φ`** (exactly), and the lattice point
`m + n i` goes to `n - m i`. -/
theorem paeth_near {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) {φ : ℝ} (hφ0 : 0 ≤ Real.sin φ) (hφ1 : Real.sin φ ≤ 1)
    (hc : 0 ≤ Real.cos φ) (m n : ℤ) {v : ℂ} (hv : ‖v‖ ≤ δ / 4) :
    paeth δ φ ((m : ℂ) + n * I + v) =
      (n : ℂ) - m * I + v * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I) := by
  have ha : halfTan φ * Real.sin φ = 1 - Real.cos φ := halfTan_mul_sin hc
  have ha' : halfTan φ * (1 + Real.cos φ) = Real.sin φ := halfTan_mul_one_add_cos hc
  have ha0 : 0 ≤ halfTan φ := div_nonneg hφ0 (by linarith)
  have ha1 : halfTan φ ≤ 1 := by
    unfold halfTan; rw [div_le_one (by linarith)]
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_le_one φ]
  have hx : |v.re| ≤ δ / 4 := (Complex.abs_re_le_norm v).trans hv
  have hy : |v.im| ≤ δ / 4 := (Complex.abs_im_le_norm v).trans hv
  -- step 1
  have e1 : hShear (gA δ φ) ((m : ℂ) + n * I + v) =
      ((m + n : ℝ) + (v.re + halfTan φ * v.im) : ℂ) + ((n + v.im : ℝ) : ℂ) * I := by
    unfold hShear
    have him : ((m : ℂ) + n * I + v).im = n + v.im := by simp
    rw [him, gA_near hδ hδ2 φ n (hy.trans (by linarith))]
    apply Complex.ext
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]; ring
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
  have hw : |v.re + halfTan φ * v.im| ≤ δ / 2 := by
    rw [abs_le] at hx hy ⊢; constructor <;> nlinarith
  -- step 2
  have e2 : vShear (hB δ φ) (((m + n : ℝ) + (v.re + halfTan φ * v.im) : ℂ) + ((n + v.im : ℝ) : ℂ) * I) =
      ((m + n : ℝ) + (v.re + halfTan φ * v.im) : ℂ) +
        ((-m + (v.im - Real.sin φ * (v.re + halfTan φ * v.im)) : ℝ) : ℂ) * I := by
    unfold vShear
    have hre : (((m + n : ℝ) + (v.re + halfTan φ * v.im) : ℂ) + ((n + v.im : ℝ) : ℂ) * I).re =
        ((m + n : ℤ) : ℝ) + (v.re + halfTan φ * v.im) := by simp
    rw [hre, hB_near hδ hδ2 φ (m + n) (hw.trans (by linarith))]
    apply Complex.ext
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]; ring
  have hy' : |v.im - Real.sin φ * (v.re + halfTan φ * v.im)| ≤ δ := by
    rw [abs_le] at hy hw ⊢; constructor <;> nlinarith
  -- step 3
  have e3 : hShear (gA δ φ) (((m + n : ℝ) + (v.re + halfTan φ * v.im) : ℂ) +
        ((-m + (v.im - Real.sin φ * (v.re + halfTan φ * v.im)) : ℝ) : ℂ) * I) =
      (n : ℂ) - m * I + v * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I) := by
    unfold hShear
    have him : (((m + n : ℝ) + (v.re + halfTan φ * v.im) : ℂ) +
        ((-m + (v.im - Real.sin φ * (v.re + halfTan φ * v.im)) : ℝ) : ℂ) * I).im =
          ((-m : ℤ) : ℝ) + (v.im - Real.sin φ * (v.re + halfTan φ * v.im)) := by
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
    rw [him, gA_near hδ hδ2 φ (-m) hy']
    apply Complex.ext
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
      linear_combination (-v.re - halfTan φ * v.im) * ha + v.im * ha'
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
      linear_combination (-v.im) * ha
  unfold paeth
  rw [e1, e2, e3]

/-- At `φ = 0` the three shears are the three twists `T_a T_b T_a`. -/
theorem paeth_zero (δ : ℝ) (z : ℂ) :
    paeth δ 0 z = hShear (stair δ) (vShear (fun x => -stair δ x) (hShear (stair δ) z)) := by
  have hg : gA δ 0 = stair δ := by funext y; simp [gA, halfTan]
  have hh : hB δ 0 = fun x => -stair δ x := by funext x; simp [hB]
  unfold paeth; rw [hg, hh]

/-- At `φ = π/2` the three shears are the quarter rotation `z ↦ -i z` of the whole plane. -/
theorem paeth_pi_div_two (δ : ℝ) (z : ℂ) : paeth δ (Real.pi / 2) z = -I * z := by
  have hg : gA δ (Real.pi / 2) = fun y => y := by funext y; simp [gA, halfTan]
  have hh : hB δ (Real.pi / 2) = fun x => -x := by funext x; simp [hB]
  unfold paeth; rw [hg, hh]
  apply Complex.ext <;> simp

/-! ### The other order: `T_b T_a T_b` -/

/-- The horizontal profile with linear coefficient `sin φ` near the integers. -/
def gA' (δ φ y : ℝ) : ℝ := Real.sin φ * y + (1 - Real.sin φ) * stair δ y

/-- The vertical profile with linear coefficient `-tan (φ/2)` near the integers. -/
def hB' (δ φ x : ℝ) : ℝ := -(halfTan φ * x + (1 - halfTan φ) * stair δ x)

/-- Paeth's three shears in the other order. -/
def paeth' (δ φ : ℝ) (z : ℂ) : ℂ := vShear (hB' δ φ) (hShear (gA' δ φ) (vShear (hB' δ φ) z))

theorem gA'_near {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (φ : ℝ) (n : ℤ) {y : ℝ} (h : |y| ≤ δ) :
    gA' δ φ (n + y) = n + Real.sin φ * y := by
  unfold gA'
  rw [stair_of_near hδ hδ2 n (by simpa using h)]; ring

theorem hB'_near {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (φ : ℝ) (n : ℤ) {x : ℝ} (h : |x| ≤ δ) :
    hB' δ φ (n + x) = -n - halfTan φ * x := by
  unfold hB'
  rw [stair_of_near hδ hδ2 n (by simpa using h)]; ring

/-- In the other order the three shears are the same rigid rotation near every lattice point. -/
theorem paeth'_near {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) {φ : ℝ} (hφ0 : 0 ≤ Real.sin φ)
    (hφ1 : Real.sin φ ≤ 1) (hc : 0 ≤ Real.cos φ) (m n : ℤ) {v : ℂ} (hv : ‖v‖ ≤ δ / 4) :
    paeth' δ φ ((m : ℂ) + n * I + v) =
      (n : ℂ) - m * I + v * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I) := by
  have ha : halfTan φ * Real.sin φ = 1 - Real.cos φ := halfTan_mul_sin hc
  have ha' : halfTan φ * (1 + Real.cos φ) = Real.sin φ := halfTan_mul_one_add_cos hc
  have ha0 : 0 ≤ halfTan φ := div_nonneg hφ0 (by linarith)
  have ha1 : halfTan φ ≤ 1 := by
    unfold halfTan; rw [div_le_one (by linarith)]
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_le_one φ]
  have hx : |v.re| ≤ δ / 4 := (Complex.abs_re_le_norm v).trans hv
  have hy : |v.im| ≤ δ / 4 := (Complex.abs_im_le_norm v).trans hv
  have e1 : vShear (hB' δ φ) ((m : ℂ) + n * I + v) =
      ((m + v.re : ℝ) : ℂ) + (((n - m : ℤ) : ℝ) + (v.im - halfTan φ * v.re) : ℂ) * I := by
    unfold vShear
    have hre : ((m : ℂ) + n * I + v).re = m + v.re := by simp
    rw [hre, hB'_near hδ hδ2 φ m (hx.trans (by linarith))]
    apply Complex.ext
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]; ring
  have hy1 : |v.im - halfTan φ * v.re| ≤ δ / 2 := by
    rw [abs_le] at hx hy ⊢; constructor <;> nlinarith
  have e2 : hShear (gA' δ φ) (((m + v.re : ℝ) : ℂ) + (((n - m : ℤ) : ℝ) + (v.im - halfTan φ * v.re) : ℂ) * I) =
      ((n + (Real.cos φ * v.re + Real.sin φ * v.im) : ℝ) : ℂ) +
        (((n - m : ℤ) : ℝ) + (v.im - halfTan φ * v.re) : ℂ) * I := by
    unfold hShear
    have him : (((m + v.re : ℝ) : ℂ) + (((n - m : ℤ) : ℝ) + (v.im - halfTan φ * v.re) : ℂ) * I).im =
        ((n - m : ℤ) : ℝ) + (v.im - halfTan φ * v.re) := by simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
    rw [him, gA'_near hδ hδ2 φ (n - m) (hy1.trans (by linarith))]
    apply Complex.ext
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
      linear_combination (-v.re) * ha
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
  have hw : |Real.cos φ * v.re + Real.sin φ * v.im| ≤ δ / 2 := by
    have hc1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
    rw [abs_le] at hx hy ⊢; constructor <;> nlinarith
  have e3 : vShear (hB' δ φ) (((n + (Real.cos φ * v.re + Real.sin φ * v.im) : ℝ) : ℂ) +
        (((n - m : ℤ) : ℝ) + (v.im - halfTan φ * v.re) : ℂ) * I) =
      (n : ℂ) - m * I + v * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I) := by
    unfold vShear
    have hre : (((n + (Real.cos φ * v.re + Real.sin φ * v.im) : ℝ) : ℂ) +
        (((n - m : ℤ) : ℝ) + (v.im - halfTan φ * v.re) : ℂ) * I).re =
          (n : ℝ) + (Real.cos φ * v.re + Real.sin φ * v.im) := by
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
    rw [hre, hB'_near hδ hδ2 φ n (hw.trans (by linarith))]
    apply Complex.ext
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]; ring
    · simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
      linear_combination (-v.im) * ha + (-v.re) * ha'
  unfold paeth'
  rw [e1, e2, e3]

theorem paeth'_zero (δ : ℝ) (z : ℂ) :
    paeth' δ 0 z = vShear (fun x => -stair δ x) (hShear (stair δ) (vShear (fun x => -stair δ x) z)) := by
  have hg : gA' δ 0 = stair δ := by funext y; simp [gA']
  have hh : hB' δ 0 = fun x => -stair δ x := by funext x; simp [hB', halfTan]
  unfold paeth'; rw [hg, hh]

theorem paeth'_pi_div_two (δ : ℝ) (z : ℂ) : paeth' δ (Real.pi / 2) z = -I * z := by
  have hg : gA' δ (Real.pi / 2) = fun y => y := by funext y; simp [gA']
  have hh : hB' δ (Real.pi / 2) = fun x => -x := by funext x; simp [hB', halfTan]
  unfold paeth'; rw [hg, hh]
  apply Complex.ext <;> simp

/-! ### Corner spirals -/

/-- The rotation of `v` by the angle `α`. -/
def rot (α : ℝ) (v : ℂ) : ℂ := v * Complex.exp (α * I)

theorem norm_rot (α : ℝ) (v : ℂ) : ‖rot α v‖ = ‖v‖ := by
  unfold rot; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem rot_rot (α β : ℝ) (v : ℂ) : rot α (rot β v) = rot (α + β) v := by
  unfold rot; rw [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf

theorem rot_zero (v : ℂ) : rot 0 v = v := by simp [rot]

theorem rot_neg_rot (α : ℝ) (v : ℂ) : rot (-α) (rot α v) = v := by
  rw [rot_rot, neg_add_cancel, rot_zero]

theorem continuous_rot : Continuous (fun q : ℝ × ℂ => rot q.1 q.2) := by
  unfold rot
  exact continuous_snd.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))

theorem rot_mul_conj (φ : ℝ) (v : ℂ) :
    rot φ v * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I) = v := by
  unfold rot
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h : ((Real.cos φ : ℂ) + Real.sin φ * I) * ((Real.cos φ : ℂ) - Real.sin φ * I) = 1 := by
    have h1 : ((Real.cos φ : ℂ) + Real.sin φ * I) * ((Real.cos φ : ℂ) - Real.sin φ * I) =
        ((Real.cos φ ^ 2 + Real.sin φ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [h1, add_comm, Real.sin_sq_add_cos_sq]; simp
  rw [mul_assoc, h, mul_one]

/-- The nearest lattice point (coordinatewise rounding). -/
def nearLat (z : ℂ) : ℂ := ((round z.re : ℤ) : ℂ) + ((round z.im : ℤ) : ℂ) * I

theorem nearLat_lat_add (m n : ℤ) {v : ℂ} (hre : |v.re| < 1 / 2) (him : |v.im| < 1 / 2) :
    nearLat ((m : ℂ) + n * I + v) = (m : ℂ) + n * I := by
  unfold nearLat
  have h1 : round ((m : ℂ) + n * I + v).re = m := by
    rw [round_eq_iff]; simp; rw [abs_lt] at hre; constructor <;> linarith
  have h2 : round ((m : ℂ) + n * I + v).im = n := by
    rw [round_eq_iff]; simp; rw [abs_lt] at him; constructor <;> linarith
  rw [h1, h2]

theorem nearLat_add (z : ℂ) (m n : ℤ) : nearLat (z + ((m : ℂ) + n * I)) = nearLat z + ((m : ℂ) + n * I) := by
  unfold nearLat
  have h1 : (z + ((m : ℂ) + n * I)).re = z.re + m := by simp
  have h2 : (z + ((m : ℂ) + n * I)).im = z.im + n := by simp
  rw [h1, h2, round_add_intCast, round_add_intCast]; push_cast; ring

theorem norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- `nearLat z` is a nearest lattice point. -/
theorem norm_sub_nearLat_le (z : ℂ) (m n : ℤ) : ‖z - nearLat z‖ ≤ ‖z - ((m : ℂ) + n * I)‖ := by
  have h1 := round_le z.re m
  have h2 := round_le z.im n
  have e1 : (z - nearLat z).re = z.re - round z.re := by simp [nearLat]
  have e2 : (z - nearLat z).im = z.im - round z.im := by simp [nearLat]
  have e3 : (z - ((m : ℂ) + n * I)).re = z.re - m := by simp
  have e4 : (z - ((m : ℂ) + n * I)).im = z.im - n := by simp
  have hsq : ‖z - nearLat z‖ ^ 2 ≤ ‖z - ((m : ℂ) + n * I)‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, e1, e2, e3, e4]
    have a1 := sq_abs (z.re - round z.re)
    have a2 := sq_abs (z.re - m)
    have a3 := sq_abs (z.im - round z.im)
    have a4 := sq_abs (z.im - n)
    nlinarith [abs_nonneg (z.re - round z.re), abs_nonneg (z.im - round z.im)]
  by_contra h
  rw [not_le] at h
  nlinarith [norm_nonneg (z - nearLat z), norm_nonneg (z - ((m : ℂ) + n * I))]

theorem nearLat_eq (z : ℂ) : ∃ m n : ℤ, nearLat z = (m : ℂ) + n * I := ⟨round z.re, round z.im, rfl⟩

/-- **The corner spiral** with angle profile `β`: around every lattice point the circle of radius `r` turns by
`β r`. -/
def spiral (β : ℝ → ℝ) (z : ℂ) : ℂ := nearLat z + rot (β ‖z - nearLat z‖) (z - nearLat z)

theorem spiral_lat_add (β : ℝ → ℝ) (m n : ℤ) {v : ℂ} (hv : ‖v‖ < 1 / 2) :
    spiral β ((m : ℂ) + n * I + v) = (m : ℂ) + n * I + rot (β ‖v‖) v := by
  unfold spiral
  rw [nearLat_lat_add m n ((Complex.abs_re_le_norm v).trans_lt hv) ((Complex.abs_im_le_norm v).trans_lt hv)]
  ring_nf

theorem spiral_of_far (β : ℝ → ℝ) {R : ℝ} (hβ : ∀ r, R ≤ r → β r = 0) {z : ℂ} (hz : R ≤ ‖z - nearLat z‖) :
    spiral β z = z := by
  unfold spiral; rw [hβ _ hz, rot_zero]; ring

theorem spiral_add (β : ℝ → ℝ) (z : ℂ) (m n : ℤ) :
    spiral β (z + ((m : ℂ) + n * I)) = spiral β z + ((m : ℂ) + n * I) := by
  unfold spiral
  rw [nearLat_add]
  have : z + ((m : ℂ) + n * I) - (nearLat z + ((m : ℂ) + n * I)) = z - nearLat z := by ring
  rw [this]; ring

theorem spiral_neg_spiral (β : ℝ → ℝ) {R : ℝ} (hR : R < 1 / 2) (hβ : ∀ r, R ≤ r → β r = 0) (z : ℂ) :
    spiral (fun r => -β r) (spiral β z) = z := by
  obtain ⟨m, n, hmn⟩ := nearLat_eq z
  set v := z - nearLat z with hv
  have hz : z = (m : ℂ) + n * I + v := by rw [hv, hmn]; ring
  rcases lt_or_ge ‖v‖ R with hvR | hvR
  · rw [hz, spiral_lat_add β m n (hvR.trans hR)]
    rw [spiral_lat_add _ m n (by rw [norm_rot]; exact hvR.trans hR), norm_rot, rot_neg_rot]
  · have h1 : spiral β z = z := spiral_of_far β hβ (by rw [← hv]; exact hvR)
    rw [h1]
    exact spiral_of_far _ (fun r hr => by rw [hβ r hr, neg_zero]) (by rw [← hv]; exact hvR)

/-- **Joint continuity of a family of corner spirals** whose angle vanishes from radius `R < 1/8`. -/
theorem continuous_spiral_family {T : Type*} [TopologicalSpace T] {β : T → ℝ → ℝ}
    (hβ : Continuous (fun q : T × ℝ => β q.1 q.2)) {R : ℝ} (hR : R < 1 / 8)
    (hβ0 : ∀ t r, R ≤ r → β t r = 0) : Continuous (fun q : T × ℂ => spiral (β q.1) q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  obtain ⟨m, n, hmn⟩ := nearLat_eq z
  set ℓ : ℂ := (m : ℂ) + n * I with hℓ
  have hnear : ∀ᶠ q : T × ℂ in nhds (t, z), ‖q.2 - z‖ < 1 / 8 := by
    have : Continuous (fun q : T × ℂ => ‖q.2 - z‖) := (continuous_snd.sub continuous_const).norm
    exact this.continuousAt.eventually_lt continuousAt_const (by simp)
  rcases lt_or_ge ‖z - ℓ‖ (1 / 4) with hz | hz
  · -- near a lattice point: the explicit rotation formula around `ℓ`
    have hform : ∀ᶠ q : T × ℂ in nhds (t, z),
        spiral (β q.1) q.2 = ℓ + rot (β q.1 ‖q.2 - ℓ‖) (q.2 - ℓ) := by
      filter_upwards [hnear] with q hq
      have hq' : ‖q.2 - ℓ‖ < 1 / 2 := by
        calc ‖q.2 - ℓ‖ = ‖(q.2 - z) + (z - ℓ)‖ := by ring_nf
          _ ≤ ‖q.2 - z‖ + ‖z - ℓ‖ := norm_add_le _ _
          _ < 1 / 2 := by linarith
      have : q.2 = ℓ + (q.2 - ℓ) := by ring
      conv_lhs => rw [this]
      rw [hℓ, spiral_lat_add _ m n (by rw [← hℓ]; exact hq')]
    have hc : Continuous (fun q : T × ℂ => ℓ + rot (β q.1 ‖q.2 - ℓ‖) (q.2 - ℓ)) := by
      have h1 : Continuous (fun q : T × ℂ => β q.1 ‖q.2 - ℓ‖) :=
        hβ.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const).norm)
      exact continuous_const.add (continuous_rot.comp (h1.prodMk (continuous_snd.sub continuous_const)))
    exact hc.continuousAt.congr (by filter_upwards [hform] with q hq; exact hq.symm)
  · -- far from the lattice: the identity
    have hid : ∀ᶠ q : T × ℂ in nhds (t, z), spiral (β q.1) q.2 = q.2 := by
      filter_upwards [hnear] with q hq
      apply spiral_of_far _ (hβ0 q.1)
      obtain ⟨m', n', hmn'⟩ := nearLat_eq q.2
      have h1 : ‖z - ℓ‖ ≤ ‖z - nearLat q.2‖ := by
        have := norm_sub_nearLat_le z m' n'
        rw [hmn] at this; rw [hmn']; exact this
      have h2 : ‖z - nearLat q.2‖ ≤ ‖q.2 - z‖ + ‖q.2 - nearLat q.2‖ := by
        calc ‖z - nearLat q.2‖ = ‖(z - q.2) + (q.2 - nearLat q.2)‖ := by ring_nf
          _ ≤ ‖z - q.2‖ + ‖q.2 - nearLat q.2‖ := norm_add_le _ _
          _ = ‖q.2 - z‖ + ‖q.2 - nearLat q.2‖ := by rw [norm_sub_rev]
      linarith
    exact continuous_snd.continuousAt.congr (by filter_upwards [hid] with q hq; exact hq.symm)

/-! ### The isotopy families -/

/-- The radial cutoff: `1` on `[0, ε]`, `0` from `R`, linear in between. -/
def cut (ε R r : ℝ) : ℝ := max 0 (min 1 ((R - r) / (R - ε)))

theorem continuous_cut (ε R : ℝ) : Continuous (cut ε R) := by
  unfold cut
  exact continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))

theorem cut_of_le {ε R r : ℝ} (hεR : ε < R) (hr : r ≤ ε) : cut ε R r = 1 := by
  unfold cut
  rw [min_eq_left ((one_le_div (by linarith)).mpr (by linarith))]; simp

theorem cut_of_ge {ε R r : ℝ} (hεR : ε < R) (hr : R ≤ r) : cut ε R r = 0 := by
  unfold cut
  have : (R - r) / (R - ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (this.trans zero_le_one)]; exact max_eq_left this

/-- The rotation angle along the isotopy: `(π/2) · clamp t`. -/
def ang (t : ℝ) : ℝ := Real.pi / 2 * max 0 (min 1 t)

theorem continuous_ang : Continuous ang := by
  unfold ang; exact continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))

theorem ang_nonneg (t : ℝ) : 0 ≤ ang t :=
  mul_nonneg (by positivity) (le_max_left _ _)

theorem ang_le (t : ℝ) : ang t ≤ Real.pi / 2 := by
  unfold ang
  have h1 : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  nlinarith [Real.pi_pos]

theorem sin_ang_nonneg (t : ℝ) : 0 ≤ Real.sin (ang t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (ang_nonneg t) ((ang_le t).trans (by linarith [Real.pi_pos]))

theorem cos_ang_nonneg (t : ℝ) : 0 ≤ Real.cos (ang t) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [ang_nonneg t, Real.pi_pos], ang_le t⟩

theorem ang_zero : ang 0 = 0 := by simp [ang]
theorem ang_one : ang 1 = Real.pi / 2 := by simp [ang]

theorem continuous_halfTan_ang : Continuous (fun t => halfTan (ang t)) := by
  unfold halfTan
  exact (Real.continuous_sin.comp continuous_ang).div (continuous_const.add (Real.continuous_cos.comp continuous_ang))
    (fun t => by linarith [cos_ang_nonneg t])

/-! ### Inverses, lattice equivariance, and the two isotopy families -/

/-- The inverse of `paeth`. -/
def paethInv (δ φ : ℝ) (z : ℂ) : ℂ :=
  hShear (fun y => -gA δ φ y) (vShear (fun x => -hB δ φ x) (hShear (fun y => -gA δ φ y) z))

theorem paethInv_paeth (δ φ : ℝ) (z : ℂ) : paethInv δ φ (paeth δ φ z) = z := by
  unfold paethInv paeth; rw [hShear_neg, vShear_neg, hShear_neg]

theorem paeth_paethInv (δ φ : ℝ) (z : ℂ) : paeth δ φ (paethInv δ φ z) = z := by
  unfold paethInv paeth; rw [neg_hShear, neg_vShear, neg_hShear]

/-- The inverse of `paeth'`. -/
def paeth'Inv (δ φ : ℝ) (z : ℂ) : ℂ :=
  vShear (fun x => -hB' δ φ x) (hShear (fun y => -gA' δ φ y) (vShear (fun x => -hB' δ φ x) z))

theorem paeth'Inv_paeth' (δ φ : ℝ) (z : ℂ) : paeth'Inv δ φ (paeth' δ φ z) = z := by
  unfold paeth'Inv paeth'; rw [vShear_neg, hShear_neg, vShear_neg]

theorem paeth'_paeth'Inv (δ φ : ℝ) (z : ℂ) : paeth' δ φ (paeth'Inv δ φ z) = z := by
  unfold paeth'Inv paeth'; rw [neg_vShear, neg_hShear, neg_vShear]

/-- A horizontal shear whose profile commutes with integer translation moves the lattice by `(m, n) ↦ (m + n, n)`. -/
theorem hShear_add_lat {g : ℝ → ℝ} (hg : ∀ (y : ℝ) (k : ℤ), g (y + k) = g y + k) (z : ℂ) (m n : ℤ) :
    hShear g (z + ((m : ℂ) + n * I)) = hShear g z + (((m + n : ℤ) : ℂ) + n * I) := by
  unfold hShear
  have h : (z + ((m : ℂ) + n * I)).im = z.im + n := by simp
  rw [h, hg]; push_cast; ring

/-- A vertical shear whose profile anti-commutes with integer translation moves the lattice by `(m, n) ↦ (m, n - m)`. -/
theorem vShear_add_lat {h : ℝ → ℝ} (hh : ∀ (x : ℝ) (k : ℤ), h (x + k) = h x - k) (z : ℂ) (m n : ℤ) :
    vShear h (z + ((m : ℂ) + n * I)) = vShear h z + ((m : ℂ) + ((n - m : ℤ) : ℂ) * I) := by
  unfold vShear
  have e : (z + ((m : ℂ) + n * I)).re = z.re + m := by simp
  rw [e, hh]; push_cast; ring

theorem gA_add_int (δ φ y : ℝ) (k : ℤ) : gA δ φ (y + k) = gA δ φ y + k := by
  unfold gA; rw [stair_add_int]; ring

theorem hB_add_int (δ φ x : ℝ) (k : ℤ) : hB δ φ (x + k) = hB δ φ x - k := by
  unfold hB; rw [stair_add_int]; ring

theorem gA'_add_int (δ φ y : ℝ) (k : ℤ) : gA' δ φ (y + k) = gA' δ φ y + k := by
  unfold gA'; rw [stair_add_int]; ring

theorem hB'_add_int (δ φ x : ℝ) (k : ℤ) : hB' δ φ (x + k) = hB' δ φ x - k := by
  unfold hB'; rw [stair_add_int]; ring

/-- `paeth` moves the lattice by the quarter rotation `m + n i ↦ n - m i`. -/
theorem paeth_add_lat (δ φ : ℝ) (z : ℂ) (m n : ℤ) :
    paeth δ φ (z + ((m : ℂ) + n * I)) = paeth δ φ z + ((n : ℂ) - m * I) := by
  unfold paeth
  rw [hShear_add_lat (gA_add_int δ φ), vShear_add_lat (hB_add_int δ φ),
    hShear_add_lat (gA_add_int δ φ)]
  push_cast; ring

theorem paeth'_add_lat (δ φ : ℝ) (z : ℂ) (m n : ℤ) :
    paeth' δ φ (z + ((m : ℂ) + n * I)) = paeth' δ φ z + ((n : ℂ) - m * I) := by
  unfold paeth'
  rw [vShear_add_lat (hB'_add_int δ φ), hShear_add_lat (gA'_add_int δ φ),
    vShear_add_lat (hB'_add_int δ φ)]
  push_cast; ring

section Families

variable (δ ε R : ℝ)

/-- The corner spiral angle along the isotopy: `+φ(t)` on the corner disk of radius `ε`, decreasing to `0` at `R`. -/
def spiralAngle (t r : ℝ) : ℝ := ang t * cut ε R r

/-- **The isotopy family for `T_a T_b T_a`**: the corner spiral by `+φ(t)`, then Paeth's three shears. -/
def J (t : ℝ) (z : ℂ) : ℂ := paeth δ (ang t) (spiral (spiralAngle ε R t) z)

/-- Its inverse. -/
def Jinv (t : ℝ) (z : ℂ) : ℂ := spiral (fun r => -spiralAngle ε R t r) (paethInv δ (ang t) z)

/-- **The isotopy family for `T_b T_a T_b`**. -/
def J' (t : ℝ) (z : ℂ) : ℂ := paeth' δ (ang t) (spiral (spiralAngle ε R t) z)

def J'inv (t : ℝ) (z : ℂ) : ℂ := spiral (fun r => -spiralAngle ε R t r) (paeth'Inv δ (ang t) z)

variable {δ ε R}

theorem spiralAngle_of_ge (hεR : ε < R) (t : ℝ) {r : ℝ} (hr : R ≤ r) : spiralAngle ε R t r = 0 := by
  unfold spiralAngle; rw [cut_of_ge hεR hr, mul_zero]

theorem spiral_spiral_neg (hεR : ε < R) (hR : R < 1 / 2) (t : ℝ) (z : ℂ) :
    spiral (spiralAngle ε R t) (spiral (fun r => -spiralAngle ε R t r) z) = z := by
  have h := spiral_neg_spiral (fun r => -spiralAngle ε R t r) hR
    (fun r hr => by rw [spiralAngle_of_ge hεR t hr, neg_zero]) z
  simpa only [neg_neg] using h

theorem Jinv_J (hεR : ε < R) (hR : R < 1 / 2) (t : ℝ) (z : ℂ) : Jinv δ ε R t (J δ ε R t z) = z := by
  unfold Jinv J; rw [paethInv_paeth]
  exact spiral_neg_spiral _ hR (fun r hr => spiralAngle_of_ge hεR t hr) z

theorem J_Jinv (hεR : ε < R) (hR : R < 1 / 2) (t : ℝ) (z : ℂ) : J δ ε R t (Jinv δ ε R t z) = z := by
  unfold Jinv J; rw [spiral_spiral_neg hεR hR, paeth_paethInv]

theorem J'inv_J' (hεR : ε < R) (hR : R < 1 / 2) (t : ℝ) (z : ℂ) : J'inv δ ε R t (J' δ ε R t z) = z := by
  unfold J'inv J'; rw [paeth'Inv_paeth']
  exact spiral_neg_spiral _ hR (fun r hr => spiralAngle_of_ge hεR t hr) z

theorem J'_J'inv (hεR : ε < R) (hR : R < 1 / 2) (t : ℝ) (z : ℂ) : J' δ ε R t (J'inv δ ε R t z) = z := by
  unfold J'inv J'; rw [spiral_spiral_neg hεR hR, paeth'_paeth'Inv]

/-- **The isotopy is the identity near every corner** (up to the lattice permutation `m + n i ↦ n - m i`, which is
the identity on the torus). -/
theorem J_near (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hεR : ε < R) (hR : R < 1 / 2) (hεδ : ε ≤ δ / 4) (t : ℝ)
    (m n : ℤ) {v : ℂ} (hv : ‖v‖ ≤ ε) :
    J δ ε R t ((m : ℂ) + n * I + v) = (n : ℂ) - m * I + v := by
  unfold J
  rw [spiral_lat_add _ m n (by linarith), spiralAngle, cut_of_le hεR hv, mul_one,
    paeth_near hδ hδ2 (sin_ang_nonneg t) (Real.sin_le_one _) (cos_ang_nonneg t) m n
      (by rw [norm_rot]; linarith),
    rot_mul_conj]

theorem J'_near (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hεR : ε < R) (hR : R < 1 / 2) (hεδ : ε ≤ δ / 4) (t : ℝ)
    (m n : ℤ) {v : ℂ} (hv : ‖v‖ ≤ ε) :
    J' δ ε R t ((m : ℂ) + n * I + v) = (n : ℂ) - m * I + v := by
  unfold J'
  rw [spiral_lat_add _ m n (by linarith), spiralAngle, cut_of_le hεR hv, mul_one,
    paeth'_near hδ hδ2 (sin_ang_nonneg t) (Real.sin_le_one _) (cos_ang_nonneg t) m n
      (by rw [norm_rot]; linarith),
    rot_mul_conj]

/-- **At `t = 0`** the family is the product of the three twists `T_a T_b T_a`. -/
theorem J_zero (z : ℂ) :
    J δ ε R 0 z = hShear (stair δ) (vShear (fun x => -stair δ x) (hShear (stair δ) z)) := by
  have hs : spiral (spiralAngle ε R 0) z = z := by
    have : spiralAngle ε R 0 = fun _ => 0 := by funext r; simp [spiralAngle, ang_zero]
    rw [this]; unfold spiral; rw [rot_zero]; ring
  unfold J; rw [hs, ang_zero, paeth_zero]

theorem J'_zero (z : ℂ) :
    J' δ ε R 0 z = vShear (fun x => -stair δ x) (hShear (stair δ) (vShear (fun x => -stair δ x) z)) := by
  have hs : spiral (spiralAngle ε R 0) z = z := by
    have : spiralAngle ε R 0 = fun _ => 0 := by funext r; simp [spiralAngle, ang_zero]
    rw [this]; unfold spiral; rw [rot_zero]; ring
  unfold J'; rw [hs, ang_zero, paeth'_zero]

/-- **At `t = 1`** both families are the quarter rotation after the same corner spiral by `+π/2`. -/
theorem J_one (z : ℂ) : J δ ε R 1 z = -I * spiral (spiralAngle ε R 1) z := by
  unfold J; rw [ang_one, paeth_pi_div_two]

theorem J'_one (z : ℂ) : J' δ ε R 1 z = -I * spiral (spiralAngle ε R 1) z := by
  unfold J'; rw [ang_one, paeth'_pi_div_two]

theorem J_one_eq_J'_one : J δ ε R 1 = J' δ ε R 1 := by
  funext z; rw [J_one, J'_one]

/-- Lattice equivariance of the families. -/
theorem J_add_lat (t : ℝ) (z : ℂ) (m n : ℤ) :
    J δ ε R t (z + ((m : ℂ) + n * I)) = J δ ε R t z + ((n : ℂ) - m * I) := by
  unfold J; rw [spiral_add, paeth_add_lat]

theorem J'_add_lat (t : ℝ) (z : ℂ) (m n : ℤ) :
    J' δ ε R t (z + ((m : ℂ) + n * I)) = J' δ ε R t z + ((n : ℂ) - m * I) := by
  unfold J'; rw [spiral_add, paeth'_add_lat]

/-! #### Joint continuity -/

theorem continuous_stair_family (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℝ => stair δ q.2) :=
  (continuous_stair hδ hδ2).comp (continuous_snd : Continuous (fun q : ℝ × ℝ => q.2))

theorem continuous_gA_family (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℝ => gA δ (ang q.1) q.2) := by
  unfold gA
  have h1 : Continuous (fun q : ℝ × ℝ => halfTan (ang q.1)) :=
    continuous_halfTan_ang.comp (continuous_fst : Continuous (fun q : ℝ × ℝ => q.1))
  have h2 : Continuous (fun q : ℝ × ℝ => q.2) := continuous_snd
  exact (h1.mul h2).add ((continuous_const.sub h1).mul (continuous_stair_family hδ hδ2))

theorem continuous_hB_family (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℝ => hB δ (ang q.1) q.2) := by
  unfold hB
  have h1 : Continuous (fun q : ℝ × ℝ => Real.sin (ang q.1)) :=
    (Real.continuous_sin.comp continuous_ang).comp (continuous_fst : Continuous (fun q : ℝ × ℝ => q.1))
  have h2 : Continuous (fun q : ℝ × ℝ => q.2) := continuous_snd
  exact ((h1.mul h2).add ((continuous_const.sub h1).mul (continuous_stair_family hδ hδ2))).neg

theorem continuous_gA'_family (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℝ => gA' δ (ang q.1) q.2) := by
  unfold gA'
  have h1 : Continuous (fun q : ℝ × ℝ => Real.sin (ang q.1)) :=
    (Real.continuous_sin.comp continuous_ang).comp (continuous_fst : Continuous (fun q : ℝ × ℝ => q.1))
  have h2 : Continuous (fun q : ℝ × ℝ => q.2) := continuous_snd
  exact (h1.mul h2).add ((continuous_const.sub h1).mul (continuous_stair_family hδ hδ2))

theorem continuous_hB'_family (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℝ => hB' δ (ang q.1) q.2) := by
  unfold hB'
  have h1 : Continuous (fun q : ℝ × ℝ => halfTan (ang q.1)) :=
    continuous_halfTan_ang.comp (continuous_fst : Continuous (fun q : ℝ × ℝ => q.1))
  have h2 : Continuous (fun q : ℝ × ℝ => q.2) := continuous_snd
  exact ((h1.mul h2).add ((continuous_const.sub h1).mul (continuous_stair_family hδ hδ2))).neg

theorem continuous_spiralAngle (ε R : ℝ) : Continuous (fun q : ℝ × ℝ => spiralAngle ε R q.1 q.2) := by
  unfold spiralAngle
  exact (continuous_ang.comp (continuous_fst : Continuous (fun q : ℝ × ℝ => q.1))).mul
    ((continuous_cut ε R).comp (continuous_snd : Continuous (fun q : ℝ × ℝ => q.2)))

theorem continuous_spiral_t (hεR : ε < R) (hR : R < 1 / 8) :
    Continuous (fun q : ℝ × ℂ => spiral (spiralAngle ε R q.1) q.2) :=
  continuous_spiral_family (β := fun t r => spiralAngle ε R t r) (continuous_spiralAngle ε R) hR
    (fun t _ hr => spiralAngle_of_ge hεR t hr)

theorem continuous_spiral_neg_t (hεR : ε < R) (hR : R < 1 / 8) :
    Continuous (fun q : ℝ × ℂ => spiral (fun r => -spiralAngle ε R q.1 r) q.2) :=
  continuous_spiral_family (β := fun t r => -spiralAngle ε R t r) (continuous_spiralAngle ε R).neg hR
    (fun t _ hr => by rw [spiralAngle_of_ge hεR t hr, neg_zero])

/-- Composition of a family of maps after another family. -/
theorem continuous_family_comp {f g : ℝ × ℂ → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun q : ℝ × ℂ => f (q.1, g q)) :=
  hf.comp (continuous_fst.prodMk hg)

theorem continuous_hS (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℂ => hShear (gA δ (ang q.1)) q.2) :=
  continuous_hShear_family (g := fun t y => gA δ (ang t) y) (continuous_gA_family hδ hδ2)

theorem continuous_hS_neg (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℂ => hShear (fun y => -gA δ (ang q.1) y) q.2) :=
  continuous_hShear_family (g := fun t y => -gA δ (ang t) y) (continuous_gA_family hδ hδ2).neg

theorem continuous_vS (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℂ => vShear (hB δ (ang q.1)) q.2) :=
  continuous_vShear_family (h := fun t x => hB δ (ang t) x) (continuous_hB_family hδ hδ2)

theorem continuous_vS_neg (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℂ => vShear (fun x => -hB δ (ang q.1) x) q.2) :=
  continuous_vShear_family (h := fun t x => -hB δ (ang t) x) (continuous_hB_family hδ hδ2).neg

theorem continuous_hS' (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℂ => hShear (gA' δ (ang q.1)) q.2) :=
  continuous_hShear_family (g := fun t y => gA' δ (ang t) y) (continuous_gA'_family hδ hδ2)

theorem continuous_hS'_neg (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℂ => hShear (fun y => -gA' δ (ang q.1) y) q.2) :=
  continuous_hShear_family (g := fun t y => -gA' δ (ang t) y) (continuous_gA'_family hδ hδ2).neg

theorem continuous_vS' (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℂ => vShear (hB' δ (ang q.1)) q.2) :=
  continuous_vShear_family (h := fun t x => hB' δ (ang t) x) (continuous_hB'_family hδ hδ2)

theorem continuous_vS'_neg (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Continuous (fun q : ℝ × ℂ => vShear (fun x => -hB' δ (ang q.1) x) q.2) :=
  continuous_vShear_family (h := fun t x => -hB' δ (ang t) x) (continuous_hB'_family hδ hδ2).neg

theorem continuous_J (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hεR : ε < R) (hR : R < 1 / 8) :
    Continuous (fun q : ℝ × ℂ => J δ ε R q.1 q.2) :=
  continuous_family_comp (continuous_hS hδ hδ2) (continuous_family_comp (continuous_vS hδ hδ2)
    (continuous_family_comp (continuous_hS hδ hδ2) (continuous_spiral_t hεR hR)))

theorem continuous_Jinv (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hεR : ε < R) (hR : R < 1 / 8) :
    Continuous (fun q : ℝ × ℂ => Jinv δ ε R q.1 q.2) :=
  continuous_family_comp (continuous_spiral_neg_t hεR hR) (continuous_family_comp (continuous_hS_neg hδ hδ2)
    (continuous_family_comp (continuous_vS_neg hδ hδ2) (continuous_hS_neg hδ hδ2)))

theorem continuous_J' (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hεR : ε < R) (hR : R < 1 / 8) :
    Continuous (fun q : ℝ × ℂ => J' δ ε R q.1 q.2) :=
  continuous_family_comp (continuous_vS' hδ hδ2) (continuous_family_comp (continuous_hS' hδ hδ2)
    (continuous_family_comp (continuous_vS' hδ hδ2) (continuous_spiral_t hεR hR)))

theorem continuous_J'inv (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hεR : ε < R) (hR : R < 1 / 8) :
    Continuous (fun q : ℝ × ℂ => J'inv δ ε R q.1 q.2) :=
  continuous_family_comp (continuous_spiral_neg_t hεR hR) (continuous_family_comp (continuous_vS'_neg hδ hδ2)
    (continuous_family_comp (continuous_hS'_neg hδ hδ2) (continuous_vS'_neg hδ hδ2)))

end Families

/-! ### Packaging: the braid relation as an explicit isotopy -/

/-- A jointly continuous family of homeomorphisms of the plane with jointly continuous inverses. -/
structure PlaneIso where
  H : ℝ → ℂ ≃ₜ ℂ
  cont : Continuous (fun q : ℝ × ℂ => H q.1 q.2)
  cont_symm : Continuous (fun q : ℝ × ℂ => (H q.1).symm q.2)

section Braid

variable {δ ε R : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hεR : ε < R) (hR : R < 1 / 8)
include hδ hδ2 hεR hR

theorem Jinv_one_eq_J'inv_one : Jinv δ ε R 1 = J'inv δ ε R 1 := by
  funext z
  calc Jinv δ ε R 1 z = J'inv δ ε R 1 (J' δ ε R 1 (Jinv δ ε R 1 z)) := (J'inv_J' hεR (by linarith) 1 _).symm
    _ = J'inv δ ε R 1 (J δ ε R 1 (Jinv δ ε R 1 z)) := by rw [J_one_eq_J'_one]
    _ = J'inv δ ε R 1 z := by rw [J_Jinv hεR (by linarith)]

/-- **The braid relation as an explicit isotopy.** For `t ≤ 1` the family `J` (from `T_a T_b T_a` at `t = 0` to the
quarter rotation after the corner spiral at `t = 1`), for `t ≥ 1` the family `J'` run backwards (to `T_b T_a T_b` at
`t = 2`). -/
def braidFam (δ ε R t : ℝ) (z : ℂ) : ℂ := if t ≤ 1 then J δ ε R t z else J' δ ε R (2 - t) z

def braidFamInv (δ ε R t : ℝ) (z : ℂ) : ℂ := if t ≤ 1 then Jinv δ ε R t z else J'inv δ ε R (2 - t) z

theorem continuous_braidFam : Continuous (fun q : ℝ × ℂ => braidFam δ ε R q.1 q.2) := by
  have h1 : Continuous (fun q : ℝ × ℂ => J δ ε R q.1 q.2) := continuous_J hδ hδ2 hεR hR
  have h2 : Continuous (fun q : ℝ × ℂ => J' δ ε R (2 - q.1) q.2) :=
    ((continuous_J' hδ hδ2 hεR hR).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).congr
      (fun _ => rfl)
  have h3 : Continuous (fun q : ℝ × ℂ => q.1) := continuous_fst
  have h4 : Continuous (fun _ : ℝ × ℂ => (1 : ℝ)) := continuous_const
  refine (Continuous.if_le h1 h2 h3 h4 ?_).congr (fun _ => rfl)
  intro q hq
  rw [hq, show (2 : ℝ) - 1 = 1 by norm_num, J_one_eq_J'_one]

theorem continuous_braidFamInv : Continuous (fun q : ℝ × ℂ => braidFamInv δ ε R q.1 q.2) := by
  have h1 : Continuous (fun q : ℝ × ℂ => Jinv δ ε R q.1 q.2) := continuous_Jinv hδ hδ2 hεR hR
  have h2 : Continuous (fun q : ℝ × ℂ => J'inv δ ε R (2 - q.1) q.2) :=
    ((continuous_J'inv hδ hδ2 hεR hR).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).congr
      (fun _ => rfl)
  have h3 : Continuous (fun q : ℝ × ℂ => q.1) := continuous_fst
  have h4 : Continuous (fun _ : ℝ × ℂ => (1 : ℝ)) := continuous_const
  refine (Continuous.if_le h1 h2 h3 h4 ?_).congr (fun _ => rfl)
  intro q hq
  rw [hq, show (2 : ℝ) - 1 = 1 by norm_num, Jinv_one_eq_J'inv_one hδ hδ2 hεR hR]

theorem braidFamInv_braidFam (t : ℝ) (z : ℂ) : braidFamInv δ ε R t (braidFam δ ε R t z) = z := by
  unfold braidFam braidFamInv
  split_ifs
  · exact Jinv_J hεR (by linarith) t z
  · exact J'inv_J' hεR (by linarith) (2 - t) z

theorem braidFam_braidFamInv (t : ℝ) (z : ℂ) : braidFam δ ε R t (braidFamInv δ ε R t z) = z := by
  unfold braidFam braidFamInv
  split_ifs
  · exact J_Jinv hεR (by linarith) t z
  · exact J'_J'inv hεR (by linarith) (2 - t) z

/-- The homeomorphisms of the braid isotopy. -/
def braidHomeo (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun := braidFam δ ε R t
  invFun := braidFamInv δ ε R t
  left_inv := braidFamInv_braidFam hδ hδ2 hεR hR t
  right_inv := braidFam_braidFamInv hδ hδ2 hεR hR t
  continuous_toFun :=
    ((continuous_braidFam hδ hδ2 hεR hR).comp (continuous_const.prodMk continuous_id)).congr (fun _ => rfl)
  continuous_invFun :=
    ((continuous_braidFamInv hδ hδ2 hεR hR).comp (continuous_const.prodMk continuous_id)).congr (fun _ => rfl)

theorem braidHomeo_apply (t : ℝ) (z : ℂ) : braidHomeo hδ hδ2 hεR hR t z = braidFam δ ε R t z := rfl

theorem braidHomeo_symm_apply (t : ℝ) (z : ℂ) :
    (braidHomeo hδ hδ2 hεR hR t).symm z = braidFamInv δ ε R t z := rfl

/-- **The braid isotopy** `T_a T_b T_a ≃ T_b T_a T_b`, a jointly continuous family of homeomorphisms of the plane with
jointly continuous inverses. -/
def braidIso : PlaneIso where
  H := braidHomeo hδ hδ2 hεR hR
  cont := (continuous_braidFam hδ hδ2 hεR hR).congr (fun _ => rfl)
  cont_symm := (continuous_braidFamInv hδ hδ2 hεR hR).congr (fun _ => rfl)

theorem braidIso_zero (z : ℂ) :
    (braidIso hδ hδ2 hεR hR).H 0 z =
      hShear (stair δ) (vShear (fun x => -stair δ x) (hShear (stair δ) z)) := by
  have h : (braidIso hδ hδ2 hεR hR).H 0 z = braidFam δ ε R 0 z := rfl
  rw [h]; unfold braidFam
  split_ifs with hc
  · rw [J_zero]
  · exact absurd zero_le_one hc

theorem braidIso_two (z : ℂ) :
    (braidIso hδ hδ2 hεR hR).H 2 z =
      vShear (fun x => -stair δ x) (hShear (stair δ) (vShear (fun x => -stair δ x) z)) := by
  have h : (braidIso hδ hδ2 hεR hR).H 2 z = braidFam δ ε R 2 z := rfl
  rw [h]; unfold braidFam
  split_ifs with hc
  · norm_num at hc
  · rw [show (2 : ℝ) - 2 = 0 by norm_num, J'_zero]

/-- At `t = 1` the braid isotopy is the quarter rotation after the corner spiral by `+π/2`. -/
theorem braidIso_one (z : ℂ) : (braidIso hδ hδ2 hεR hR).H 1 z = -I * spiral (spiralAngle ε R 1) z := by
  have h : (braidIso hδ hδ2 hεR hR).H 1 z = braidFam δ ε R 1 z := rfl
  rw [h]; unfold braidFam
  split_ifs with hc
  · rw [J_one]
  · exact absurd le_rfl hc

/-- Every map of the braid isotopy is the identity near every corner, up to the lattice permutation
`m + n i ↦ n - m i` (the identity on the torus). -/
theorem braidIso_near (hεδ : ε ≤ δ / 4) (t : ℝ) (m n : ℤ) {v : ℂ} (hv : ‖v‖ ≤ ε) :
    (braidIso hδ hδ2 hεR hR).H t ((m : ℂ) + n * I + v) = (n : ℂ) - m * I + v := by
  have h : (braidIso hδ hδ2 hεR hR).H t ((m : ℂ) + n * I + v) = braidFam δ ε R t ((m : ℂ) + n * I + v) := rfl
  rw [h]; unfold braidFam
  split_ifs
  · exact J_near hδ hδ2 hεR (by linarith) hεδ t m n hv
  · exact J'_near hδ hδ2 hεR (by linarith) hεδ (2 - t) m n hv

/-- Lattice equivariance of the braid isotopy. -/
theorem braidIso_add_lat (t : ℝ) (z : ℂ) (m n : ℤ) :
    (braidIso hδ hδ2 hεR hR).H t (z + ((m : ℂ) + n * I)) =
      (braidIso hδ hδ2 hεR hR).H t z + ((n : ℂ) - m * I) := by
  have h1 : (braidIso hδ hδ2 hεR hR).H t (z + ((m : ℂ) + n * I)) = braidFam δ ε R t (z + ((m : ℂ) + n * I)) :=
    rfl
  have h2 : (braidIso hδ hδ2 hεR hR).H t z = braidFam δ ε R t z := rfl
  rw [h1, h2]; unfold braidFam
  split_ifs
  · exact J_add_lat t z m n
  · exact J'_add_lat (2 - t) z m n

end Braid

end Poincare4D.ActualBoundaryPsi.TorusCore
