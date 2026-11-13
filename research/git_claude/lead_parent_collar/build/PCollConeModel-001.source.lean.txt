import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# LEAD-CL-PARENT-COLLAR rev 2: the model monotonicity lemma of the redesigned junction cone

In the port polar coordinates the only row of the junction cone that depends on the slice variable `X = τ − τ_j`
is the base radius `r`. On the local side of the left junction (`X ≥ 0`), at the leading order of
`JunctionDeriv`, the two collars read
```
local (rev 2):  r_loc = −a·X − W        outside:  r_out = −b·X
```
with `a = 2(R − L)` (`1/2` for the positive sign, `2π + 1/2` for the negative sign), `b = 3/2`, and
`W = D̃` the regularised depth: the redesign subtracts `φ·(D̃ − D)` from the local base radius, so the depth term
of the radial jump is the SAME `D̃` as the cone width. The cone is `r = r_loc + w·(r_out − r_loc)`,
`w = 1 − smoothTransition(2X/W)`, i.e. `coneModel a b W X = −b·X − smoothTransition(2X/W)·((a − b)X + W)`.

* `coneModel_strictAnti`: for `0 < a`, `0 < b`, `b − a ≤ 2`, `0 < W` the model radial row is strictly
  decreasing on all of `ℝ` (no derivative, no shape condition on `smoothTransition` beyond monotonicity and
  `0 ≤ · ≤ 1`, `= 0` on `(−∞, 0]`, `= 1` on `[1, ∞)`). Both signs: `coneModel_pos`, `coneModel_neg`.
* `coneModel2_injective`: the 2D model `(X, D) ↦ (r, ρ) = (coneModel a b √(D² + l²) X, −D)` is injective on
  `ℝ²` for every `l` with `0 < l` (every depth, including the outside extension `D < 0`).
* `coneModel_separates_review_pair`: the redesigned model separates the review's colliding pair `W/4`, `W/2`.
-/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead

/-- The model radial row of the redesigned cone at the left junction. -/
def coneModel (a b W X : ℝ) : ℝ := -b * X - Real.smoothTransition (2 * X / W) * ((a - b) * X + W)

theorem st_lt_imp {y y' : ℝ} (h : Real.smoothTransition y < Real.smoothTransition y') : 0 < y' ∧ y < 1 := by
  constructor
  · by_contra hy
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.mp hy)] at h
    linarith [Real.smoothTransition.nonneg y]
  · by_contra hy
    rw [Real.smoothTransition.one_of_one_le (not_lt.mp hy)] at h
    linarith [Real.smoothTransition.le_one y']

theorem coneModel_strictAnti {a b W : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b - a ≤ 2) (hW : 0 < W) :
    StrictAnti (coneModel a b W) := by
  intro X X' hX
  set y := 2 * X / W
  set y' := 2 * X' / W
  have hyy : y ≤ y' := by
    simp only [y, y']; exact div_le_div_of_nonneg_right (by linarith) hW.le
  have hmono : Real.smoothTransition y ≤ Real.smoothTransition y' := Real.smoothTransition.monotone hyy
  have s0 := Real.smoothTransition.nonneg y
  have s1 := Real.smoothTransition.le_one y
  have t0 := Real.smoothTransition.nonneg y'
  have t1 := Real.smoothTransition.le_one y'
  simp only [coneModel]
  rcases eq_or_lt_of_le hmono with heq | hlt
  · -- equal weights
    rw [← heq]
    rcases le_total b a with hle | hle
    · nlinarith [mul_nonneg s0 (mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hX.le))]
    · nlinarith [mul_nonneg s0 (mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hX.le)),
        mul_le_mul_of_nonneg_right s1 (mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hX.le))]
  · obtain ⟨hy'0, hy1⟩ := st_lt_imp hlt
    have hX'0 : 0 < X' := by
      have : 0 < 2 * X' / W := hy'0
      have := (div_pos_iff_of_pos_right hW).mp this; linarith
    have hX1 : X < W / 2 := by
      have : 2 * X / W < 1 := hy1
      rw [div_lt_one hW] at this; linarith
    have hd : 0 ≤ Real.smoothTransition y' - Real.smoothTransition y := by linarith
    rcases le_total b a with hle | hle
    · -- a ≥ b: use the factor at X'
      have hf : 0 < (a - b) * X' + W := by nlinarith
      have key : (-b * X' - Real.smoothTransition y' * ((a - b) * X' + W)) -
          (-b * X - Real.smoothTransition y * ((a - b) * X + W)) =
          -(b * (X' - X) + (Real.smoothTransition y' - Real.smoothTransition y) * ((a - b) * X' + W) +
            Real.smoothTransition y * ((a - b) * (X' - X))) := by ring
      have h1 : 0 ≤ (Real.smoothTransition y' - Real.smoothTransition y) * ((a - b) * X' + W) :=
        mul_nonneg hd hf.le
      have h2 : 0 ≤ Real.smoothTransition y * ((a - b) * (X' - X)) :=
        mul_nonneg s0 (mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hX.le))
      have h3 : 0 < b * (X' - X) := mul_pos hb (sub_pos.mpr hX)
      linarith
    · -- a ≤ b: use the factor at X
      have hf : 0 < (a - b) * X + W := by
        rcases le_or_gt X 0 with hx | hx
        · nlinarith [mul_nonneg (sub_nonneg.mpr hle) (neg_nonneg.mpr hx)]
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - (b - a)) hx.le]
      have key : (-b * X' - Real.smoothTransition y' * ((a - b) * X' + W)) -
          (-b * X - Real.smoothTransition y * ((a - b) * X + W)) =
          -(b * (X' - X) + (Real.smoothTransition y' - Real.smoothTransition y) * ((a - b) * X + W) +
            Real.smoothTransition y' * ((a - b) * (X' - X))) := by ring
      have h1 : 0 ≤ (Real.smoothTransition y' - Real.smoothTransition y) * ((a - b) * X + W) :=
        mul_nonneg hd hf.le
      have h2 : (a - b) * (X' - X) ≤ Real.smoothTransition y' * ((a - b) * (X' - X)) := by
        have hn : (a - b) * (X' - X) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        nlinarith
      have h3 : 0 < a * (X' - X) := mul_pos ha (sub_pos.mpr hX)
      nlinarith

/-- Positive sign: `a = 2(R − L) = 1/2`, `b = 3/2`. -/
theorem coneModel_pos {W : ℝ} (hW : 0 < W) : StrictAnti (coneModel (1 / 2) (3 / 2) W) :=
  coneModel_strictAnti (by norm_num) (by norm_num) (by norm_num) hW

/-- Negative sign: `a = 2(R − L) = 2π + 1/2`, `b = 3/2`. -/
theorem coneModel_neg {W : ℝ} (hW : 0 < W) : StrictAnti (coneModel (2 * Real.pi + 1 / 2) (3 / 2) W) :=
  coneModel_strictAnti (by positivity) (by norm_num) (by linarith [Real.pi_pos]) hW

/-- The 2D model `(X, D) ↦ (r, ρ)` with the regularised width `√(D² + l²)` is injective for `l > 0`. -/
theorem coneModel2_injective {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b - a ≤ 2) (hl : 0 < l) :
    Function.Injective (fun p : ℝ × ℝ => (coneModel a b (Real.sqrt (p.2 ^ 2 + l ^ 2)) p.1, -p.2)) := by
  intro p p' h
  simp only [Prod.mk.injEq, neg_inj] at h
  obtain ⟨h1, h2⟩ := h
  have hW : 0 < Real.sqrt (p.2 ^ 2 + l ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [h2] at h1 hW
  have := (coneModel_strictAnti ha hb hab hW).injective h1
  exact Prod.ext this h2

/-- The review's colliding pair of the revision-1 model is separated by the revision-2 model. -/
theorem coneModel_separates_review_pair {W : ℝ} (hW : 0 < W) :
    coneModel (1 / 2) (3 / 2) W (W / 4) ≠ coneModel (1 / 2) (3 / 2) W (W / 2) :=
  ((coneModel_pos hW).injective.ne (by linarith))

end Poincare4D.ParentCollarLead

#print axioms Poincare4D.ParentCollarLead.coneModel2_injective
#print axioms Poincare4D.ParentCollarLead.coneModel_neg
