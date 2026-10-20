import ActualBoundaryPsiTorusChartQuad

/-!
# E2.5d: the chart of the whole floor page, by reflecting the first-quadrant chart

Same task (CL-ACTUAL-BOUNDARY-PSI), route `E2-TORUS-ROUTE.md`, step 2.

* The axis traces of the first-quadrant lift: `quadLift_c1` (`[0, 31/32] ↦ Y = -1/2`), `quadLift_a1`
  (`[33/32, 8] ↦ Y = 0`), `quadLift_a2` (`[0, 8i] ↦ X = 0`), and the converses `c1_of_quadLift`, `a1_of_quadLift`,
  `a2_of_quadLift`.
* `refl a b`: the four reflections `id, conj, -conj, -id` of the page and of the lift.
* `floorChart q = π (refl (quadrant of q) (quadLift (refl (quadrant of q) q)))`.
* **`continuousOn_floorChart`, `injOn_floorChart`, `image_floorChart`**: on the floor page
  `floorPage = {|q| ≤ 8, |q ∓ 1| ≥ 1/32}` the chart is continuous and injective, with image `π '' Lpage`,
  `Lpage = [-1/4, 1/4] × [-1/2, 1/2]` minus the disk `|w| < 1/40`.

Not claimed: the band, the glued chart of the floor surface, `Z`, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TorusCore

open Complex Set Metric Topology Filter

/-! ### The axis traces of the first-quadrant lift -/

/-- The `X`-coordinate along `c1 = [0, 31/32]`. -/
def c1X (x : ℝ) : ℝ := if x ≤ 3 / 4 then x / 4 else collarX (1 - x)

/-- The `X`-coordinate along `a1 = [33/32, 8]`. -/
def a1X (x : ℝ) : ℝ :=
  if x ≤ 5 / 4 then collarX (x - 1) else if x ≤ 2 then 3 / 16 - 7 / 80 * ((x - 5 / 4) * (4 / 3)) else 1 / (5 * x)

/-- The `Y`-coordinate along `a2 = [0, 8i]`. -/
def a2Y (y : ℝ) : ℝ := if y ≤ 2 then y / 5 - 1 / 2 else -(1 / (5 * y))

theorem ofReal_sub_one_norm {x : ℝ} : ‖(x : ℂ) - 1‖ = |x - 1| := by
  rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]

theorem quadLift_c1 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 31 / 32) :
    (quadLift (x : ℂ)).re = c1X x ∧ (quadLift (x : ℂ)).im = -(1 / 2) := by
  by_cases hx : x ≤ 3 / 4
  · have hmem : (x : ℂ) ∈ midQ := by
      refine ⟨by simpa using h0, by simp, ?_, ?_⟩ <;> simp <;> nlinarith
    have hτ : x * (4 / 3) ∈ unitInterval := ⟨by linarith, by linarith⟩
    have he : (x : ℂ) = mp1 (x * (4 / 3)) := by rw [mp1]; congr 1; ring
    rw [quadLift_mid hmem, he, midChart_mp1 hτ]
    simp only [c1X, hx, ↓reduceIte, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, tp1_re, tp1_im]
    constructor <;> ring
  · have hx' : 3 / 4 < x := lt_of_not_ge hx
    have hn : ‖(x : ℂ) - 1‖ = 1 - x := by rw [ofReal_sub_one_norm, abs_of_neg (by linarith)]; ring
    have hmem : (x : ℂ) ∈ collarQ := ⟨by simp, by rw [hn]; linarith, by rw [hn]; linarith⟩
    have harg : Complex.arg ((x : ℂ) - 1) = Real.pi := by
      rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.arg_ofReal_of_neg (by linarith)
    refine ⟨?_, ?_⟩
    · rw [quadLift_collar hmem, collarLift_re, hn, c1X, ite_eq_right hx]
    · rw [quadLift_collar hmem, collarLift_im, harg]; field_simp

theorem quadLift_a1 {x : ℝ} (h0 : 33 / 32 ≤ x) (h1 : x ≤ 8) :
    (quadLift (x : ℂ)).re = a1X x ∧ (quadLift (x : ℂ)).im = 0 := by
  by_cases hx : x ≤ 5 / 4
  · have hn : ‖(x : ℂ) - 1‖ = x - 1 := by rw [ofReal_sub_one_norm, abs_of_nonneg (by linarith)]
    have hmem : (x : ℂ) ∈ collarQ := ⟨by simp, by rw [hn]; linarith, by rw [hn]; linarith⟩
    have harg : Complex.arg ((x : ℂ) - 1) = 0 := by
      rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.arg_ofReal_of_nonneg (by linarith)
    refine ⟨?_, ?_⟩
    · rw [quadLift_collar hmem, collarLift_re, hn, a1X, ite_eq_left hx]
    · rw [quadLift_collar hmem, collarLift_im, harg]; simp
  by_cases hx2 : x ≤ 2
  · have hx' : 5 / 4 < x := lt_of_not_ge hx
    have hmem : (x : ℂ) ∈ midQ := by
      refine ⟨by simp; linarith, by simp, ?_, ?_⟩ <;> simp <;> nlinarith
    have hτ : (x - 5 / 4) * (4 / 3) ∈ unitInterval := ⟨by nlinarith, by nlinarith⟩
    have he : (x : ℂ) = mp3 ((x - 5 / 4) * (4 / 3)) := by rw [mp3]; congr 1; ring
    rw [quadLift_mid hmem, he, midChart_mp3 hτ]
    simp only [a1X, hx, hx2, ↓reduceIte, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, tp3_re,
      tp3_im]
    constructor
    · ring
    · ring
  · have hx' : 2 < x := lt_of_not_ge hx2
    have hmem : (x : ℂ) ∈ ringQ := by
      refine ⟨by simp; linarith, by simp, ?_, ?_⟩ <;>
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] <;> linarith
    rw [quadLift_ring hmem, ringLift_re, ringLift_im]
    simp only [a1X, hx, hx2, ↓reduceIte, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
    constructor
    · field_simp
    · simp

theorem quadLift_a2 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 8) :
    (quadLift ((y : ℂ) * I)).re = 0 ∧ (quadLift ((y : ℂ) * I)).im = a2Y y := by
  by_cases hy : y ≤ 2
  · have hmem : (y : ℂ) * I ∈ midQ := by
      refine ⟨by simp, by simpa using h0, ?_, ?_⟩ <;> simp <;> nlinarith
    have hτ : 1 - y / 2 ∈ unitInterval := ⟨by linarith, by linarith⟩
    have he : (y : ℂ) * I = mp5 (1 - y / 2) := by rw [mp5]; congr 2; ring
    rw [quadLift_mid hmem, he, midChart_mp5 hτ]
    simp only [a2Y, hy, ↓reduceIte, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, tp5_re, tp5_im]
    constructor
    · ring
    · ring
  · have hy' : 2 < y := lt_of_not_ge hy
    have hnorm : ‖(y : ℂ) * I‖ = y := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hmem : (y : ℂ) * I ∈ ringQ := ⟨by simp, by simpa using h0, by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
    rw [quadLift_ring hmem, ringLift_re, ringLift_im]
    have hns : Complex.normSq ((y : ℂ) * I) = y ^ 2 := by rw [Complex.normSq_mul]; simp; ring
    simp only [a2Y, hy, ↓reduceIte, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, hns]
    constructor
    · simp
    · field_simp

/-! ### The converses: which page points go to the lift edges -/

theorem quadLift_mem {q : ℂ} (hq : q ∈ pageQ) : quadLift q ∈ liftQ := mapsTo_quadLift hq

theorem c1_of_quadLift {q : ℂ} (hq : q ∈ pageQ) (h : (quadLift q).im = -(1 / 2)) :
    q.im = 0 ∧ 0 ≤ q.re ∧ q.re ≤ 31 / 32 := by
  obtain ⟨w1, w2, -, -, -⟩ := quadLift_mem hq
  set X := (quadLift q).re with hX
  set x₀ : ℝ := if X ≤ 3 / 16 then 4 * X else 1 - collarXinv X with hx₀
  have hx₀0 : 0 ≤ x₀ := by
    rw [hx₀]; split_ifs with h3
    · linarith
    · unfold collarXinv; linarith
  have hx₀1 : x₀ ≤ 31 / 32 := by
    rw [hx₀]; split_ifs with h3
    · linarith
    · unfold collarXinv; linarith
  have hval : quadLift (x₀ : ℂ) = quadLift q := by
    obtain ⟨hr, hi⟩ := quadLift_c1 hx₀0 hx₀1
    apply Complex.ext
    · rw [hr, ← hX, c1X, hx₀]
      split_ifs with h3 h4 h4
      · ring
      · exfalso; apply h4; linarith
      · exfalso; unfold collarXinv at h4; linarith
      · rw [show 1 - (1 - collarXinv X) = collarXinv X by ring, collarX_collarXinv]
    · rw [hi, h]
  have hmem : (x₀ : ℂ) ∈ pageQ := by
    rw [pageQ_eq]
    by_cases h3 : x₀ ≤ 3 / 4
    · refine Or.inr ⟨by simpa using hx₀0, by simp, ?_, ?_⟩ <;> simp <;> nlinarith
    · have hn : ‖(x₀ : ℂ) - 1‖ = 1 - x₀ := by rw [ofReal_sub_one_norm, abs_of_neg (by linarith)]; ring
      exact Or.inl (Or.inr ⟨by simp, by rw [hn]; linarith, by rw [hn]; linarith⟩)
  have := injOn_quadLift hmem hq hval
  rw [← this]
  exact ⟨by simp, by simpa using hx₀0, by simpa using hx₀1⟩

theorem a1_of_quadLift {q : ℂ} (hq : q ∈ pageQ) (h : (quadLift q).im = 0) :
    q.im = 0 ∧ 33 / 32 ≤ q.re ∧ q.re ≤ 8 := by
  obtain ⟨w1, w2, -, -, w5⟩ := quadLift_mem hq
  set X := (quadLift q).re with hX
  rw [h] at w5
  have hX40 : 1 / 40 ≤ X := by nlinarith
  set x₀ : ℝ := if 3 / 16 ≤ X then 1 + collarXinv X else if 1 / 10 ≤ X then 5 / 4 + (3 / 16 - X) * (80 / 7) * (3 / 4)
    else 1 / (5 * X) with hx₀
  have hx₀a : 33 / 32 ≤ x₀ := by
    rw [hx₀]; split_ifs with h3 h4
    · unfold collarXinv; linarith
    · nlinarith
    · rw [le_div_iff₀ (by linarith)]; nlinarith
  have hx₀b : x₀ ≤ 8 := by
    rw [hx₀]; split_ifs with h3 h4
    · unfold collarXinv; linarith
    · nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  have hval_re : a1X x₀ = X := by
    by_cases h3 : 3 / 16 ≤ X
    · have hx : x₀ = 1 + collarXinv X := by rw [hx₀, ite_eq_left h3]
      have hle : x₀ ≤ 5 / 4 := by rw [hx]; unfold collarXinv; linarith
      rw [a1X, ite_eq_left hle, hx, show 1 + collarXinv X - 1 = collarXinv X by ring, collarX_collarXinv]
    · by_cases h4 : 1 / 10 ≤ X
      · have hx : x₀ = 5 / 4 + (3 / 16 - X) * (80 / 7) * (3 / 4) := by
          rw [hx₀, ite_eq_right h3, ite_eq_left h4]
        have hgt : ¬ x₀ ≤ 5 / 4 := by rw [hx]; intro hc; nlinarith
        have hle : x₀ ≤ 2 := by rw [hx]; nlinarith
        rw [a1X, ite_eq_right hgt, ite_eq_left hle, hx]; ring
      · have hx : x₀ = 1 / (5 * X) := by rw [hx₀, ite_eq_right h3, ite_eq_right h4]
        have hgt2 : 2 < x₀ := by rw [hx, lt_div_iff₀ (by linarith)]; linarith
        rw [a1X, ite_eq_right (by linarith), ite_eq_right (by linarith), hx]; field_simp
  have hval : quadLift (x₀ : ℂ) = quadLift q := by
    obtain ⟨hr, hi⟩ := quadLift_a1 hx₀a hx₀b
    apply Complex.ext
    · rw [hr, hval_re]
    · rw [hi, h]
  have hmem : (x₀ : ℂ) ∈ pageQ :=
    ⟨by simp; linarith, by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hx₀b,
      by rw [ofReal_sub_one_norm, abs_of_pos (by linarith)]; linarith⟩
  have := injOn_quadLift hmem hq hval
  rw [← this]
  exact ⟨by simp, by simpa using hx₀a, by simpa using hx₀b⟩

theorem a2_of_quadLift {q : ℂ} (hq : q ∈ pageQ) (h : (quadLift q).re = 0) : q.re = 0 := by
  obtain ⟨-, -, w3, w4, w5⟩ := quadLift_mem hq
  set Y := (quadLift q).im with hY
  rw [h] at w5
  have hY40 : Y ≤ -(1 / 40) := by nlinarith
  set y₀ : ℝ := if Y ≤ -(1 / 10) then (Y + 1 / 2) * 5 else -(1 / (5 * Y)) with hy₀
  have hy₀a : 0 ≤ y₀ := by
    rw [hy₀]; split_ifs with h3
    · linarith
    · rw [neg_nonneg, div_nonpos_iff]; left; constructor <;> linarith
  have hy₀b : y₀ ≤ 8 := by
    rw [hy₀]; split_ifs with h3
    · linarith
    · have h5 : 0 < -(5 * Y) := by linarith
      rw [show -(1 / (5 * Y)) = 1 / (-(5 * Y)) by field_simp, div_le_iff₀ h5]; linarith
  have hval : quadLift ((y₀ : ℂ) * I) = quadLift q := by
    obtain ⟨hr, hi⟩ := quadLift_a2 hy₀a hy₀b
    apply Complex.ext
    · rw [hr, h]
    · rw [hi, ← hY, a2Y, hy₀]
      split_ifs with h3 h4 h4
      · ring
      · exfalso; apply h4; linarith
      · exfalso
        have h5 : 0 < -(5 * Y) := by linarith
        rw [show -(1 / (5 * Y)) = 1 / (-(5 * Y)) by field_simp, div_le_iff₀ h5] at h4
        nlinarith
      · field_simp
  have hmem : (y₀ : ℂ) * I ∈ pageQ := by
    have hnorm : ‖(y₀ : ℂ) * I‖ = y₀ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy₀a]
    refine ⟨by simp, by simpa using hy₀a, by rw [hnorm]; exact hy₀b, ?_⟩
    apply le_norm_of_sq (by norm_num)
    simp; nlinarith
  have := injOn_quadLift hmem hq hval
  rw [← this]
  simp


/-! ### The four reflections -/

/-- The sign of a reflection. -/
def sgn (a : Bool) : ℝ := if a then -1 else 1

theorem sgn_mul_sgn (a : Bool) : sgn a * sgn a = 1 := by cases a <;> norm_num [sgn]

theorem sgn_ne {a a' : Bool} (h : a ≠ a') : sgn a' = -sgn a := by
  cases a <;> cases a' <;> simp_all [sgn]

/-- The reflections `id, conj, -conj, -id`: `a` reflects the real part, `b` the imaginary part. -/
def refl (a b : Bool) (z : ℂ) : ℂ := ((sgn a * z.re : ℝ) : ℂ) + ((sgn b * z.im : ℝ) : ℂ) * I

theorem refl_re (a b : Bool) (z : ℂ) : (refl a b z).re = sgn a * z.re := by
  rw [refl, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem refl_im (a b : Bool) (z : ℂ) : (refl a b z).im = sgn b * z.im := by
  rw [refl, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

theorem refl_refl (a b : Bool) (z : ℂ) : refl a b (refl a b z) = z := by
  apply Complex.ext
  · rw [refl_re, refl_re, ← mul_assoc, sgn_mul_sgn, one_mul]
  · rw [refl_im, refl_im, ← mul_assoc, sgn_mul_sgn, one_mul]

theorem continuous_refl (a b : Bool) : Continuous (refl a b) := by unfold refl; fun_prop

theorem refl_sq (a b : Bool) (z : ℂ) : (refl a b z).re ^ 2 + (refl a b z).im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [refl_re, refl_im, mul_pow, mul_pow, show sgn a ^ 2 = 1 by rw [sq, sgn_mul_sgn],
    show sgn b ^ 2 = 1 by rw [sq, sgn_mul_sgn], one_mul, one_mul]

theorem norm_refl (a b : Bool) (z : ℂ) : ‖refl a b z‖ = ‖z‖ := by
  have h1 := nsq (refl a b z)
  have h2 := nsq z
  rw [refl_sq] at h1
  have := (pow_left_inj₀ (norm_nonneg (refl a b z)) (norm_nonneg z) two_ne_zero).mp (h1.trans h2.symm)
  exact this

/-! ### The floor page and its quadrants -/

/-- The floor page (equal to `refPants`). -/
def floorPage : Set ℂ := {q | ‖q‖ ≤ 8 ∧ 1 / 32 ≤ ‖q - 1‖ ∧ 1 / 32 ≤ ‖q + 1‖}

/-- The quadrant `(a, b)` of the floor page. -/
def floorQ (a b : Bool) : Set ℂ := {q | q ∈ floorPage ∧ 0 ≤ sgn a * q.re ∧ 0 ≤ sgn b * q.im}

/-- The lift rectangle of the floor page. -/
def Lpage : Set ℂ := {w | |w.re| ≤ 1 / 4 ∧ |w.im| ≤ 1 / 2 ∧ 1 / 1600 ≤ w.re ^ 2 + w.im ^ 2}

theorem nsq_add_one (q : ℂ) : ‖q + 1‖ ^ 2 = (q.re + 1) ^ 2 + q.im ^ 2 := by rw [nsq]; simp

theorem sgn_sq (a : Bool) : sgn a ^ 2 = 1 := by rw [sq, sgn_mul_sgn]

theorem sgn_cases (a : Bool) : sgn a = 1 ∨ sgn a = -1 := by cases a <;> simp [sgn]

theorem refl_mem_pageQ {a b : Bool} {q : ℂ} (hq : q ∈ floorQ a b) : refl a b q ∈ pageQ := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hq
  refine ⟨by rw [refl_re]; exact h4, by rw [refl_im]; exact h5, by rw [norm_refl]; exact h1, ?_⟩
  apply le_norm_of_sq (by norm_num)
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, refl_re, refl_im]
  have e1 := nsq_sub_one q
  have e2 := nsq_add_one q
  have hb : (sgn b * q.im) ^ 2 = q.im ^ 2 := by rw [mul_pow, sgn_sq, one_mul]
  rcases sgn_cases a with ha | ha <;> rw [ha] <;> rw [hb] <;> nlinarith [norm_nonneg (q - 1), norm_nonneg (q + 1)]

theorem refl_mem_floorQ {a b : Bool} {p : ℂ} (hp : p ∈ pageQ) : refl a b p ∈ floorQ a b := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have e1 := nsq_sub_one p
  have hb : (sgn b * p.im) ^ 2 = p.im ^ 2 := by rw [mul_pow, sgn_sq, one_mul]
  refine ⟨⟨by rw [norm_refl]; exact h3, ?_, ?_⟩, ?_, ?_⟩
  · apply le_norm_of_sq (by norm_num)
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, refl_re, refl_im, hb]
    rcases sgn_cases a with ha | ha <;> rw [ha] <;> nlinarith [norm_nonneg (p - 1)]
  · apply le_norm_of_sq (by norm_num)
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero, refl_re, refl_im, hb]
    rcases sgn_cases a with ha | ha <;> rw [ha] <;> nlinarith [norm_nonneg (p - 1)]
  · rw [refl_re, ← mul_assoc, sgn_mul_sgn, one_mul]; exact h1
  · rw [refl_im, ← mul_assoc, sgn_mul_sgn, one_mul]; exact h2

theorem refl_mem_Lpage {a b : Bool} {w : ℂ} (hw : w ∈ liftQ) : refl a b w ∈ Lpage := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  refine ⟨?_, ?_, by rw [refl_sq]; exact h5⟩
  · rw [refl_re, abs_mul, show |sgn a| = 1 by rcases sgn_cases a with h | h <;> rw [h] <;> norm_num, one_mul,
      abs_of_nonneg h1]; exact h2
  · rw [refl_im, abs_mul, show |sgn b| = 1 by rcases sgn_cases b with h | h <;> rw [h] <;> norm_num, one_mul,
      abs_of_nonpos h4]; linarith

/-! ### The floor chart -/

/-- The reflection type of a page point: `true` where the real (resp. imaginary) part is negative. -/
def qa (q : ℂ) : Bool := decide (q.re < 0)
def qb (q : ℂ) : Bool := decide (q.im < 0)

theorem mem_floorQ_self {q : ℂ} (hq : q ∈ floorPage) : q ∈ floorQ (qa q) (qb q) := by
  refine ⟨hq, ?_, ?_⟩
  · unfold qa sgn
    by_cases h : q.re < 0
    · simp only [h, decide_true, ↓reduceIte]; linarith
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith
  · unfold qb sgn
    by_cases h : q.im < 0
    · simp only [h, decide_true, ↓reduceIte]; linarith
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith

/-- The global floor lift. -/
def floorLift (q : ℂ) : ℂ := refl (qa q) (qb q) (quadLift (refl (qa q) (qb q) q))

/-- **The floor chart** of the page. -/
def floorChart (q : ℂ) : Tor := π (floorLift q)

theorem coe_half : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) := by
  have h : (((-(1 / 2) + 1 : ℝ)) : AddCircle (1 : ℝ)) = ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_add_period]
  rw [← h]; norm_num

theorem π_refl_eq {a b a' b' : Bool} {w : ℂ} (hre : a ≠ a' → w.re = 0)
    (him : b ≠ b' → w.im = 0 ∨ w.im = -(1 / 2)) : π (refl a b w) = π (refl a' b' w) := by
  unfold π
  refine Prod.ext ?_ ?_
  · change (((refl a b w).re : ℝ) : AddCircle (1 : ℝ)) = (((refl a' b' w).re : ℝ) : AddCircle (1 : ℝ))
    rw [refl_re, refl_re]
    by_cases h : a = a'
    · rw [h]
    · rw [hre h, mul_zero, mul_zero]
  · change (((refl a b w).im : ℝ) : AddCircle (1 : ℝ)) = (((refl a' b' w).im : ℝ) : AddCircle (1 : ℝ))
    rw [refl_im, refl_im]
    by_cases h : b = b'
    · rw [h]
    · rw [sgn_ne h]
      rcases him h with h0 | h0
      · rw [h0, mul_zero, mul_zero]
      · rw [h0]
        rcases sgn_cases b with hb | hb <;> rw [hb] <;> norm_num
        · exact coe_half.symm
        · exact coe_half

theorem quadLift_real {p : ℂ} (hp : p ∈ pageQ) (h0 : p.im = 0) :
    (quadLift p).im = 0 ∨ (quadLift p).im = -(1 / 2) := by
  have hpe : p = ((p.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
  have hn := hp.2.2.2
  rw [hpe, ofReal_sub_one_norm] at hn
  have hre := hp.1
  have hle : p.re ≤ 8 := by have := Complex.re_le_norm p; linarith [hp.2.2.1]
  rcases le_or_gt p.re 1 with h1 | h1
  · rw [abs_of_nonpos (by linarith)] at hn
    right; rw [hpe]; exact (quadLift_c1 hre (by linarith)).2
  · rw [abs_of_pos (by linarith)] at hn
    left; rw [hpe]; exact (quadLift_a1 (by linarith) hle).2

theorem quadLift_imag {p : ℂ} (hp : p ∈ pageQ) (h0 : p.re = 0) : (quadLift p).re = 0 := by
  have hpe : p = ((p.im : ℝ) : ℂ) * I := Complex.ext (by simp [h0]) (by simp)
  have hle : p.im ≤ 8 := by have := Complex.im_le_norm p; linarith [hp.2.2.1]
  rw [hpe]; exact (quadLift_a2 hp.2.1 hle).1

theorem floorChart_eq {a b : Bool} {q : ℂ} (hq : q ∈ floorQ a b) :
    floorChart q = π (refl a b (quadLift (refl a b q))) := by
  have hq' := mem_floorQ_self hq.1
  have hre : qa q ≠ a → q.re = 0 := by
    intro h
    have h1 := hq.2.1
    have h2 := hq'.2.1
    rw [sgn_ne (Ne.symm h)] at h2
    rcases sgn_cases a with h3 | h3 <;> rw [h3] at h1 h2 <;> linarith
  have him : qb q ≠ b → q.im = 0 := by
    intro h
    have h1 := hq.2.2
    have h2 := hq'.2.2
    rw [sgn_ne (Ne.symm h)] at h2
    rcases sgn_cases b with h3 | h3 <;> rw [h3] at h1 h2 <;> linarith
  have hp : refl (qa q) (qb q) q = refl a b q := by
    apply Complex.ext
    · rw [refl_re, refl_re]
      by_cases h : qa q = a
      · rw [h]
      · rw [hre h, mul_zero, mul_zero]
    · rw [refl_im, refl_im]
      by_cases h : qb q = b
      · rw [h]
      · rw [him h, mul_zero, mul_zero]
  have hpm := refl_mem_pageQ hq
  unfold floorChart floorLift
  rw [hp]
  apply π_refl_eq
  · intro h
    apply quadLift_imag hpm
    rw [refl_re, hre h, mul_zero]
  · intro h
    apply quadLift_real hpm
    rw [refl_im, him h, mul_zero]

theorem isClosed_floorPage : IsClosed floorPage := by
  unfold floorPage
  simp only [Set.ofPred_and]
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))

theorem isClosed_floorQ (a b : Bool) : IsClosed (floorQ a b) := by
  unfold floorQ
  simp only [Set.ofPred_and]
  exact isClosed_floorPage.inter ((isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le continuous_const (by fun_prop)))

theorem floorPage_eq : floorPage = floorQ false false ∪ floorQ false true ∪ floorQ true false ∪ floorQ true true := by
  ext q
  constructor
  · intro hq
    have h := mem_floorQ_self hq
    cases hqa : qa q <;> cases hqb : qb q <;> rw [hqa, hqb] at h <;> simp [h]
  · rintro (((h | h) | h) | h) <;> exact h.1

theorem continuousOn_floorChart_quad (a b : Bool) : ContinuousOn floorChart (floorQ a b) := by
  have h : ContinuousOn (fun q => π (refl a b (quadLift (refl a b q)))) (floorQ a b) :=
    continuous_π.comp_continuousOn ((continuous_refl a b).comp_continuousOn
      (continuousOn_quadLift.comp (continuous_refl a b).continuousOn (fun q hq => refl_mem_pageQ hq)))
  exact h.congr (fun q hq => floorChart_eq hq)

/-- **The floor chart is continuous on the floor page.** -/
theorem continuousOn_floorChart : ContinuousOn floorChart floorPage := by
  rw [floorPage_eq]
  exact (((continuousOn_floorChart_quad false false).union_of_isClosed (continuousOn_floorChart_quad false true)
    (isClosed_floorQ _ _) (isClosed_floorQ _ _)).union_of_isClosed (continuousOn_floorChart_quad true false)
    ((isClosed_floorQ _ _).union (isClosed_floorQ _ _)) (isClosed_floorQ _ _)).union_of_isClosed
    (continuousOn_floorChart_quad true true)
    (((isClosed_floorQ _ _).union (isClosed_floorQ _ _)).union (isClosed_floorQ _ _)) (isClosed_floorQ _ _)

/-! ### Injectivity -/

theorem int_eq_zero_of_abs_lt {m : ℤ} (h : |(m : ℝ)| < 1) : m = 0 := by
  have : |m| < 1 := by exact_mod_cast h
  have := abs_lt.mp this
  omega

theorem floor_inj_core {a b a' b' : Bool} {p p' : ℂ} (hp : p ∈ pageQ) (hp' : p' ∈ pageQ)
    (h : π (refl a b (quadLift p)) = π (refl a' b' (quadLift p'))) : refl a b p = refl a' b' p' := by
  obtain ⟨u1, u2, u3, u4, -⟩ := quadLift_mem hp
  obtain ⟨v1, v2, v3, v4, -⟩ := quadLift_mem hp'
  obtain ⟨m, n, hmn⟩ := π_eq_π_iff.mp h
  have hre := congrArg Complex.re hmn
  have him := congrArg Complex.im hmn
  simp only [refl_re, refl_im, Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add,
    add_zero] at hre him
  have hm : m = 0 := by
    apply int_eq_zero_of_abs_lt
    rw [abs_lt]
    rcases sgn_cases a with ha | ha <;> rcases sgn_cases a' with ha' | ha' <;> rw [ha, ha'] at hre <;>
      constructor <;> linarith
  rw [hm] at hre
  push_cast at hre
  have hX : (quadLift p).re = (quadLift p').re := by
    rcases sgn_cases a with ha | ha <;> rcases sgn_cases a' with ha' | ha' <;> rw [ha, ha'] at hre <;> linarith
  have hn3 : -1 ≤ n ∧ n ≤ 1 := by
    have : |(n : ℝ)| ≤ 1 := by
      rw [abs_le]
      rcases sgn_cases b with hb | hb <;> rcases sgn_cases b' with hb' | hb' <;> rw [hb, hb'] at him <;>
        constructor <;> linarith
    have : |n| ≤ 1 := by exact_mod_cast this
    exact abs_le.mp this
  have hY : (quadLift p).im = (quadLift p').im := by
    rcases (by omega : n = -1 ∨ n = 0 ∨ n = 1) with hn | hn | hn <;> rw [hn] at him <;> push_cast at him <;>
      rcases sgn_cases b with hb | hb <;> rcases sgn_cases b' with hb' | hb' <;> rw [hb, hb'] at him <;> linarith
  have hpp : p = p' := injOn_quadLift hp hp' (Complex.ext hX hY)
  subst hpp
  apply Complex.ext
  · rw [refl_re, refl_re]
    by_cases ha : a = a'
    · rw [ha]
    · have h0 : (quadLift p).re = 0 := by
        rw [sgn_ne ha] at hre
        rcases sgn_cases a with h1 | h1 <;> rw [h1] at hre <;> linarith
      rw [a2_of_quadLift hp h0, mul_zero, mul_zero]
  · rw [refl_im, refl_im]
    by_cases hb : b = b'
    · rw [hb]
    · have h0 : (quadLift p).im = 0 ∨ (quadLift p).im = -(1 / 2) := by
        rw [sgn_ne hb] at him
        rcases (by omega : n = -1 ∨ n = 0 ∨ n = 1) with hn | hn | hn <;> rw [hn] at him <;> push_cast at him <;>
          rcases sgn_cases b with h1 | h1 <;> rw [h1] at him <;>
          first | (left; linarith) | (right; linarith)
      have hp0 : p.im = 0 := by
        rcases h0 with h0 | h0
        · exact (a1_of_quadLift hp h0).1
        · exact (c1_of_quadLift hp h0).1
      rw [hp0, mul_zero, mul_zero]

/-- **The floor chart is injective on the floor page.** -/
theorem injOn_floorChart : InjOn floorChart floorPage := by
  intro q hq q' hq' h
  have hp := refl_mem_pageQ (mem_floorQ_self hq)
  have hp' := refl_mem_pageQ (mem_floorQ_self hq')
  have := floor_inj_core hp hp' h
  rw [refl_refl, refl_refl] at this
  exact this

/-! ### The image -/

theorem image_floorChart : floorChart '' floorPage = π '' Lpage := by
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨floorLift q, refl_mem_Lpage (quadLift_mem (refl_mem_pageQ (mem_floorQ_self hq))), rfl⟩
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    set a : Bool := decide (z.re < 0)
    set b : Bool := decide (0 < z.im)
    have hwL : refl a b z ∈ liftQ := by
      have ha : 0 ≤ sgn a * z.re := by
        unfold sgn; by_cases h : z.re < 0
        · simp only [a, h, decide_true, ↓reduceIte]; linarith
        · simp only [a, h, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith
      have hb : sgn b * z.im ≤ 0 := by
        unfold sgn; by_cases h : 0 < z.im
        · simp only [b, h, decide_true, ↓reduceIte]; linarith
        · simp only [b, h, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith
      have hza := abs_le.mp h1
      have hzb := abs_le.mp h2
      refine ⟨by rw [refl_re]; exact ha, ?_, ?_, by rw [refl_im]; exact hb, by rw [refl_sq]; exact h3⟩
      · rw [refl_re]; rcases sgn_cases a with h | h <;> rw [h] <;> linarith
      · rw [refl_im]; rcases sgn_cases b with h | h <;> rw [h] <;> linarith
    obtain ⟨p, hp, hpw⟩ := surjOn_quadLift hwL
    refine ⟨refl a b p, (refl_mem_floorQ hp).1, ?_⟩
    rw [floorChart_eq (refl_mem_floorQ hp), refl_refl, hpw, refl_refl]

end Poincare4D.ActualBoundaryPsi.TorusCore
