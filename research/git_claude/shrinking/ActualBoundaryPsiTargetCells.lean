import ActualBoundaryPsiAnnulusCells

/-!
# E2.7h: the torus side of the outside region as two Jordan cells

Same task (CL-ACTUAL-BOUNDARY-PSI), source chart `A'` (unsheared torus coordinates). The outside page region corresponds
to the lift region `Q \ ball c₀ (1/40)`:
* `Q = [-1/4, 1/4] × [1/2, 1]`;
* the corner disk is centred at `c₀ = (0, 3/4)`.

The boundary of `Q` carries the markings:
* top `Y = 1`: port `+1`;
* bottom `Y = 1/2`: port `-1`;
* sides `X = ±1/4`: kept strip edges.

The two cuts are the images of the library cuts `[5/4, 3]` and `[-3, -5/4]`:
* `K1`: straight, from the port point `T = (1/8, 1)` to the rightmost corner point `R = (1/40, 3/4)`;
* `K2`: bent, from `B = (1/8, 1/2)` through `V = (-1/8, 5/8)` to the leftmost corner point `L = (-1/40, 3/4)`.

Every piece is a coordinate set in `ℂ` (`range_*` lemmas), so every meet is linear arithmetic, or one quadratic estimate
for the circle.

**`target_cells`**, from the generic `annulus_cells` (two DG crosscut steps):
* `rep '' (Q \ ball c₀ (1/40))` is the union of the two closed Jordan cells, bounded by `Lu` and `Ld`;
* the cells meet exactly in `K1 ∪ K2`.

Not claimed: any map onto the source cells, the pasting, `Λ_n`, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.OutsideCells.Target

open Set Metric Topology Complex
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge

local notation "rp" => GeneratorOutsideCutQuad.repr

/-! ### Segments -/

/-- The straight segment from `p` to `q`. -/
def cseg (p q : ℂ) : C(unitInterval, ℂ) := ⟨fun t => p + ((t : ℝ) : ℂ) * (q - p), by fun_prop⟩

@[simp] theorem cseg_re (p q : ℂ) (t : unitInterval) : (cseg p q t).re = p.re + t * (q.re - p.re) := by
  simp [cseg]

@[simp] theorem cseg_im (p q : ℂ) (t : unitInterval) : (cseg p q t).im = p.im + t * (q.im - p.im) := by
  simp [cseg]

theorem cseg_zero (p q : ℂ) : cseg p q 0 = p := by simp [cseg]
theorem cseg_one (p q : ℂ) : cseg p q 1 = q := by simp [cseg]

theorem cseg_injective {p q : ℂ} (h : p ≠ q) : Function.Injective (cseg p q) := by
  intro t u htu
  have hne : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h1 : ((t : ℝ) : ℂ) * (q - p) = ((u : ℝ) : ℂ) * (q - p) := add_left_cancel htu
  exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ hne h1))

/-! ### The points -/

def c0 : ℂ := ⟨0, 3 / 4⟩
def pR : ℂ := ⟨1 / 40, 3 / 4⟩
def pL : ℂ := ⟨-1 / 40, 3 / 4⟩
def pT : ℂ := ⟨1 / 8, 1⟩
def pB : ℂ := ⟨1 / 8, 1 / 2⟩
def pV : ℂ := ⟨-1 / 8, 5 / 8⟩
def cTR : ℂ := ⟨1 / 4, 1⟩
def cBR : ℂ := ⟨1 / 4, 1 / 2⟩
def cTL : ℂ := ⟨-1 / 4, 1⟩
def cBL : ℂ := ⟨-1 / 4, 1 / 2⟩

/-! ### The pieces, as parametrized curves and as coordinate sets -/

def gTR : C(unitInterval, ℂ) := cseg pT cTR
def gRS : C(unitInterval, ℂ) := cseg cTR cBR
def gBR : C(unitInterval, ℂ) := cseg cBR pB
def gTL : C(unitInterval, ℂ) := cseg pT cTL
def gLS : C(unitInterval, ℂ) := cseg cTL cBL
def gBL : C(unitInterval, ℂ) := cseg cBL pB
def gK1 : C(unitInterval, ℂ) := cseg pR pT
def gK2a : C(unitInterval, ℂ) := cseg pB pV
def gK2b : C(unitInterval, ℂ) := cseg pV pL
/-- The lower semicircle, from `R` through the bottom to `L`. -/
def gIu : C(unitInterval, ℂ) := circSeg c0 (1 / 40) 0 (-Real.pi)
/-- The upper semicircle, from `R` through the top to `L`. -/
def gId : C(unitInterval, ℂ) := circSeg c0 (1 / 40) 0 Real.pi

def hTR : Set ℂ := {z | z.im = 1 ∧ 1 / 8 ≤ z.re ∧ z.re ≤ 1 / 4}
def hRS : Set ℂ := {z | z.re = 1 / 4 ∧ 1 / 2 ≤ z.im ∧ z.im ≤ 1}
def hBR : Set ℂ := {z | z.im = 1 / 2 ∧ 1 / 8 ≤ z.re ∧ z.re ≤ 1 / 4}
def hTL : Set ℂ := {z | z.im = 1 ∧ -1 / 4 ≤ z.re ∧ z.re ≤ 1 / 8}
def hLS : Set ℂ := {z | z.re = -1 / 4 ∧ 1 / 2 ≤ z.im ∧ z.im ≤ 1}
def hBL : Set ℂ := {z | z.im = 1 / 2 ∧ -1 / 4 ≤ z.re ∧ z.re ≤ 1 / 8}
def hK1 : Set ℂ := {z | 3 / 4 ≤ z.im ∧ z.im ≤ 1 ∧ 5 * z.re = 1 / 8 + 2 * (z.im - 3 / 4)}
def hK2a : Set ℂ := {z | 1 / 2 ≤ z.im ∧ z.im ≤ 5 / 8 ∧ z.re = 1 / 8 - 2 * (z.im - 1 / 2)}
def hK2b : Set ℂ := {z | 5 / 8 ≤ z.im ∧ z.im ≤ 3 / 4 ∧ 5 * z.re = -5 / 8 + 4 * (z.im - 5 / 8)}
def hIu : Set ℂ := {z | ‖z - c0‖ = 1 / 40 ∧ z.im ≤ 3 / 4}
def hId : Set ℂ := {z | ‖z - c0‖ = 1 / 40 ∧ 3 / 4 ≤ z.im}

/-- The unit-interval point `x`. -/
def uI (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : unitInterval := ⟨x, h0, h1⟩

theorem range_gTR : range gTR = hTR := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [gTR, hTR, mem_ofPred_eq, cseg_re, cseg_im, pT, cTR]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨uI (8 * (z.re - 1 / 8)) (by linarith) (by linarith), Complex.ext ?_ ?_⟩
    · simp only [gTR, cseg_re, pT, cTR, uI]; ring
    · simp only [gTR, cseg_im, pT, cTR, uI]; linarith

theorem range_gRS : range gRS = hRS := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [gRS, hRS, mem_ofPred_eq, cseg_re, cseg_im, cTR, cBR]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨uI (2 * (1 - z.im)) (by linarith) (by linarith), Complex.ext ?_ ?_⟩
    · simp only [gRS, cseg_re, cTR, cBR, uI]; linarith
    · simp only [gRS, cseg_im, cTR, cBR, uI]; ring

theorem range_gBR : range gBR = hBR := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [gBR, hBR, mem_ofPred_eq, cseg_re, cseg_im, cBR, pB]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨uI (8 * (1 / 4 - z.re)) (by linarith) (by linarith), Complex.ext ?_ ?_⟩
    · simp only [gBR, cseg_re, cBR, pB, uI]; ring
    · simp only [gBR, cseg_im, cBR, pB, uI]; linarith

theorem range_gTL : range gTL = hTL := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [gTL, hTL, mem_ofPred_eq, cseg_re, cseg_im, pT, cTL]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨uI ((1 / 8 - z.re) * (8 / 3)) (by nlinarith) (by nlinarith), Complex.ext ?_ ?_⟩
    · simp only [gTL, cseg_re, pT, cTL, uI]; ring
    · simp only [gTL, cseg_im, pT, cTL, uI]; linarith

theorem range_gLS : range gLS = hLS := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [gLS, hLS, mem_ofPred_eq, cseg_re, cseg_im, cTL, cBL]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨uI (2 * (1 - z.im)) (by linarith) (by linarith), Complex.ext ?_ ?_⟩
    · simp only [gLS, cseg_re, cTL, cBL, uI]; linarith
    · simp only [gLS, cseg_im, cTL, cBL, uI]; ring

theorem range_gBL : range gBL = hBL := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [gBL, hBL, mem_ofPred_eq, cseg_re, cseg_im, cBL, pB]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨uI ((z.re + 1 / 4) * (8 / 3)) (by nlinarith) (by nlinarith), Complex.ext ?_ ?_⟩
    · simp only [gBL, cseg_re, cBL, pB, uI]; ring
    · simp only [gBL, cseg_im, cBL, pB, uI]; linarith

theorem range_gK1 : range gK1 = hK1 := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [gK1, hK1, mem_ofPred_eq, cseg_re, cseg_im, pR, pT]
    refine ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨uI (4 * (z.im - 3 / 4)) (by linarith) (by linarith), Complex.ext ?_ ?_⟩
    · simp only [gK1, cseg_re, pR, pT, uI]; linarith
    · simp only [gK1, cseg_im, pR, pT, uI]; ring

theorem range_gK2a : range gK2a = hK2a := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [gK2a, hK2a, mem_ofPred_eq, cseg_re, cseg_im, pB, pV]
    refine ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨uI (8 * (z.im - 1 / 2)) (by linarith) (by linarith), Complex.ext ?_ ?_⟩
    · simp only [gK2a, cseg_re, pB, pV, uI]; linarith
    · simp only [gK2a, cseg_im, pB, pV, uI]; ring

theorem range_gK2b : range gK2b = hK2b := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [gK2b, hK2b, mem_ofPred_eq, cseg_re, cseg_im, pV, pL]
    refine ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨uI (8 * (z.im - 5 / 8)) (by linarith) (by linarith), Complex.ext ?_ ?_⟩
    · simp only [gK2b, cseg_re, pV, pL, uI]; linarith
    · simp only [gK2b, cseg_im, pV, pL, uI]; ring

/-! ### The circle -/

theorem normSq_sub_c0 (z : ℂ) : ‖z - c0‖ ^ 2 = z.re ^ 2 + (z.im - 3 / 4) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, c0]
  ring

theorem circle_pt_re (θ : ℝ) : (c0 + ((1 / 40 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ / 40 := by
  rw [add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [c0]; ring

theorem circle_pt_im (θ : ℝ) :
    (c0 + ((1 / 40 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = 3 / 4 + Real.sin θ / 40 := by
  rw [add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  simp only [c0]; ring

theorem norm_circle_pt (θ : ℝ) : ‖c0 + ((1 / 40 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - c0‖ = 1 / 40 := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]

/-- A circle point is `c₀ + e^{iθ}/40` with `θ ∈ (-π, π]`. -/
theorem circle_param {z : ℂ} (hz : ‖z - c0‖ = 1 / 40) :
    z = c0 + ((1 / 40 : ℝ) : ℂ) * Complex.exp (((Complex.arg (z - c0) : ℝ) : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (z - c0)
  rw [hz] at h
  rw [show ((1 / 40 : ℝ) : ℂ) = ((1 / 40 : ℝ) : ℂ) by rfl]
  push_cast at h ⊢
  linear_combination -h

theorem range_gIu : range gIu = hIu := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have ht0 := t.2.1; have ht1 := t.2.2
    refine ⟨?_, ?_⟩
    · show ‖c0 + ((1 / 40 : ℝ) : ℂ) * _ - c0‖ = _
      exact norm_circle_pt _
    · show (c0 + ((1 / 40 : ℝ) : ℂ) * _).im ≤ _
      rw [circle_pt_im]
      have : Real.sin (0 + (t : ℝ) * (-Real.pi - 0)) ≤ 0 := by
        rw [show (0 : ℝ) + (t : ℝ) * (-Real.pi - 0) = -((t : ℝ) * Real.pi) by ring, Real.sin_neg]
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
      linarith
  · rintro ⟨h1, h2⟩
    have hp := circle_param h1
    have hαle := Complex.arg_le_pi (z - c0)
    have hαgt := Complex.neg_pi_lt_arg (z - c0)
    have him : Real.sin (Complex.arg (z - c0)) ≤ 0 := by
      have := congrArg Complex.im hp
      rw [circle_pt_im] at this
      linarith
    -- the angle is in `[-π, 0]`, or it is `π`
    by_cases hpi : Complex.arg (z - c0) = Real.pi
    · refine ⟨1, Eq.trans ?_ hp.symm⟩
      rw [hpi]
      show c0 + ((1 / 40 : ℝ) : ℂ) * Complex.exp ((((0 : ℝ) + ((1 : unitInterval) : ℝ) * (-Real.pi - 0) : ℝ) : ℂ) * Complex.I) = _
      congr 2
      exact (exp_I_eq_iff _ _).mpr ⟨-1, by simp; ring⟩
    · have hαle0 : Complex.arg (z - c0) ≤ 0 := by
        by_contra hpos
        have hpos' := not_le.mp hpos
        have := Real.sin_pos_of_pos_of_lt_pi hpos' (lt_of_le_of_ne hαle hpi)
        linarith
      refine ⟨uI (-Complex.arg (z - c0) / Real.pi)
        (by rw [neg_div]; exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hαle0 Real.pi_pos.le))
        (by rw [div_le_one Real.pi_pos]; linarith), Eq.trans ?_ hp.symm⟩
      have harg : (0 : ℝ) + (-Complex.arg (z - c0) / Real.pi) * (-Real.pi - 0) = Complex.arg (z - c0) := by
        field_simp; ring
      show c0 + ((1 / 40 : ℝ) : ℂ) * Complex.exp ((((0 : ℝ) + (-Complex.arg (z - c0) / Real.pi) * (-Real.pi - 0) : ℝ) : ℂ) * Complex.I) = _
      rw [harg]

theorem range_gId : range gId = hId := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have ht0 := t.2.1; have ht1 := t.2.2
    refine ⟨?_, ?_⟩
    · show ‖c0 + ((1 / 40 : ℝ) : ℂ) * _ - c0‖ = _
      exact norm_circle_pt _
    · show _ ≤ (c0 + ((1 / 40 : ℝ) : ℂ) * _).im
      rw [circle_pt_im]
      have : 0 ≤ Real.sin (0 + (t : ℝ) * (Real.pi - 0)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      linarith
  · rintro ⟨h1, h2⟩
    have hp := circle_param h1
    have hαle := Complex.arg_le_pi (z - c0)
    have hαgt := Complex.neg_pi_lt_arg (z - c0)
    have him : 0 ≤ Real.sin (Complex.arg (z - c0)) := by
      have := congrArg Complex.im hp
      rw [circle_pt_im] at this
      linarith
    have hα0 : 0 ≤ Complex.arg (z - c0) := by
      by_contra hneg
      have hneg' := not_le.mp hneg
      have := Real.sin_neg_of_neg_of_neg_pi_lt hneg' hαgt
      linarith
    refine ⟨uI (Complex.arg (z - c0) / Real.pi) (div_nonneg hα0 Real.pi_pos.le)
      (by rw [div_le_one Real.pi_pos]; linarith), Eq.trans ?_ hp.symm⟩
    have harg : (0 : ℝ) + (Complex.arg (z - c0) / Real.pi) * (Real.pi - 0) = Complex.arg (z - c0) := by
      field_simp; ring
    show c0 + ((1 / 40 : ℝ) : ℂ) * Complex.exp ((((0 : ℝ) + (Complex.arg (z - c0) / Real.pi) * (Real.pi - 0) : ℝ) : ℂ) * Complex.I) = _
    rw [harg]


/-! ### Circle facts and the end points -/

theorem circ_eq {w : ℂ} (h : ‖w - c0‖ = 1 / 40) : w.re ^ 2 + (w.im - 3 / 4) ^ 2 = 1 / 1600 := by
  rw [← normSq_sub_c0, h]; norm_num

theorem circ_re_le {w : ℂ} (h : ‖w - c0‖ = 1 / 40) : -1 / 40 ≤ w.re ∧ w.re ≤ 1 / 40 := by
  have h1 := circ_eq h
  constructor <;> nlinarith [sq_nonneg (w.im - 3 / 4), sq_nonneg (w.re + 1 / 40), sq_nonneg (w.re - 1 / 40)]

theorem circ_im_le {w : ℂ} (h : ‖w - c0‖ = 1 / 40) : 3 / 4 - 1 / 40 ≤ w.im ∧ w.im ≤ 3 / 4 + 1 / 40 := by
  have h1 := circ_eq h
  constructor <;> nlinarith [sq_nonneg w.re, sq_nonneg (w.im - 3 / 4 + 1 / 40), sq_nonneg (w.im - 3 / 4 - 1 / 40)]

theorem circle_pt_eq (θ : ℝ) : c0 + ((1 / 40 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
    ⟨Real.cos θ / 40, 3 / 4 + Real.sin θ / 40⟩ :=
  Complex.ext (circle_pt_re θ) (circle_pt_im θ)

theorem gIu_zero : gIu 0 = pR := by
  rw [gIu, circSeg_zero, circle_pt_eq]; simp [pR]
theorem gIu_one : gIu 1 = pL := by
  rw [gIu, circSeg_one, circle_pt_eq]; simp [pL]
theorem gId_zero : gId 0 = pR := by
  rw [gId, circSeg_zero, circle_pt_eq]; simp [pR]
theorem gId_one : gId 1 = pL := by
  rw [gId, circSeg_one, circle_pt_eq]; simp [pL]

/-! ### Into the Schoenflies plane -/

theorem range_toE' (g : C(unitInterval, ℂ)) : range (toE g) = rp '' range g := by
  ext z; constructor
  · rintro ⟨t, rfl⟩; exact ⟨g t, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩

theorem arc_of {g : C(unitInterval, ℂ)} {S : Set ℂ} (hg : Function.Injective g) (hS : range g = S) {p q : ℂ}
    (hp : g 0 = p) (hq : g 1 = q) : Schoenflies.IsArcBetween (rp '' S) (rp p) (rp q) := by
  have h := isArc_toE hg
  rwa [range_toE', hS, hp, hq] at h

theorem rp_inj {a b : ℂ} (h : rp a = rp b) : a = b := GeneratorOutsideCutQuad.repr.injective h

theorem img_meet {A B : Set ℂ} {q : ℂ} (h : ∀ w ∈ A, w ∈ B → w = q) :
    ∀ z ∈ rp '' A, z ∈ rp '' B → z = rp q := by
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  rw [rp_inj he] at hw'
  rw [h w hw hw']

theorem img_meet2 {A B : Set ℂ} {p q : ℂ} (h : ∀ w ∈ A, w ∈ B → w = p ∨ w = q) :
    ∀ z ∈ rp '' A, z ∈ rp '' B → z = rp p ∨ z = rp q := by
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  rw [rp_inj he] at hw'
  rcases h w hw hw' with h' | h'
  · exact Or.inl (by rw [h'])
  · exact Or.inr (by rw [h'])

theorem img_disj {A B : Set ℂ} (h : ∀ w ∈ A, w ∉ B) : ∀ z ∈ rp '' A, z ∉ rp '' B := by
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  rw [rp_inj he] at hw'
  exact h w hw hw'

/-! ### The meets, in coordinates -/

section meets

theorem m_TR_RS : ∀ w ∈ hTR, w ∈ hRS → w = cTR := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; exact Complex.ext h4 h1
theorem n_TR_BR : ∀ w ∈ hTR, w ∉ hBR := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; linarith
theorem m_RS_BR : ∀ w ∈ hRS, w ∈ hBR → w = cBR := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; exact Complex.ext h1 h4
theorem m_TL_LS : ∀ w ∈ hTL, w ∈ hLS → w = cTL := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; exact Complex.ext h4 h1
theorem n_TL_BL : ∀ w ∈ hTL, w ∉ hBL := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; linarith
theorem m_LS_BL : ∀ w ∈ hLS, w ∈ hBL → w = cBL := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; exact Complex.ext h1 h4
theorem m_TR_TL : ∀ w ∈ hTR, w ∈ hTL → w = pT := by
  rintro w ⟨h1, h2, -⟩ ⟨-, -, h6⟩; exact Complex.ext (by show w.re = 1 / 8; linarith) h1
theorem n_TR_LS : ∀ w ∈ hTR, w ∉ hLS := by
  rintro w ⟨-, h2, -⟩ ⟨h4, -, -⟩; linarith
theorem n_TR_BL : ∀ w ∈ hTR, w ∉ hBL := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; linarith
theorem n_RS_TL : ∀ w ∈ hRS, w ∉ hTL := by
  rintro w ⟨h1, -, -⟩ ⟨-, -, h6⟩; linarith
theorem n_RS_LS : ∀ w ∈ hRS, w ∉ hLS := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; linarith
theorem n_RS_BL : ∀ w ∈ hRS, w ∉ hBL := by
  rintro w ⟨h1, -, -⟩ ⟨-, -, h6⟩; linarith
theorem n_BR_TL : ∀ w ∈ hBR, w ∉ hTL := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; linarith
theorem n_BR_LS : ∀ w ∈ hBR, w ∉ hLS := by
  rintro w ⟨-, h2, -⟩ ⟨h4, -, -⟩; linarith
theorem m_BR_BL : ∀ w ∈ hBR, w ∈ hBL → w = pB := by
  rintro w ⟨h1, h2, -⟩ ⟨-, -, h6⟩; exact Complex.ext (by show w.re = 1 / 8; linarith) h1
theorem m_K1_Iu : ∀ w ∈ hK1, w ∈ hIu → w = pR := by
  rintro w ⟨h1, -, h3⟩ ⟨-, h5⟩
  have him : w.im = 3 / 4 := le_antisymm h5 h1
  exact Complex.ext (by show w.re = 1 / 40; rw [him] at h3; linarith) him
theorem n_K1_K2a : ∀ w ∈ hK1, w ∉ hK2a := by
  rintro w ⟨h1, -, -⟩ ⟨-, h5, -⟩; linarith
theorem n_K1_K2b : ∀ w ∈ hK1, w ∉ hK2b := by
  rintro w ⟨h1, -, h3⟩ ⟨-, h5, h6⟩
  have him : w.im = 3 / 4 := le_antisymm h5 h1
  rw [him] at h3 h6; linarith
theorem n_Iu_K2a : ∀ w ∈ hIu, w ∉ hK2a := by
  rintro w ⟨h1, -⟩ ⟨-, h5, -⟩
  have := (circ_im_le h1).1; linarith
theorem m_Iu_K2b : ∀ w ∈ hIu, w ∈ hK2b → w = pL := by
  rintro w ⟨h1, h2⟩ ⟨h4, -, h6⟩
  have hc := circ_eq h1
  have he : w.im = 3 / 4 := by nlinarith [sq_nonneg (w.im - 3 / 4), sq_nonneg (w.re + 1 / 40)]
  exact Complex.ext (by show w.re = -1 / 40; rw [he] at h6; linarith) he
theorem m_K2a_K2b : ∀ w ∈ hK2a, w ∈ hK2b → w = pV := by
  rintro w ⟨-, h2, h3⟩ ⟨h4, -, -⟩
  have him : w.im = 5 / 8 := le_antisymm h2 h4
  exact Complex.ext (by show w.re = -1 / 8; rw [him] at h3; linarith) him
theorem m_K1_TL : ∀ w ∈ hK1, w ∈ hTL → w = pT := by
  rintro w ⟨-, -, h3⟩ ⟨h4, -, -⟩
  exact Complex.ext (by show w.re = 1 / 8; rw [h4] at h3; linarith) h4
theorem n_K1_LS : ∀ w ∈ hK1, w ∉ hLS := by
  rintro w ⟨h1, -, h3⟩ ⟨h4, -, -⟩; linarith
theorem n_K1_BL : ∀ w ∈ hK1, w ∉ hBL := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; linarith
theorem n_TL_K2a : ∀ w ∈ hTL, w ∉ hK2a := by
  rintro w ⟨h1, -, -⟩ ⟨-, h5, -⟩; linarith
theorem n_TL_K2b : ∀ w ∈ hTL, w ∉ hK2b := by
  rintro w ⟨h1, -, -⟩ ⟨-, h5, -⟩; linarith
theorem n_LS_K2a : ∀ w ∈ hLS, w ∉ hK2a := by
  rintro w ⟨h1, -, -⟩ ⟨h4, h5, h6⟩; linarith
theorem n_LS_K2b : ∀ w ∈ hLS, w ∉ hK2b := by
  rintro w ⟨h1, -, -⟩ ⟨h4, h5, h6⟩; linarith
theorem m_BL_K2a : ∀ w ∈ hBL, w ∈ hK2a → w = pB := by
  rintro w ⟨h1, -, -⟩ ⟨-, -, h6⟩
  exact Complex.ext (by show w.re = 1 / 8; rw [h1] at h6; linarith) h1
theorem n_BL_K2b : ∀ w ∈ hBL, w ∉ hK2b := by
  rintro w ⟨h1, -, -⟩ ⟨h4, -, -⟩; linarith
theorem n_TL_circ {w : ℂ} (hw : w ∈ hTL) (h : ‖w - c0‖ = 1 / 40) : False := by
  have := (circ_im_le h).2; linarith [hw.1]
theorem n_LS_circ {w : ℂ} (hw : w ∈ hLS) (h : ‖w - c0‖ = 1 / 40) : False := by
  have := (circ_re_le h).1; linarith [hw.1]
theorem n_BL_circ {w : ℂ} (hw : w ∈ hBL) (h : ‖w - c0‖ = 1 / 40) : False := by
  have := (circ_im_le h).1; linarith [hw.1]
theorem m_Iu_Id : ∀ w ∈ hIu, w ∈ hId → w = pR ∨ w = pL := by
  rintro w ⟨h1, h2⟩ ⟨-, h4⟩
  have him : w.im = 3 / 4 := le_antisymm h2 h4
  have hc := circ_eq h1
  rw [him] at hc
  have hre : (w.re - 1 / 40) * (w.re + 1 / 40) = 0 := by nlinarith
  rcases mul_eq_zero.mp hre with h | h
  · exact Or.inl (Complex.ext (by show w.re = 1 / 40; linarith) him)
  · exact Or.inr (Complex.ext (by show w.re = -1 / 40; linarith) him)
theorem m_K1_Id : ∀ w ∈ hK1, w ∈ hId → w = pR := by
  rintro w ⟨h1, -, h3⟩ ⟨h4, -⟩
  have hc := circ_eq h4
  have hd : w.im = 3 / 4 := by nlinarith [sq_nonneg (w.im - 3 / 4)]
  exact Complex.ext (by show w.re = 1 / 40; rw [hd] at h3; linarith) hd
theorem n_K2a_Id : ∀ w ∈ hK2a, w ∉ hId := by
  rintro w ⟨-, h2, -⟩ ⟨-, h4⟩; linarith
theorem m_K2b_Id : ∀ w ∈ hK2b, w ∈ hId → w = pL := by
  rintro w ⟨-, h2, h3⟩ ⟨-, h4⟩
  have him : w.im = 3 / 4 := le_antisymm h2 h4
  exact Complex.ext (by show w.re = -1 / 40; rw [him] at h3; linarith) him

end meets

/-! ### The sets in the plane -/

def eTR : Set E2 := rp '' hTR
def eRS : Set E2 := rp '' hRS
def eBR : Set E2 := rp '' hBR
def eTL : Set E2 := rp '' hTL
def eLS : Set E2 := rp '' hLS
def eBL : Set E2 := rp '' hBL
def eK1 : Set E2 := rp '' hK1
def eK2a : Set E2 := rp '' hK2a
def eK2b : Set E2 := rp '' hK2b
def eIu : Set E2 := rp '' hIu
def eId : Set E2 := rp '' hId

/-- The right part of the rectangle boundary, from `T` to `B`. -/
def Ou : Set E2 := eTR ∪ eRS ∪ eBR
/-- The left part of the rectangle boundary, from `T` to `B`. -/
def Od : Set E2 := eTL ∪ eLS ∪ eBL
def eK2 : Set E2 := eK2a ∪ eK2b
/-- The first crosscut: `K1`, the lower semicircle and `K2`. -/
def P : Set E2 := eK1 ∪ eIu ∪ eK2
def A1 : Set E2 := eK1 ∪ Od ∪ eK2
/-- The boundary of the lower-right cell. -/
def Lu : Set E2 := Ou ∪ P
/-- The boundary of the upper-left cell. -/
def Ld : Set E2 := A1 ∪ eId

theorem pT_ne_cTR : pT ≠ cTR := by intro h; have := congrArg Complex.re h; norm_num [pT, cTR] at this
theorem cTR_ne_cBR : cTR ≠ cBR := by intro h; have := congrArg Complex.im h; norm_num [cTR, cBR] at this
theorem cBR_ne_pB : cBR ≠ pB := by intro h; have := congrArg Complex.re h; norm_num [cBR, pB] at this
theorem pT_ne_cTL : pT ≠ cTL := by intro h; have := congrArg Complex.re h; norm_num [pT, cTL] at this
theorem cTL_ne_cBL : cTL ≠ cBL := by intro h; have := congrArg Complex.im h; norm_num [cTL, cBL] at this
theorem cBL_ne_pB : cBL ≠ pB := by intro h; have := congrArg Complex.re h; norm_num [cBL, pB] at this
theorem pR_ne_pT : pR ≠ pT := by intro h; have := congrArg Complex.im h; norm_num [pR, pT] at this
theorem pB_ne_pV : pB ≠ pV := by intro h; have := congrArg Complex.re h; norm_num [pB, pV] at this
theorem pV_ne_pL : pV ≠ pL := by intro h; have := congrArg Complex.im h; norm_num [pV, pL] at this

theorem arc_TR : Schoenflies.IsArcBetween eTR (rp pT) (rp cTR) :=
  arc_of (cseg_injective pT_ne_cTR) range_gTR (cseg_zero _ _) (cseg_one _ _)
theorem arc_RS : Schoenflies.IsArcBetween eRS (rp cTR) (rp cBR) :=
  arc_of (cseg_injective cTR_ne_cBR) range_gRS (cseg_zero _ _) (cseg_one _ _)
theorem arc_BR : Schoenflies.IsArcBetween eBR (rp cBR) (rp pB) :=
  arc_of (cseg_injective cBR_ne_pB) range_gBR (cseg_zero _ _) (cseg_one _ _)
theorem arc_TL : Schoenflies.IsArcBetween eTL (rp pT) (rp cTL) :=
  arc_of (cseg_injective pT_ne_cTL) range_gTL (cseg_zero _ _) (cseg_one _ _)
theorem arc_LS : Schoenflies.IsArcBetween eLS (rp cTL) (rp cBL) :=
  arc_of (cseg_injective cTL_ne_cBL) range_gLS (cseg_zero _ _) (cseg_one _ _)
theorem arc_BL : Schoenflies.IsArcBetween eBL (rp cBL) (rp pB) :=
  arc_of (cseg_injective cBL_ne_pB) range_gBL (cseg_zero _ _) (cseg_one _ _)
theorem arc_K1 : Schoenflies.IsArcBetween eK1 (rp pR) (rp pT) :=
  arc_of (cseg_injective pR_ne_pT) range_gK1 (cseg_zero _ _) (cseg_one _ _)
theorem arc_K2a : Schoenflies.IsArcBetween eK2a (rp pB) (rp pV) :=
  arc_of (cseg_injective pB_ne_pV) range_gK2a (cseg_zero _ _) (cseg_one _ _)
theorem arc_K2b : Schoenflies.IsArcBetween eK2b (rp pV) (rp pL) :=
  arc_of (cseg_injective pV_ne_pL) range_gK2b (cseg_zero _ _) (cseg_one _ _)
theorem arc_Iu : Schoenflies.IsArcBetween eIu (rp pR) (rp pL) :=
  arc_of (circSeg_injective (by norm_num) (by linarith [Real.pi_pos])
    (by rw [show -Real.pi - 0 = -Real.pi by ring, abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]))
    range_gIu gIu_zero gIu_one
theorem arc_Id : Schoenflies.IsArcBetween eId (rp pR) (rp pL) :=
  arc_of (circSeg_injective (by norm_num) (by linarith [Real.pi_pos])
    (by rw [show Real.pi - 0 = Real.pi by ring, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]))
    range_gId gId_zero gId_one

theorem arc_Ou : Schoenflies.IsArcBetween Ou (rp pT) (rp pB) := by
  refine (arc_TR.concatenate arc_RS (img_meet m_TR_RS)).concatenate arc_BR ?_
  rintro z (hz | hz) hz'
  · exact (img_disj n_TR_BR z hz hz').elim
  · exact img_meet m_RS_BR z hz hz'

theorem arc_Od : Schoenflies.IsArcBetween Od (rp pT) (rp pB) := by
  refine (arc_TL.concatenate arc_LS (img_meet m_TL_LS)).concatenate arc_BL ?_
  rintro z (hz | hz) hz'
  · exact (img_disj n_TL_BL z hz hz').elim
  · exact img_meet m_LS_BL z hz hz'

theorem Ou_Od {z : E2} (hz : z ∈ Ou) (hz' : z ∈ Od) : z = rp pT ∨ z = rp pB := by
  rcases hz with (hz | hz) | hz <;> rcases hz' with (h | h) | h
  · exact Or.inl (img_meet m_TR_TL z hz h)
  · exact (img_disj n_TR_LS z hz h).elim
  · exact (img_disj n_TR_BL z hz h).elim
  · exact (img_disj n_RS_TL z hz h).elim
  · exact (img_disj n_RS_LS z hz h).elim
  · exact (img_disj n_RS_BL z hz h).elim
  · exact (img_disj n_BR_TL z hz h).elim
  · exact (img_disj n_BR_LS z hz h).elim
  · exact Or.inr (img_meet m_BR_BL z hz h)

theorem pT_mem_TR : rp pT ∈ eTR := ⟨pT, ⟨rfl, by norm_num [pT], by norm_num [pT]⟩, rfl⟩
theorem pT_mem_TL : rp pT ∈ eTL := ⟨pT, ⟨rfl, by norm_num [pT], by norm_num [pT]⟩, rfl⟩
theorem pB_mem_BR : rp pB ∈ eBR := ⟨pB, ⟨rfl, by norm_num [pB], by norm_num [pB]⟩, rfl⟩
theorem pB_mem_BL : rp pB ∈ eBL := ⟨pB, ⟨rfl, by norm_num [pB], by norm_num [pB]⟩, rfl⟩
theorem pR_mem_K1 : rp pR ∈ eK1 := ⟨pR, ⟨by norm_num [pR], by norm_num [pR], by norm_num [pR]⟩, rfl⟩
theorem pL_mem_K2b : rp pL ∈ eK2b := ⟨pL, ⟨by norm_num [pL], by norm_num [pL], by norm_num [pL]⟩, rfl⟩
theorem pR_mem_Iu : rp pR ∈ eIu := by rw [eIu, ← range_gIu, ← gIu_zero]; exact ⟨_, ⟨0, rfl⟩, rfl⟩
theorem pL_mem_Iu : rp pL ∈ eIu := by rw [eIu, ← range_gIu, ← gIu_one]; exact ⟨_, ⟨1, rfl⟩, rfl⟩

theorem cut1 : Schoenflies.IsCutPair (Ou ∪ Od) (rp pT) (rp pB) Ou Od where
  fst := arc_Ou
  snd := arc_Od
  union_eq := rfl
  inter_eq := by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      rcases Ou_Od h1 h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl pT_mem_TR), Or.inl (Or.inl pT_mem_TL)⟩
      · exact ⟨Or.inr pB_mem_BR, Or.inr pB_mem_BL⟩

theorem jc_Out : Schoenflies.IsJordanCurve (Ou ∪ Od) :=
  Schoenflies.isJordanCurve_union arc_Ou arc_Od (fun _ hz hz' => Ou_Od hz hz')

theorem arc_K2 : Schoenflies.IsArcBetween eK2 (rp pB) (rp pL) :=
  arc_K2a.concatenate arc_K2b (img_meet m_K2a_K2b)

theorem arc_P : Schoenflies.IsArcBetween P (rp pT) (rp pB) := by
  refine (arc_K1.reverse.concatenate arc_Iu (img_meet m_K1_Iu)).concatenate arc_K2.reverse ?_
  rintro z (hz | hz) (hz' | hz')
  · exact (img_disj n_K1_K2a z hz hz').elim
  · exact (img_disj n_K1_K2b z hz hz').elim
  · exact (img_disj n_Iu_K2a z hz hz').elim
  · exact img_meet m_Iu_K2b z hz hz'

theorem K1_Od {z : E2} (hz : z ∈ eK1) (hz' : z ∈ Od) : z = rp pT := by
  rcases hz' with (h | h) | h
  · exact img_meet m_K1_TL z hz h
  · exact (img_disj n_K1_LS z hz h).elim
  · exact (img_disj n_K1_BL z hz h).elim

theorem arc_A1 : Schoenflies.IsArcBetween A1 (rp pR) (rp pL) := by
  refine (arc_K1.concatenate arc_Od (fun _ hz hz' => K1_Od hz hz')).concatenate arc_K2 ?_
  rintro z (hz | hz) (hz' | hz')
  · exact (img_disj n_K1_K2a z hz hz').elim
  · exact (img_disj n_K1_K2b z hz hz').elim
  · rcases hz with (h | h) | h
    · exact (img_disj n_TL_K2a z h hz').elim
    · exact (img_disj n_LS_K2a z h hz').elim
    · exact (img_meet (fun w hw hw' => m_BL_K2a w hw hw') z h hz')
  · rcases hz with (h | h) | h
    · exact (img_disj n_TL_K2b z h hz').elim
    · exact (img_disj n_LS_K2b z h hz').elim
    · exact (img_disj n_BL_K2b z h hz').elim

theorem Od_not_Iu {z : E2} (hz : z ∈ Od) (hz' : z ∈ eIu) : False := by
  obtain ⟨w, hw, rfl⟩ := hz'
  rcases hz with (h | h) | h <;> obtain ⟨w', hw', he⟩ := h <;> rw [rp_inj he] at hw'
  · exact n_TL_circ hw' hw.1
  · exact n_LS_circ hw' hw.1
  · exact n_BL_circ hw' hw.1

theorem cut2 : Schoenflies.IsCutPair (Od ∪ P) (rp pR) (rp pL) A1 eIu where
  fst := arc_A1
  snd := arc_Iu
  union_eq := by
    ext z; simp only [A1, P, mem_union]; tauto
  inter_eq := by
    ext z; constructor
    · rintro ⟨(hz | hz) | hz, hz'⟩
      · exact Or.inl (img_meet m_K1_Iu z hz hz')
      · exact (Od_not_Iu hz hz').elim
      · rcases hz with hz | hz
        · exact (img_disj n_Iu_K2a z hz' hz).elim
        · exact Or.inr (img_meet m_Iu_K2b z hz' hz)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl pR_mem_K1), pR_mem_Iu⟩
      · exact ⟨Or.inr (Or.inr pL_mem_K2b), pL_mem_Iu⟩


/-! ### The rectangle -/

def openRect : Set ℂ := {z | -1 / 4 < z.re ∧ z.re < 1 / 4 ∧ 1 / 2 < z.im ∧ z.im < 1}
def closedRect : Set ℂ := {z | -1 / 4 ≤ z.re ∧ z.re ≤ 1 / 4 ∧ 1 / 2 ≤ z.im ∧ z.im ≤ 1}

theorem isOpen_openRect : IsOpen openRect :=
  (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))

theorem isClosed_closedRect : IsClosed closedRect :=
  (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)))

theorem convex_openRect : Convex ℝ openRect := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨h5, h6, h7, h8⟩ := hy
  simp only [openRect, mem_ofPred_eq, add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simp only [zero_mul, one_mul, zero_add]; exact ⟨h5, h6, h7, h8⟩
  · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem isBounded_closedRect : Bornology.IsBounded closedRect := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
  rintro z ⟨h1, h2, h3, h4⟩
  rw [mem_closedBall_zero_iff]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1 / 4 + 1 := add_le_add (abs_le.mpr ⟨by linarith, h2⟩) (abs_le.mpr ⟨by linarith, h4⟩)
    _ ≤ 2 := by norm_num

theorem openRect_sub : openRect ⊆ closedRect := fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1.le, h2.le, h3.le, h4.le⟩

theorem pieces_sub_closedRect {w : ℂ} (h : w ∈ hTR ∨ w ∈ hRS ∨ w ∈ hBR ∨ w ∈ hTL ∨ w ∈ hLS ∨ w ∈ hBL) :
    w ∈ closedRect := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem rp_mem_Out {w : ℂ} : rp w ∈ Ou ∪ Od ↔ w ∈ hTR ∨ w ∈ hRS ∨ w ∈ hBR ∨ w ∈ hTL ∨ w ∈ hLS ∨ w ∈ hBL := by
  constructor
  · rintro (((h | h) | h) | ((h | h) | h)) <;> obtain ⟨w', hw', he⟩ := h <;> rw [rp_inj he] at hw' <;> tauto
  · rintro (h | h | h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl ⟨w, h, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨w, h, rfl⟩))
    · exact Or.inl (Or.inr ⟨w, h, rfl⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨w, h, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨w, h, rfl⟩))
    · exact Or.inr (Or.inr ⟨w, h, rfl⟩)

/-- A rectangle point off the open rectangle is on the boundary curve. -/
theorem mem_Out_of {w : ℂ} (hw : w ∈ closedRect) (hn : w ∉ openRect) : rp w ∈ Ou ∪ Od := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  rw [rp_mem_Out]
  by_cases hre1 : w.re = 1 / 4
  · exact Or.inr (Or.inl ⟨hre1, h3, h4⟩)
  by_cases hre2 : w.re = -1 / 4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hre2, h3, h4⟩))))
  have hr1 : -1 / 4 < w.re := lt_of_le_of_ne h1 (Ne.symm hre2)
  have hr2 : w.re < 1 / 4 := lt_of_le_of_ne h2 hre1
  by_cases him1 : w.im = 1
  · by_cases hx : 1 / 8 ≤ w.re
    · exact Or.inl ⟨him1, hx, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨him1, h1, (not_le.mp hx).le⟩)))
  by_cases him2 : w.im = 1 / 2
  · by_cases hx : 1 / 8 ≤ w.re
    · exact Or.inr (Or.inr (Or.inl ⟨him2, hx, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨him2, h1, (not_le.mp hx).le⟩))))
  exact absurd ⟨hr1, hr2, lt_of_le_of_ne h3 (Ne.symm him2), lt_of_le_of_ne h4 him1⟩ hn

theorem openRect_not_Out {w : ℂ} (hw : w ∈ openRect) : rp w ∉ Ou ∪ Od := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  rw [rp_mem_Out]
  rintro (⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩) <;> linarith

theorem rp_isBounded {S : Set ℂ} (hS : Bornology.IsBounded S) : Bornology.IsBounded (rp '' S) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : E2)) (r := R)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_closedBall_zero_iff, norm_repr]
  exact mem_closedBall_zero_iff.mp (hR hw)

/-- **The inside of the rectangle boundary is the open rectangle.** -/
theorem inside_Out : Schoenflies.inside (Ou ∪ Od) = rp '' openRect := by
  set U : Set E2 := rp '' openRect with hU
  have hUo : IsOpen U := GeneratorOutsideCutQuad.repr.isOpenMap _ isOpen_openRect
  have hUc : IsPreconnected U :=
    convex_openRect.isPreconnected.image _ GeneratorOutsideCutQuad.repr.continuous.continuousOn
  have hsub : U ⊆ (Ou ∪ Od)ᶜ := by rintro _ ⟨w, hw, rfl⟩; exact openRect_not_Out hw
  have hfr : frontier U ∩ (Ou ∪ Od)ᶜ = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
    intro hz
    rw [hU, ← GeneratorOutsideCutQuad.repr.image_frontier, isOpen_openRect.frontier_eq] at hz
    obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hz
    exact mem_Out_of (closure_minimal openRect_sub isClosed_closedRect hw1) hw2
  have hx : rp ⟨0, 3 / 4⟩ ∈ U := ⟨_, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl⟩
  have hcomp := Schoenflies.Plane.connectedComponentIn_eq_of_frontier_disjoint hUo hUc hsub hfr hx
  have hbdd : Bornology.IsBounded U := (rp_isBounded isBounded_closedRect).subset (image_mono openRect_sub)
  have hin : rp ⟨0, 3 / 4⟩ ∈ Schoenflies.inside (Ou ∪ Od) := ⟨hsub hx, hcomp.symm ▸ hbdd⟩
  rw [← (Schoenflies.jordan_curve_theorem jc_Out).connectedComponentIn_eq_inside hin, hcomp]

theorem Out_union_inside : (Ou ∪ Od) ∪ Schoenflies.inside (Ou ∪ Od) = rp '' closedRect := by
  rw [inside_Out]
  ext z; constructor
  · rintro (hz | ⟨w, hw, rfl⟩)
    · obtain ⟨w, -, rfl⟩ : ∃ w, True ∧ rp w = z := ⟨GeneratorOutsideCutQuad.repr.symm z, trivial,
        GeneratorOutsideCutQuad.repr.apply_symm_apply z⟩
      exact ⟨w, pieces_sub_closedRect (rp_mem_Out.mp hz), rfl⟩
    · exact ⟨w, openRect_sub hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    by_cases h : w ∈ openRect
    · exact Or.inr ⟨w, h, rfl⟩
    · exact Or.inl (mem_Out_of hw h)

/-! ### The disk -/

theorem dist_rp (a b : ℂ) : dist (rp a) (rp b) = dist a b := Complex.orthonormalBasisOneI.repr.dist_map a b

theorem rp_image_sphere (c : ℂ) (r : ℝ) : rp '' sphere c r = sphere (rp c) r := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; rw [mem_sphere, dist_rp]; exact hw
  · intro hz
    refine ⟨GeneratorOutsideCutQuad.repr.symm z, ?_, GeneratorOutsideCutQuad.repr.apply_symm_apply z⟩
    rw [mem_sphere, ← dist_rp, GeneratorOutsideCutQuad.repr.apply_symm_apply]; exact hz

theorem rp_image_ball (c : ℂ) (r : ℝ) : rp '' ball c r = ball (rp c) r := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; rw [mem_ball, dist_rp]; exact hw
  · intro hz
    refine ⟨GeneratorOutsideCutQuad.repr.symm z, ?_, GeneratorOutsideCutQuad.repr.apply_symm_apply z⟩
    rw [mem_ball, ← dist_rp, GeneratorOutsideCutQuad.repr.apply_symm_apply]; exact hz

theorem In_eq : eIu ∪ eId = sphere (rp c0) (1 / 40) := by
  rw [← rp_image_sphere, eIu, eId, ← image_union]
  congr 1
  ext w
  simp only [hIu, hId, mem_union, mem_ofPred_eq, mem_sphere, dist_eq_norm]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    rcases le_total w.im (3 / 4) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

theorem inside_In : Schoenflies.inside (eIu ∪ eId) = rp '' ball c0 (1 / 40) := by
  have h := PlanarJordan.image_ball_eq_inside_image_sphere (Homeomorph.refl E2) (rp c0) (r := 1 / 40) (by norm_num)
  simp only [Homeomorph.refl_apply, id_eq, Set.image_id'] at h
  rw [In_eq, ← h, rp_image_ball]

/-! ### The crosscut conditions -/

theorem hPC1 : P \ {rp pT, rp pB} ⊆ Schoenflies.inside (Ou ∪ Od) := by
  rw [inside_Out]
  rintro z ⟨hz, hne⟩
  have hne1 : z ≠ rp pT := fun h => hne (Or.inl h)
  have hne2 : z ≠ rp pB := fun h => hne (Or.inr h)
  rcases hz with ((⟨w, ⟨h1, h2, h3⟩, rfl⟩ | ⟨w, ⟨h1, h2⟩, rfl⟩) | (⟨w, ⟨h1, h2, h3⟩, rfl⟩ | ⟨w, ⟨h1, h2, h3⟩, rfl⟩))
  · refine ⟨w, ⟨by linarith, by linarith, by linarith, lt_of_le_of_ne h2 ?_⟩, rfl⟩
    intro him
    exact hne1 (congrArg rp (Complex.ext (by show w.re = 1 / 8; rw [him] at h3; linarith) him))
  · have hr := circ_re_le h1; have hi := circ_im_le h1
    exact ⟨w, ⟨by linarith, by linarith, by linarith, by linarith⟩, rfl⟩
  · refine ⟨w, ⟨by linarith, by linarith, lt_of_le_of_ne h1 ?_, by linarith⟩, rfl⟩
    intro him
    exact hne2 (congrArg rp (Complex.ext (by show w.re = 1 / 8; rw [← him] at h3; linarith) him.symm))
  · exact ⟨w, ⟨by linarith, by linarith, by linarith, by linarith⟩, rfl⟩

theorem hK : ∀ z ∈ eK1 ∪ eK2, z ∉ Schoenflies.inside (eIu ∪ eId) := by
  rw [inside_In]
  intro z hz hin
  obtain ⟨w', hw', he⟩ := hin
  have key : ∀ w : ℂ, 1 / 1600 ≤ w.re ^ 2 + (w.im - 3 / 4) ^ 2 → w ∉ ball c0 (1 / 40) := by
    intro w hw hb
    rw [mem_ball, dist_eq_norm] at hb
    have h0 := norm_nonneg (w - c0)
    have := normSq_sub_c0 w
    nlinarith
  rcases hz with ⟨w, ⟨h1, h2, h3⟩, rfl⟩ | (⟨w, ⟨h1, h2, h3⟩, rfl⟩ | ⟨w, ⟨h1, h2, h3⟩, rfl⟩) <;>
    rw [rp_inj he] at hw' <;> refine key w ?_ hw'
  · nlinarith [sq_nonneg (w.im - 3 / 4)]
  · nlinarith [sq_nonneg w.re]
  · nlinarith [sq_nonneg (w.im - 3 / 4)]

/-- A connected set off a Jordan curve that meets its inside lies in it. -/
theorem subset_inside_of_meets {J S : Set E2} (hJ : Schoenflies.IsJordanCurve J) (hS : IsPreconnected S)
    (hSJ : S ⊆ Jᶜ) (hm : (S ∩ Schoenflies.inside J).Nonempty) : S ⊆ Schoenflies.inside J := by
  have hsep := Schoenflies.jordan_curve_theorem hJ
  have hcov : S ⊆ Schoenflies.inside J ∪ Schoenflies.outside J := by
    rw [Schoenflies.inside_union_outside]; exact hSJ
  rcases hS.subset_or_subset hsep.isOpen_inside hsep.isOpen_outside
      (Schoenflies.disjoint_inside_outside) hcov with h | h
  · exact h
  · obtain ⟨x, hxS, hxi⟩ := hm
    exact absurd (h hxS) (Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hxi)

/-- The top point of the corner circle. -/
def pQ : ℂ := ⟨0, 3 / 4 + 1 / 40⟩

theorem jc_Lu : Schoenflies.IsJordanCurve Lu := PlanarJordan.isJordanCurve_cut_arc_union arc_P cut1 hPC1

/-- The vertical ray up from the top point of the circle avoids `Lu`, so that point is outside `Lu`. -/
theorem pQ_outside_Lu : rp pQ ∈ Schoenflies.outside Lu := by
  let ray : Set ℂ := {w | w.re = 0 ∧ 3 / 4 + 1 / 40 ≤ w.im}
  have hconv : Convex ℝ ray := by
    intro x hx y hy a b ha hb hab
    simp only [ray, mem_ofPred_eq, add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    refine ⟨by rw [hx.1, hy.1]; ring, ?_⟩
    nlinarith [hx.2, hy.2]
  have hsub : rp '' ray ⊆ Lu ᶜ := by
    rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩ hL
    rcases hL with (((h | h) | h) | ((h | h) | (h | h))) <;> obtain ⟨w', hw', he⟩ := h <;>
      rw [rp_inj he] at hw'
    · linarith [hw'.2.1]
    · linarith [hw'.1]
    · linarith [hw'.2.1]
    · linarith [hw'.2.2]
    · linarith [hw'.2]
    · linarith [hw'.2.1]
    · linarith [hw'.2.1]
  have hunb : ¬ Bornology.IsBounded (rp '' ray) := by
    apply not_bounded_reprImage
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have hm : (⟨0, max R 1 + 1⟩ : ℂ) ∈ ray := ⟨rfl, by simp only; linarith [le_max_right R 1]⟩
    have := hR hm
    rw [mem_closedBall_zero_iff] at this
    have h2 := Complex.abs_im_le_norm (⟨0, max R 1 + 1⟩ : ℂ)
    simp only at h2
    rw [abs_of_pos (by linarith [le_max_right R 1])] at h2
    linarith [le_max_left R 1]
  have hout := subset_outside_of_unbounded jc_Lu
    (hconv.isPreconnected.image _ GeneratorOutsideCutQuad.repr.continuous.continuousOn) hsub hunb
  exact hout ⟨pQ, ⟨rfl, le_refl _⟩, rfl⟩

theorem hPC2 : eId \ {rp pR, rp pL} ⊆ Schoenflies.inside (Od ∪ P) := by
  have hL2 : Schoenflies.IsJordanCurve (Od ∪ P) := PlanarJordan.isJordanCurve_cut_arc_union arc_P cut1.symm hPC1
  obtain ⟨hcover, -, -, -⟩ := PlanarJordan.crosscut_regions jc_Out arc_P cut1 hPC1
  -- the top point is inside the second region
  have hQin : rp pQ ∈ Schoenflies.inside (Od ∪ P) := by
    have h1 : rp pQ ∈ Schoenflies.inside (Ou ∪ Od) \ P := by
      refine ⟨?_, ?_⟩
      · rw [inside_Out]; exact ⟨pQ, ⟨by norm_num [pQ], by norm_num [pQ], by norm_num [pQ], by norm_num [pQ]⟩, rfl⟩
      · rintro ((h | h) | (h | h)) <;> obtain ⟨w', hw', he⟩ := h <;> rw [rp_inj he] at hw'
        · norm_num [hK1, pQ] at hw'
        · norm_num [hIu, pQ] at hw'
        · norm_num [hK2a, pQ] at hw'
        · norm_num [hK2b, pQ] at hw'
    rw [hcover] at h1
    rcases h1 with h | h
    · exact absurd pQ_outside_Lu (fun ho => Set.disjoint_left.mp Schoenflies.disjoint_inside_outside h ho)
    · exact h
  -- the open upper semicircle
  let arcF : ℝ → ℂ := fun θ => c0 + ((1 / 40 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hcont : Continuous arcF := by fun_prop
  let S : Set E2 := rp '' (arcF '' Ioo 0 Real.pi)
  have hSc : IsPreconnected S :=
    (isPreconnected_Ioo.image _ hcont.continuousOn).image _ GeneratorOutsideCutQuad.repr.continuous.continuousOn
  have hSoff : S ⊆ (Od ∪ P)ᶜ := by
    rintro _ ⟨_, ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩, rfl⟩ hz
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
    have hnorm := norm_circle_pt θ
    have him : (arcF θ).im = 3 / 4 + Real.sin θ / 40 := circle_pt_im θ
    rcases hz with ((h | h) | h) | ((h | h) | (h | h)) <;> obtain ⟨w', hw', he⟩ := h <;> rw [rp_inj he] at hw'
    · exact n_TL_circ hw' hnorm
    · exact n_LS_circ hw' hnorm
    · exact n_BL_circ hw' hnorm
    · have := m_K1_Id _ hw' ⟨hnorm, by linarith⟩
      have h2 := congrArg Complex.im this
      rw [him] at h2; simp only [pR] at h2; linarith
    · linarith [hw'.2]
    · linarith [hw'.2.1]
    · linarith [hw'.2.1]
  have hQS : rp pQ ∈ S := by
    refine ⟨arcF (Real.pi / 2), ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩, ?_⟩
    congr 1
    show c0 + ((1 / 40 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = pQ
    rw [circle_pt_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp [pQ]
  have hSin := subset_inside_of_meets hL2 hSc hSoff ⟨_, hQS, hQin⟩
  rintro z ⟨⟨w, ⟨h1, h2⟩, rfl⟩, hne⟩
  apply hSin
  have hp := circle_param h1
  have hαle := Complex.arg_le_pi (w - c0)
  have hαgt := Complex.neg_pi_lt_arg (w - c0)
  have him : 0 ≤ Real.sin (Complex.arg (w - c0)) := by
    have := congrArg Complex.im hp
    rw [circle_pt_im] at this
    linarith
  have hα0 : 0 ≤ Complex.arg (w - c0) := by
    by_contra hneg
    have := Real.sin_neg_of_neg_of_neg_pi_lt (not_le.mp hneg) hαgt
    linarith
  have hα1 : Complex.arg (w - c0) ≠ 0 := by
    intro h0
    apply hne; left
    congr 1
    rw [hp, h0, circle_pt_eq]; simp [pR]
  have hα2 : Complex.arg (w - c0) ≠ Real.pi := by
    intro h0
    apply hne; right
    congr 1
    rw [hp, h0, circle_pt_eq]; simp [pL]
  exact ⟨w, ⟨Complex.arg (w - c0), ⟨lt_of_le_of_ne hα0 (Ne.symm hα1), lt_of_le_of_ne hαle hα2⟩, hp.symm⟩, rfl⟩

/-! ### The cells -/

/-- **The torus side of the outside region is the union of the two closed Jordan cells, which meet exactly in the two
cuts.** -/
theorem target_cells :
    rp '' (closedRect \ ball c0 (1 / 40)) =
        closure (Schoenflies.inside Lu) ∪ closure (Schoenflies.inside Ld) ∧
      closure (Schoenflies.inside Lu) ∩ closure (Schoenflies.inside Ld) = eK1 ∪ eK2 := by
  have h := annulus_cells jc_Out arc_P cut1 hPC1 arc_Id cut2 hPC2 pR_mem_K1 (Or.inr pL_mem_K2b) hK
  rw [Out_union_inside, inside_In, ← image_sdiff GeneratorOutsideCutQuad.repr.injective] at h
  exact h

end Poincare4D.ActualBoundaryPsi.OutsideCells.Target
