import H3YModelNegLift

/-! # H3YModelNegligible — Planar convex domains, openness, and complex homeos (MODEL) -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

private theorem conv_ltN {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1]; linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx hap
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by linear_combination c * hab
    linarith

private theorem conv_gtN {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  have h := conv_ltN ha hb hab (neg_lt_neg hx) (neg_lt_neg hy); linarith

theorem convex_halfDisk (lo hi : ℝ) :
    Convex ℝ ({p : ℝ × ℝ | |p.1| < 2 ∧ |p.2| < 2 ∧ lo < p.2 ∧ p.2 < hi ∧ p.1 ^ 2 + p.2 ^ 2 < 1}) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, conv_gtN ha hb hab hx.2.2.1 hy.2.2.1, conv_ltN ha hb hab hx.2.2.2.1 hy.2.2.2.1, ?_⟩
  · calc |a * x.1 + b * y.1| ≤ a * |x.1| + b * |y.1| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.1) (b * y.1)
      _ < 2 := conv_ltN ha hb hab hx.1 hy.1
  · calc |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.2) (b * y.2)
      _ < 2 := conv_ltN ha hb hab hx.2.1 hy.2.1
  · change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 < 1
    have h1 : (a * x.1 + b * y.1) ^ 2 ≤ a * x.1 ^ 2 + b * y.1 ^ 2 := by
      have hid : a * x.1 ^ 2 + b * y.1 ^ 2 - (a * x.1 + b * y.1) ^ 2 = a * b * (x.1 - y.1) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        subst ha'; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1)]
    have h2 : (a * x.2 + b * y.2) ^ 2 ≤ a * x.2 ^ 2 + b * y.2 ^ 2 := by
      have hid : a * x.2 ^ 2 + b * y.2 ^ 2 - (a * x.2 + b * y.2) ^ 2 = a * b * (x.2 - y.2) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        subst ha'; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.2 - y.2)]
    linarith [conv_ltN ha hb hab hx.2.2.2.2 hy.2.2.2.2]

def P_ni : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2 ∧ -2 < p.2 ∧ p.2 < 0 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
def P_dp : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2 ∧ 0 < p.2 ∧ p.2 < 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
def P_ci : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2 ∧ -2 < p.2 ∧ p.2 < 1 / 4 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
def P_cr : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ p.1 < 2 ∧ -2 < p.2 ∧ p.2 < 1 / 4}
def P_cl : Set (ℝ × ℝ) := {p | -2 < p.1 ∧ p.1 < -1 ∧ -2 < p.2 ∧ p.2 < 1 / 4}
def P_ca : Set (ℝ × ℝ) := {p | -2 < p.1 ∧ p.1 < 2 ∧ -2 < p.2 ∧ p.2 < 1 / 4}

theorem openHD (lo hi : ℝ) : IsOpen ({p : ℝ × ℝ | |p.1| < 2 ∧ |p.2| < 2 ∧ lo < p.2 ∧ p.2 < hi ∧ p.1 ^ 2 + p.2 ^ 2 < 1}) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
     ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
       (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const))))
theorem openRect (a b c d : ℝ) : IsOpen ({p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d}) :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
theorem openQx2 (lo hi : ℝ) : IsOpen (Qx2 lo hi) :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
theorem openQx3 (lo hi : ℝ) : IsOpen (Qx3 lo hi) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
theorem openQq (s2 s3 : ℝ) : IsOpen (Qquad s2 s3) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
    ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
     ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)))

theorem convQx2 (lo hi : ℝ) : Convex ℝ (Qx2 lo hi) := by
  have heq : Qx2 lo hi = {q : ℝ × ℝ | lo < q.1 ∧ q.1 < hi ∧ -(3 / 8) < q.2 ∧ q.2 < 3 / 8} := by ext q; simp [Qx2, abs_lt]
  rw [heq]; exact convex_Ioo_prod
theorem convQx3 (lo hi : ℝ) : Convex ℝ (Qx3 lo hi) := by
  have heq : Qx3 lo hi = {q : ℝ × ℝ | -(3 / 8) < q.1 ∧ q.1 < 3 / 8 ∧ lo < q.2 ∧ q.2 < hi} := by ext q; simp [Qx3, abs_lt, and_assoc]
  rw [heq]; exact convex_Ioo_prod
theorem convQq {s2 s3 : ℝ} (_ : s2 = 1 ∨ s2 = -1) (_ : s3 = 1 ∨ s3 = -1) : Convex ℝ (Qquad s2 s3) := by
  intro x hx y hy a b ha hb hab
  have hB := convex_Bbox ⟨hx.2.1, hx.2.2.2⟩ ⟨hy.2.1, hy.2.2.2⟩ ha hb hab
  refine ⟨?_, hB.1, ?_, hB.2⟩
  · change 0 < s2 * (a * x.1 + b * y.1)
    rw [show s2 * (a * x.1 + b * y.1) = a * (s2 * x.1) + b * (s2 * y.1) by ring]; exact conv_gtN ha hb hab hx.1 hy.1
  · change 0 < s3 * (a * x.2 + b * y.2)
    rw [show s3 * (a * x.2 + b * y.2) = a * (s3 * x.2) + b * (s3 * y.2) by ring]; exact conv_gtN ha hb hab hx.2.2.1 hy.2.2.1

def cToR2 : ℂ ≃ₜ (ℝ × ℝ) :=
  ⟨⟨fun z => (z.re, z.im), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩,
    Complex.continuous_re.prodMk Complex.continuous_im,
    by
      change Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))
      have h : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
        funext p; apply Complex.ext <;> simp
      rw [h]; exact (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)⟩

def mulIHomeo : ℂ ≃ₜ ℂ :=
  ⟨⟨fun z => Complex.I * z, fun z => -Complex.I * z, fun z => by simp [← mul_assoc], fun z => by simp [← mul_assoc]⟩,
    continuous_const.mul continuous_id, continuous_const.mul continuous_id⟩

end Poincare4D.H3Y.Model
