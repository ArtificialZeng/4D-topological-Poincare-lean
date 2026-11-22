import E1AAssembly
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped ContDiff Topology

namespace Poincare4D.H2F

/-- Smooth inward replacement of the minimum of the two signed depths.
The expression is translation-equivariant along the inward diagonal. -/
def chamferRadicand (ε d : ℝ) : ℝ :=
  d ^ 2 + ε ^ 2 * Real.smoothTransition (1 - (d / ε) ^ 2)

def chamfer (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 + p.2 - Real.sqrt (chamferRadicand ε (p.1 - p.2))) / 2

theorem chamferRadicand_pos {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    0 < chamferRadicand ε d := by
  unfold chamferRadicand
  by_cases hd : d = 0
  · subst d
    simp [Real.smoothTransition.one, sq_pos_of_pos hε]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd)
      (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

theorem chamfer_smooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (chamfer ε) := by
  have hd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 - ((p.1 - p.2) / ε) ^ 2) :=
    contDiff_const.sub ((hd.div_const _).pow 2)
  have hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => chamferRadicand ε (p.1 - p.2)) :=
    (hd.pow 2).add (contDiff_const.mul (Real.smoothTransition.contDiff.comp hb))
  exact ((contDiff_fst.add contDiff_snd).sub
    (hv.sqrt (fun p => (chamferRadicand_pos hε (p.1 - p.2)).ne'))).div_const _

theorem abs_le_chamfer_sqrt (ε d : ℝ) : |d| ≤ Real.sqrt (chamferRadicand ε d) := by
  have hl : d ^ 2 ≤ chamferRadicand ε d :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hl

theorem chamfer_sqrt_le {ε : ℝ} (hε : 0 ≤ ε) (d : ℝ) :
    Real.sqrt (chamferRadicand ε d) ≤ |d| + ε := by
  have hh : chamferRadicand ε d ≤ (|d| + ε) ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (1 - (d / ε) ^ 2))
      (sq_nonneg ε)
    rw [mul_one] at hp
    have hh' : 0 ≤ |d| * ε := mul_nonneg (abs_nonneg _) hε
    have hs : |d| ^ 2 = d ^ 2 := sq_abs _
    unfold chamferRadicand
    nlinarith only [hp,hh',hs]
  exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (add_nonneg (abs_nonneg _) hε))

theorem chamfer_le_depths (ε : ℝ) (p : ℝ × ℝ) :
    chamfer ε p ≤ p.1 ∧ chamfer ε p ≤ p.2 := by
  have hd := abs_le_chamfer_sqrt ε (p.1 - p.2)
  have h₁ := (neg_le_abs (p.1 - p.2)).trans hd
  have h₂ := (le_abs_self (p.1 - p.2)).trans hd
  unfold chamfer
  constructor <;> linarith

theorem min_sub_le_chamfer {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ × ℝ) :
    min p.1 p.2 - ε / 2 ≤ chamfer ε p := by
  have h := chamfer_sqrt_le hε (p.1 - p.2)
  unfold chamfer
  rcases le_total p.1 p.2 with h₁ | h₂
  · rw [abs_of_nonpos (sub_nonpos.2 h₁)] at h
    rw [min_eq_left h₁]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.2 h₂)] at h
    rw [min_eq_right h₂]
    linarith

theorem chamfer_eq_min {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ)
    (hp : ε ≤ |p.1 - p.2|) : chamfer ε p = min p.1 p.2 := by
  let d := p.1 - p.2
  have hd : 1 ≤ |d / ε| := by rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]; exact hp
  have ht := Real.smoothTransition.zero_of_nonpos
    (show 1 - (d / ε) ^ 2 ≤ 0 by
      rw [← sq_abs (d / ε)]
      nlinarith only [hd,abs_nonneg (d / ε)])
  unfold chamfer
  have hD : chamferRadicand ε d = d ^ 2 := by simp [chamferRadicand,ht]
  change (p.1 + p.2 - Real.sqrt (chamferRadicand ε d)) / 2 = _
  rw [hD, Real.sqrt_sq_eq_abs]
  rcases le_total p.1 p.2 with h₁ | h₂
  · rw [min_eq_left h₁,abs_of_nonpos (sub_nonpos.2 h₁)]
    ring
  · rw [min_eq_right h₂,abs_of_nonneg (sub_nonneg.2 h₂)]
    ring

theorem chamfer_translate (ε t : ℝ) (p : ℝ × ℝ) :
    chamfer ε (p.1 + t,p.2 + t) = chamfer ε p + t := by
  unfold chamfer
  simp only [add_sub_add_right_eq_sub]
  ring

/-- Prescribed regular germ: in the inward diagonal direction the derivative
is exactly one, including every junction with an unchanged face. -/
theorem chamfer_inward_derivative {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    fderiv ℝ (chamfer ε) p (1,1) = 1 := by
  have hline : HasDerivAt (fun t : ℝ => (p.1 + t,p.2 + t)) (1,1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk
      ((hasDerivAt_id (0 : ℝ)).const_add p.2)
  have hm : HasDerivAt (fun t : ℝ => chamfer ε (p.1 + t,p.2 + t))
      (fderiv ℝ (chamfer ε) p (1,1)) 0 := by
    have hp := ((chamfer_smooth hε).differentiable (by simp) p).hasFDerivAt
    exact hp.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hn : HasDerivAt (fun t : ℝ => chamfer ε (p.1 + t,p.2 + t)) 1 0 := by
    have he : (fun t : ℝ => chamfer ε (p.1 + t,p.2 + t)) =
        (fun t : ℝ => chamfer ε p + id t) := funext fun t => chamfer_translate ε t p
    rw [he]
    exact (hasDerivAt_id (0 : ℝ)).const_add (chamfer ε p)
  exact hm.unique hn

/-- An inward rounding agrees with the original quadrant off the small
corner square. On the open region of separation it retains the exact
original single-face defining germ. -/
theorem chamfer_quadrant {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ)
    (hp : 2 * ε ≤ p.1 ∨ 2 * ε ≤ p.2) :
    0 ≤ chamfer ε p ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  constructor
  · intro h
    exact ⟨h.trans (chamfer_le_depths ε p).1,h.trans (chamfer_le_depths ε p).2⟩
  · rintro ⟨ha,hb⟩
    by_cases hd : ε ≤ |p.1 - p.2|
    · rw [chamfer_eq_min hε p hd]
      exact le_min ha hb
    · have h₁ : p.1 - p.2 ≤ |p.1 - p.2| := le_abs_self _
      have h₂ : -(p.1 - p.2) ≤ |p.1 - p.2| := neg_le_abs _
      have hmin : ε ≤ min p.1 p.2 := by
        rcases hp with hp | hp <;> exact le_min (by linarith) (by linarith)
      exact le_trans (by linarith) (min_sub_le_chamfer hε.le p)

theorem chamfer_local {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (chamfer ε) ∧
    (∀ p, fderiv ℝ (chamfer ε) p (1,1) = 1) ∧
    chamfer ε (0,0) < 0 ∧
    (∀ p, 0 ≤ chamfer ε p → 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
    (∀ p, (2 * ε ≤ p.1 ∨ 2 * ε ≤ p.2) →
      (0 ≤ chamfer ε p ↔ 0 ≤ p.1 ∧ 0 ≤ p.2)) ∧
    (∀ p, ε ≤ |p.1 - p.2| → chamfer ε p = min p.1 p.2) := by
  refine ⟨chamfer_smooth hε,chamfer_inward_derivative hε,?_,?_,
    chamfer_quadrant hε,chamfer_eq_min hε⟩
  · have hh := Real.sqrt_pos.2 (chamferRadicand_pos hε 0)
    change (0 + 0 - Real.sqrt (chamferRadicand ε (0 - 0))) / 2 < 0
    simp only [sub_self,add_zero,zero_sub]
    linarith
  · intro p h
    exact ⟨h.trans (chamfer_le_depths ε p).1,h.trans (chamfer_le_depths ε p).2⟩

end Poincare4D.H2F
