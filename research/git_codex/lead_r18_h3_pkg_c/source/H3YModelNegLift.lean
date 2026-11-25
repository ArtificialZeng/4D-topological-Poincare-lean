import H3YModelNegDomains
import Mathlib.Tactic.FinCases

/-! # H3YModelNegLift — Coordinate constructor `mk4` and planar boxes `Bbox`/`Qx2`/`Qx3`/`Qquad` (MODEL) -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

private theorem conv_ltL {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1]; linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx hap
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by linear_combination c * hab
    linarith

private theorem conv_gtL {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  have h := conv_ltL ha hb hab (neg_lt_neg hx) (neg_lt_neg hy); linarith

def mk4 (p q : ℝ × ℝ) : Fin 4 → ℝ := ![p.1, p.2, q.1, q.2]

theorem continuous_mk4 {X : Type*} [TopologicalSpace X] {f g : X → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => mk4 (f x) (g x)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst.comp hf
  · exact continuous_snd.comp hf
  · exact continuous_fst.comp hg
  · exact continuous_snd.comp hg

theorem mk4_eq_self (x : Fin 4 → ℝ) : mk4 (x 0, x 1) (x 2, x 3) = x := by
  ext i; fin_cases i <;> rfl

def Bbox : Set (ℝ × ℝ) := {q | |q.1| < 3 / 8 ∧ |q.2| < 3 / 8}
def Qx2 (lo hi : ℝ) : Set (ℝ × ℝ) := {q | lo < q.1 ∧ q.1 < hi ∧ |q.2| < 3 / 8}
def Qx3 (lo hi : ℝ) : Set (ℝ × ℝ) := {q | |q.1| < 3 / 8 ∧ lo < q.2 ∧ q.2 < hi}
def Qquad (s2 s3 : ℝ) : Set (ℝ × ℝ) := {q | 0 < s2 * q.1 ∧ |q.1| < 3 / 8 ∧ 0 < s3 * q.2 ∧ |q.2| < 3 / 8}

theorem isOpen_Bbox : IsOpen Bbox :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

theorem convex_Bbox : Convex ℝ Bbox := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · change |a * x.1 + b * y.1| < 3 / 8
    calc |a * x.1 + b * y.1| ≤ a * |x.1| + b * |y.1| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.1) (b * y.1)
      _ < 3 / 8 := conv_ltL ha hb hab hx.1 hy.1
  · change |a * x.2 + b * y.2| < 3 / 8
    calc |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.2) (b * y.2)
      _ < 3 / 8 := conv_ltL ha hb hab hx.2 hy.2

theorem convex_Ioo_prod {a1 b1 a2 b2 : ℝ} :
    Convex ℝ ({q : ℝ × ℝ | a1 < q.1 ∧ q.1 < b1 ∧ a2 < q.2 ∧ q.2 < b2}) := by
  intro x hx y hy a b ha hb hab
  exact ⟨conv_gtL ha hb hab hx.1 hy.1, conv_ltL ha hb hab hx.2.1 hy.2.1,
    conv_gtL ha hb hab hx.2.2.1 hy.2.2.1, conv_ltL ha hb hab hx.2.2.2 hy.2.2.2⟩

end Poincare4D.H3Y.Model
