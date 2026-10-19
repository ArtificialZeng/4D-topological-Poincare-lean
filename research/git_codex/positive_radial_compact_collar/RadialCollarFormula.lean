import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.PositiveRadialCompactCollar

/-- The two marked positive radii lie strictly below the fixed outer radius. -/
abbrev Parameters := {p : ℝ × ℝ × ℝ //
  0 < p.1 ∧ 0 < p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 < p.2.2}

namespace Parameters
def a (p : Parameters) : ℝ := p.val.1
def b (p : Parameters) : ℝ := p.val.2.1
def outer (p : Parameters) : ℝ := p.val.2.2
theorem a_pos (p : Parameters) : 0 < p.a := p.property.1
theorem b_pos (p : Parameters) : 0 < p.b := p.property.2.1
theorem a_lt_outer (p : Parameters) : p.a < p.outer := p.property.2.2.1
theorem b_lt_outer (p : Parameters) : p.b < p.outer := p.property.2.2.2
def swap (p : Parameters) : Parameters :=
  ⟨(p.b, p.a, p.outer), p.b_pos, p.a_pos, p.b_lt_outer, p.a_lt_outer⟩
@[simp] theorem swap_a (p : Parameters) : p.swap.a = p.b := rfl
@[simp] theorem swap_b (p : Parameters) : p.swap.b = p.a := rfl
@[simp] theorem swap_outer (p : Parameters) : p.swap.outer = p.outer := rfl
@[simp] theorem swap_swap (p : Parameters) : p.swap.swap = p := by
  apply Subtype.ext
  rfl
end Parameters

/-- The middle affine segment, from `(a,b)` to `(outer,outer)`. -/
def middle (p : Parameters) (r : ℝ) : ℝ :=
  p.b + (p.outer - p.b) / (p.outer - p.a) * (r - p.a)

/-- Linear at the origin, affine in the collar, and literally the identity
beyond the fixed outer radius. The real extension also facilitates continuity. -/
def radial (p : Parameters) (r : ℝ) : ℝ :=
  if r ≤ p.a then (p.b / p.a) * r
  else if r ≤ p.outer then middle p r else r

theorem inner_slope_pos (p : Parameters) : 0 < p.b / p.a :=
  div_pos p.b_pos p.a_pos

theorem middle_slope_pos (p : Parameters) :
    0 < (p.outer - p.b) / (p.outer - p.a) :=
  div_pos (sub_pos.mpr p.b_lt_outer) (sub_pos.mpr p.a_lt_outer)

@[simp] theorem inner_at_a (p : Parameters) : (p.b / p.a) * p.a = p.b :=
  div_mul_cancel₀ _ (ne_of_gt p.a_pos)

@[simp] theorem middle_at_a (p : Parameters) : middle p p.a = p.b := by
  simp [middle]

@[simp] theorem middle_at_outer (p : Parameters) : middle p p.outer = p.outer := by
  rw [middle, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr p.a_lt_outer))]
  ring

theorem middle_strictMono (p : Parameters) : StrictMono (middle p) := by
  intro x y hxy
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy p.a)
    (middle_slope_pos p)) p.b

theorem radial_le_b_iff (p : Parameters) (r : ℝ) : radial p r ≤ p.b ↔ r ≤ p.a := by
  by_cases ha : r ≤ p.a
  · simp only [radial, ha, ite_eq_left, iff_true]
    calc
      (p.b / p.a) * r ≤ (p.b / p.a) * p.a :=
        mul_le_mul_of_nonneg_left ha (le_of_lt (inner_slope_pos p))
      _ = p.b := inner_at_a p
  · have har : p.a < r := lt_of_not_ge ha
    simp only [radial, ha, iff_false]
    by_cases hL : r ≤ p.outer
    · rw [ite_eq_left hL]
      exact not_le.mpr (by simpa using middle_strictMono p har)
    · rw [ite_eq_right hL]
      exact not_le.mpr (p.b_lt_outer.trans (lt_of_not_ge hL))

@[simp] theorem radial_zero (p : Parameters) : radial p 0 = 0 := by
  simp [radial, le_of_lt p.a_pos]

theorem radial_nonneg (p : Parameters) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radial p r := by
  by_cases ha : r ≤ p.a
  · rw [radial, ite_eq_left ha]
    exact mul_nonneg (le_of_lt (inner_slope_pos p)) hr
  · have hb : p.b < radial p r := lt_of_not_ge (by
      simpa only [radial_le_b_iff] using ha)
    exact le_of_lt (p.b_pos.trans hb)

theorem radial_fixed (p : Parameters) {r : ℝ} (hr : p.outer ≤ r) : radial p r = r := by
  have ha : ¬ r ≤ p.a := not_le.mpr (p.a_lt_outer.trans_le hr)
  rw [radial, ite_eq_right ha]
  by_cases hL : r ≤ p.outer
  · have he : r = p.outer := le_antisymm hL hr
    subst r
    simp
  · rw [ite_eq_right hL]

theorem radial_swap_left (p : Parameters) (r : ℝ) :
    radial p.swap (radial p r) = r := by
  by_cases ha : r ≤ p.a
  · have hb : radial p r ≤ p.b := (radial_le_b_iff p r).mpr ha
    rw [radial, ite_eq_left (show radial p r ≤ p.swap.a from hb)]
    simp only [Parameters.swap_b, Parameters.swap_a, radial, ite_eq_left ha]
    field_simp [ne_of_gt p.a_pos, ne_of_gt p.b_pos]
  · have hb : ¬ radial p r ≤ p.b := by simpa only [radial_le_b_iff] using ha
    rw [radial, ite_eq_right (show ¬ radial p r ≤ p.swap.a from hb)]
    by_cases hL : r ≤ p.outer
    · have hm : middle p r ≤ p.outer := by
        simpa only [middle_at_outer] using (middle_strictMono p).monotone hL
      have he : radial p r = middle p r := by simp [radial, ha, hL]
      rw [he, ite_eq_left (show middle p r ≤ p.swap.outer from hm)]
      simp only [middle, Parameters.swap_b, Parameters.swap_a, Parameters.swap_outer]
      field_simp [ne_of_gt (sub_pos.mpr p.a_lt_outer), ne_of_gt (sub_pos.mpr p.b_lt_outer)]
      ring
    · have he : radial p r = r := by simp [radial, ha, hL]
      rw [he, ite_eq_right (show ¬r ≤ p.swap.outer from hL)]

theorem radial_swap_right (p : Parameters) (r : ℝ) :
    radial p (radial p.swap r) = r := by
  simpa only [Parameters.swap_swap] using radial_swap_left p.swap r

theorem radial_diagonal (p : Parameters) (hab : p.b = p.a) (r : ℝ) : radial p r = r := by
  unfold radial middle
  rw [hab]
  simp only [div_self (ne_of_gt p.a_pos)]
  rw [div_self (ne_of_gt (sub_pos.mpr p.a_lt_outer))]
  split_ifs <;> ring

end Poincare4D.PositiveRadialCompactCollar
