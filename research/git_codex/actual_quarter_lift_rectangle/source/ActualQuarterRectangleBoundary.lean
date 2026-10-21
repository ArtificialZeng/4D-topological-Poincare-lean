import ActualQuarterLiftRectangle

/-! Exact original source-edge markings and a closed-cube model for the
actual quarter-lift prism used in marked boundary extension. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualQuarterLiftRectangle
open Complex Set Metric Topology
open Poincare4D.ActualPuncturedTorusQuadrant

@[simp] theorem radial_one (u : ℝ) : radial u 1 = upper u := by simp [radial]

theorem rectangle_lower_edge_iff (q : Square) :
    (rectangleHomeomorph q : ℂ).im = -(1 / 2) ↔ q.2.val = 1 ∧ q.1.val ≤ 1 / 2 := by
  constructor
  · intro h
    have hx := (rectangleHomeomorph q).property.2.1
    have hm : max (rectangleHomeomorph q : ℂ).re (-(rectangleHomeomorph q : ℂ).im) = 1 / 2 := by
      rw [h, neg_neg]; exact max_eq_right hx
    refine ⟨(rectangle_outer_iff q).mp hm, ?_⟩
    have he : radial q.1.val q.2.val * (1 - q.1.val) = 1 / 2 := by
      rw [rectangleHomeomorph_val, rayPoint_im] at h; linarith
    rw [rectangleHomeomorph_val, rayPoint_re] at hx
    have hc : q.1.val ≤ 1 - q.1.val := le_of_mul_le_mul_left (hx.trans_eq he.symm) (radial_pos _ q.2)
    linarith
  · rintro ⟨hv, hu⟩
    rw [rectangleHomeomorph_val, rayPoint_im, hv, radial_one]
    have hm : q.1.val ≤ 1 - q.1.val := by linarith
    have hn : 1 - q.1.val ≠ 0 := by linarith
    rw [upper, rayMax, max_eq_right hm, div_mul_cancel₀ _ hn]

theorem rectangle_upper_edge_iff (q : Square) :
    (rectangleHomeomorph q : ℂ).re = 1 / 2 ↔ q.2.val = 1 ∧ 1 / 2 ≤ q.1.val := by
  constructor
  · intro h
    have hy := (rectangleHomeomorph q).property.2.2.1
    have hm : max (rectangleHomeomorph q : ℂ).re (-(rectangleHomeomorph q : ℂ).im) = 1 / 2 := by
      rw [h]; exact max_eq_left (by linarith)
    refine ⟨(rectangle_outer_iff q).mp hm, ?_⟩
    have he : radial q.1.val q.2.val * q.1.val = 1 / 2 := by
      simpa only [rectangleHomeomorph_val, rayPoint_re] using h
    rw [rectangleHomeomorph_val, rayPoint_im] at hy
    have hh : radial q.1.val q.2.val * (1 - q.1.val) ≤ radial q.1.val q.2.val * q.1.val := by linarith
    have hc := le_of_mul_le_mul_left hh (radial_pos _ q.2)
    linarith
  · rintro ⟨hv, hu⟩
    rw [rectangleHomeomorph_val, rayPoint_re, hv, radial_one]
    have hm : 1 - q.1.val ≤ q.1.val := by linarith
    have hn : q.1.val ≠ 0 := by linarith
    rw [upper, rayMax, max_eq_left hm, div_mul_cancel₀ _ hn]

theorem rectangle_corner_left (q : Square) (hu : q.1.val = 0) (hv : q.2.val = 1) :
    (rectangleHomeomorph q : ℂ) = -(1 / 2 : ℂ) * I := by
  rw [rectangleHomeomorph_val, hu, hv, radial_one]
  norm_num [rayPoint, direction, upper, rayMax]

theorem rectangle_corner_middle (q : Square) (hu : q.1.val = 1 / 2) (hv : q.2.val = 1) :
    (rectangleHomeomorph q : ℂ) = (1 / 2 : ℂ) - (1 / 2 : ℂ) * I := by
  rw [rectangleHomeomorph_val, hu, hv, radial_one]
  norm_num [rayPoint, direction, upper, rayMax]

theorem rectangle_corner_right (q : Square) (hu : q.1.val = 1) (hv : q.2.val = 1) :
    (rectangleHomeomorph q : ℂ) = (1 / 2 : ℂ) := by
  rw [rectangleHomeomorph_val, hu, hv, radial_one]
  norm_num [rayPoint, direction, upper, rayMax]

theorem rectangle_outer_edges_iff (q : Square) :
    ((rectangleHomeomorph q : ℂ).re = 1 / 2 ∨ (rectangleHomeomorph q : ℂ).im = -(1 / 2)) ↔
      q.2.val = 1 := by
  rw [rectangle_upper_edge_iff, rectangle_lower_edge_iff]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total (1 / 2 : ℝ) q.1.val with hu | hu
    · exact Or.inl ⟨h, hu⟩
    · exact Or.inr ⟨h, hu⟩

def sourceEdge (w : quarterLift) : Prop :=
  ‖(w : ℂ)‖ = 1 / 40 ∨ (w : ℂ).re = 0 ∨ (w : ℂ).im = 0 ∨
    (w : ℂ).re = 1 / 2 ∨ (w : ℂ).im = -(1 / 2)

theorem rectangle_source_edge_iff (q : Square) :
    sourceEdge (rectangleHomeomorph q) ↔
      q.1.val = 0 ∨ q.1.val = 1 ∨ q.2.val = 0 ∨ q.2.val = 1 := by
  unfold sourceEdge
  rw [rectangle_inner_iff, rectangle_left_iff, rectangle_right_iff]
  have h := rectangle_outer_edges_iff q
  tauto

abbrev Cube := Square × J

def prismHomeomorph : Cube ≃ₜ quarterLift × J :=
  rectangleHomeomorph.prodCongr (Homeomorph.refl J)

theorem prismHomeomorph_apply (q : Cube) :
    prismHomeomorph q = (rectangleHomeomorph q.1, q.2) := rfl

theorem prism_marked_boundary_iff (q : Cube) :
    (sourceEdge (prismHomeomorph q).1 ∨ (prismHomeomorph q).2.val = 0 ∨
      (prismHomeomorph q).2.val = 1) ↔
    (q.1.1.val = 0 ∨ q.1.1.val = 1 ∨ q.1.2.val = 0 ∨ q.1.2.val = 1 ∨
      q.2.val = 0 ∨ q.2.val = 1) := by
  change (sourceEdge (rectangleHomeomorph q.1) ∨ q.2.val = 0 ∨ q.2.val = 1) ↔ _
  rw [rectangle_source_edge_iff]
  tauto

end Poincare4D.ActualQuarterLiftRectangle
