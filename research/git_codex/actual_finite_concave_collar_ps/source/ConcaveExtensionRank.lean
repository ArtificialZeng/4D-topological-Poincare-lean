import ConcaveCoordinateRank

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteConcaveCollarPS
open Set Metric Topology GlobalSelfPlumbing LocalPlumbingInwardCollar
open scoped ContDiff

theorem radii_agrees (b : Bool) (p : E) (h : onPiece b p) :
    radii b p.1 = (firstRadius normalRadius p.1.2 p.1.1,secondRadius normalRadius p.1.2 p.1.1) := by
  cases b
  · change p.1.1 ≤ 0 at h
    simp [radii,firstRadius,secondRadius,lowerRadius,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · change 0 ≤ p.1.1 at h
    simp [radii,firstRadius,secondRadius,lowerRadius,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

theorem extension_agrees (c d : ℝ) (b : Bool) (p : E) (h : onPiece b p) :
    extension c d b p = physical c d p := by
  simp only [extension,physical,radii_agrees b p h]

theorem extension_eq (c d : ℝ) (b : Bool) :
    extension c d b = ActualFiniteOuterCornerPS.polar ∘ coordinate c d b := rfl

theorem extension_contDiff (c d : ℝ) (b : Bool) : ContDiff ℝ ∞ (extension c d b) :=
  ActualFiniteOuterCornerPS.polar_contDiff.comp (coordinate_contDiff c d b)

theorem coordinate_radii_pos (c d : ℝ) (b : Bool) (p : domain) (hp : onPiece b (raw p.val)) :
    0 < (coordinate c d b (raw p.val)).1.1 ∧ 0 < (coordinate c d b (raw p.val)).1.2 := by
  have hh := radii_bounds (by norm_num : 0 < normalRadius) (parameters c d p)
  simp only [coordinate,radii_agrees b (raw p.val) hp]
  exact ⟨hh.1,hh.2.1⟩

theorem extension_derivative_injective (c d : ℝ) (b : Bool) (p : domain) (hp : onPiece b (raw p.val)) :
    Function.Injective (fderiv ℝ (extension c d b) (raw p.val)) := by
  have hr := coordinate_radii_pos c d b p hp
  have ht : 1+(raw p.val).1.2 ≠ 0 := by have hh := p.val.1.property; change 1+p.val.1.val.2 ≠ 0; linarith
  rw [extension_eq,fderiv_comp _ (ActualFiniteOuterCornerPS.polar_contDiff.differentiable (by simp) _)
    ((coordinate_contDiff c d b).differentiable (by simp) _)]
  exact (ActualFiniteOuterCornerPS.polar_derivative_injective _ hr.1.ne' hr.2.ne').comp
    (coordinate_derivative_injective c d b (raw p.val) ht)

end Poincare4D.ActualFiniteConcaveCollarPS
