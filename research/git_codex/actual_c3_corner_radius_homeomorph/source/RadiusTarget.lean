import CornerTarget

/-! Exact source-coordinate repair of the original C3 radius formula.
The forward map is imported unchanged; this contract asserts a homeomorphism,
not differentiability of the original clipped parametrization.
Consumer: the original-disk chart across r = 1/8. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3CornerRadiusHomeomorph
open Set Topology
open ActualC3CornerFormula (cornerRadii)

def radiusSource : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ x.1 < 1 / 4 ∧ 0 < x.2 ∧ x.2 < 1 / 4}

def radiusTarget : Set (ℝ × ℝ) :=
  {y | 3 / 32 < min y.1 y.2 ∧ min y.1 y.2 < 1 / 8 ∧ max y.1 y.2 < 1 / 4}

def radiusInverse (y : ℝ × ℝ) : ℝ × ℝ :=
  (1 - 8 * min y.1 y.2,
   1 / 8 + (y.2 - y.1) / (2 - 8 * min y.1 y.2))

def radiusHomeomorphTarget : Prop :=
  IsOpen radiusSource ∧ IsOpen radiusTarget ∧
  radiusSource.Nonempty ∧ radiusTarget.Nonempty ∧
  ∃ e : radiusSource ≃ₜ radiusTarget,
    (∀ x, (e x : ℝ × ℝ) = cornerRadii x) ∧
    (∀ y, (e.symm y : ℝ × ℝ) = radiusInverse y)

theorem radiusSource_witness : (1 / 8, 1 / 8) ∈ radiusSource := by
  norm_num [radiusSource]

theorem radiusTarget_witness : (7 / 64, 7 / 64) ∈ radiusTarget := by
  norm_num [radiusTarget]

theorem radiusHomeomorphRawConsumer
    (h : radiusHomeomorphTarget) : radiusHomeomorphTarget := h

end Poincare4D.ActualC3CornerRadiusHomeomorph
