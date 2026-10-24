import ThirdCoreNativeCoordinates

/-! Exact negative-crease differential obligation. The scalar B is arbitrary;
its differentiability and the two nonzero radii are primitive hypotheses.
No native-chart containment, global smoothing, framing or DET is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3SmoothCreaseRank
open Set Function

def creaseMap (B : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℂ × ℂ :=
  let a := y.1
  let q := y.2
  let z := B y
  let u : ℂ := Circle.exp (3 * Real.pi / 2 + q - z)
  (a • u, (a + (2 - 8 * a) * z) • u)

def actualAffine (x : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - x.1) / 8, x.2 - 1 / 8)

def creaseRankTarget : Prop :=
  (∀ (B : ℝ × ℝ → ℝ) (y : ℝ × ℝ),
    y.1 ≠ 0 → 2 - 8 * y.1 ≠ 0 → DifferentiableAt ℝ B y →
    DifferentiableAt ℝ (creaseMap B) y ∧
      Injective (fderiv ℝ (creaseMap B) y)) ∧
  (∀ x : ℝ × ℝ, Injective (fderiv ℝ actualAffine x)) ∧
  (∀ (B : ℝ × ℝ → ℝ) (x : ℝ × ℝ),
    (1 / 16 : ℝ) < x.1 → x.1 < 3 / 16 →
    DifferentiableAt ℝ B (actualAffine x) →
    DifferentiableAt ℝ (creaseMap B ∘ actualAffine) x ∧
      Injective (fderiv ℝ (creaseMap B ∘ actualAffine) x))

theorem actualAffine_center : actualAffine (1/8, 1/8) = (7/64, 0) := by
  norm_num [actualAffine]

theorem primitive_nonempty_witness :
    (1/16 : ℝ) < (1/8 : ℝ) ∧ (1/8 : ℝ) < 3/16 ∧
    (actualAffine (1/8,1/8)).1 ≠ 0 ∧
    2 - 8 * (actualAffine (1/8,1/8)).1 ≠ 0 ∧
    DifferentiableAt ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) (actualAffine (1/8,1/8)) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, differentiableAt_const 0⟩ <;>
    norm_num [actualAffine]

end Poincare4D.ActualC3SmoothCreaseRank
#print Poincare4D.ActualC3SmoothCreaseRank.creaseRankTarget
