import WholeCollarTarget
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped ContDiff Classical
namespace Poincare4D.ActualRoundLensSource
open WholeWhitneyCollar

/-- Explicit original polynomial lens coordinates on the closed unit disk. -/
def roundLensFormula (z : ℂ) : Plane :=
  ((1+z.re)/2, (1-z.re^2 + z.im * Real.sqrt (1-z.re^2))/8)

def roundCorners : Set ℂ := {(-1 : ℂ),1}

/-- Exact continuous disk/lens comparison with its original pointwise formula.
No smoothness at the two corner points is asserted. -/
def roundLensHomeomorphTarget : Prop :=
  Continuous roundLensFormula ∧
  ∃ h : (closedBall (0:ℂ) 1) ≃ₜ Lens,
    (∀ z, (h z).val = roundLensFormula z.val) ∧
    (∀ z : closedBall (0:ℂ) 1,
      z.val ∈ ball (0:ℂ) 1 ↔ (h z).val ∈ interior lens)

/-- A genuine global source map, smooth away from precisely two permitted
exceptional points, that agrees with the actual formula on the WHOLE disk and
on an open germ at every noncorner disk point. This is needed by existing
clearing, whose smoothness premise is global outside a finite set. -/
def roundLensSmoothSourceTarget : Prop :=
  ∃ α : ℂ → Plane, Continuous α ∧
    ContDiffOn ℝ ∞ α roundCornersᶜ ∧
    EqOn α roundLensFormula (closedBall (0:ℂ) 1) ∧
    (∀ z ∈ closedBall (0:ℂ) 1, z ∉ roundCorners →
      Injective (fderiv ℝ α z) ∧
      ∃ V : Set ℂ, IsOpen V ∧ z∈V ∧ EqOn α roundLensFormula V)

end Poincare4D.ActualRoundLensSource
