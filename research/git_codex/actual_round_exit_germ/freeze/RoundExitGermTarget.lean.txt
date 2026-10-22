import RoundLensSourceTarget
import OriginalMixedPositionTarget
import CleanDiskExitArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff Classical unitInterval
namespace Poincare4D.ActualRoundExitGerm
open WholeWhitneyCollar ActualCollarImmersionBridge ActualRoundLensSource
open CoreReembedding.CleanDiskExitArc

/-- The actual original lower-edge parameter induced by the unit-circle clock. -/
def lowerExitTime (u : ℝ) : ℝ := (1 + Real.sin u) / 2

/-- Explicit source statement, without any ambient exit data or successful
boundary matching as input. Only a noncorner arc of the actual circle is used. -/
def roundExitSourceTarget : Prop :=
  (-Complex.I) ∈ sphere (0 : ℂ) 1 ∧
  (-Complex.I) ∉ roundCorners ∧
  ContDiff ℝ ∞ lowerExitTime ∧
  lowerExitTime 0 = 1/2 ∧
  HasDerivAt lowerExitTime (1/2) 0 ∧
  ∀ u : ℝ, |u| < Real.pi/4 →
    lowerExitTime u ∈ Ioo (0 : ℝ) 1 ∧
    boundaryCurve (-Complex.I) u ∈ sphere (0 : ℂ) 1 ∧
    boundaryCurve (-Complex.I) u ∉ roundCorners ∧
    roundLensFormula (boundaryCurve (-Complex.I) u) = diam (lowerExitTime u)

/-- Literal composition needed by ExitData.boundary. Alpha is the genuine
whole-closed-disk source comparison; beta has the original lower-edge values.
The final equality has the actual circle clock, not a setwise boundary claim. -/
def roundExitCompositionTarget : Prop :=
  ∀ (X : Type*) (α : ℂ → Plane) (β : ℂ → X) (a : ℝ → X),
    EqOn α roundLensFormula (closedBall (0 : ℂ) 1) →
    (∀ t : unitInterval, β (planeCoordinates.symm (diam t)) = a t) →
    (∀ u : ℝ, |u| < Real.pi/4 →
      (β ∘ planeCoordinates.symm ∘ α) (boundaryCurve (-Complex.I) u) = a (lowerExitTime u)) ∧
    ∀ᶠ u : ℝ in 𝓝 0,
      (fun z : ℂ => a (lowerExitTime z.re)) (u : ℂ) =
        (β ∘ planeCoordinates.symm ∘ α) (boundaryCurve (-Complex.I) u)

end Poincare4D.ActualRoundExitGerm
