import RoundExitGermMain

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff Classical unitInterval
namespace Poincare4D.ActualRoundExitGerm
open WholeWhitneyCollar ActualCollarImmersionBridge ActualRoundLensSource
open CoreReembedding.CleanDiskExitArc

theorem actual_round_exit_source :
  (-Complex.I) ∈ sphere (0 : ℂ) 1 ∧
  (-Complex.I) ∉ roundCorners ∧
  ContDiff ℝ ∞ lowerExitTime ∧
  lowerExitTime 0 = 1/2 ∧
  HasDerivAt lowerExitTime (1/2) 0 ∧
  ∀ u : ℝ, |u| < Real.pi/4 →
    lowerExitTime u ∈ Ioo (0 : ℝ) 1 ∧
    boundaryCurve (-Complex.I) u ∈ sphere (0 : ℂ) 1 ∧
    boundaryCurve (-Complex.I) u ∉ roundCorners ∧
    roundLensFormula (boundaryCurve (-Complex.I) u) = diam (lowerExitTime u) :=
  roundExitSourceTarget_holds

theorem actual_round_exit_composition :
  ∀ (X : Type*) (α : ℂ → Plane) (β : ℂ → X) (a : ℝ → X),
    EqOn α roundLensFormula (closedBall (0 : ℂ) 1) →
    (∀ t : unitInterval, β (planeCoordinates.symm (diam t)) = a t) →
    (∀ u : ℝ, |u| < Real.pi/4 →
      (β ∘ planeCoordinates.symm ∘ α) (boundaryCurve (-Complex.I) u) = a (lowerExitTime u)) ∧
    ∀ᶠ u : ℝ in 𝓝 0,
      (fun z : ℂ => a (lowerExitTime z.re)) (u : ℂ) =
        (β ∘ planeCoordinates.symm ∘ α) (boundaryCurve (-Complex.I) u) :=
  roundExitCompositionTarget_holds

end Poincare4D.ActualRoundExitGerm
#print axioms Poincare4D.ActualRoundExitGerm.actual_round_exit_source
#print axioms Poincare4D.ActualRoundExitGerm.actual_round_exit_composition
