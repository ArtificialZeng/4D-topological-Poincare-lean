import LoopRatioTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical unitInterval
namespace Poincare4D.ActualLoopRatioWinding
open ActualIntegerFramingObstruction ActualWindingTwistAdditivity

/-- The frozen five-clause target, proved for the actual pointwise NEW/OLD
complex quotient loop. The winding clause is obtained by applying the existing
chosen-lift product theorem to the genuine continuous-map identity
`loopProduct (loopQuotient c' c) c = c'`; no inverse loop, new lift, division
success hypothesis or redefined winding is introduced. The constant-loop clause
is the already-proved `integerWinding_const`. -/
theorem loopRatioWindingTarget_holds : loopRatioWindingTarget := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c' c u
    rfl
  · intro c' c
    have h : loopProduct (loopQuotient c' c) c = c' := by
      apply ContinuousMap.ext
      intro u
      apply Subtype.ext
      change (c' u).val / (c u).val * (c u).val = (c' u).val
      exact div_mul_cancel₀ _ (c u).property
    have hw := integerWinding_loopProduct (loopQuotient c' c) c
    rw [h] at hw
    linarith
  · intro c
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    change (c u).val / (c u).val = (1 : ℂ)
    exact div_self (c u).property
  · intro a
    exact ActualFramingCoordinateNaturality.integerWinding_const a
  · intro c' c u h
    change (c' u).val / (c u).val = (1 : ℂ)
    rw [show (c' u).val = (c u).val from congrArg Subtype.val h]
    exact div_self (c u).property

end Poincare4D.ActualLoopRatioWinding
