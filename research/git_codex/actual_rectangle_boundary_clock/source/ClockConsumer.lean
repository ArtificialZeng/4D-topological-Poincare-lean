import ClockWinding
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualRectangleBoundaryClock
open ActualIntegerFramingObstruction RectangleRadialExcision EndpointFlatTwistStrip

/-- Expanded original raw target: the clock values and the radial parameter are fixed,
with no successful lift, degree, or favorable replacement source map assumed. -/
theorem rectangleClock_raw_consumer :
  ∃ κ : C(frontier rectangle,Circle),
    (∀ q, κ q=(if q.val.im=0 then Circle.exp (2*Real.pi*flatTime q.val.re) else 1)) ∧
    ∀ (τ:ℝ), 0<τ → τ<1 →
    ∀ (b:Circle ≃ₜ frontier rectangle),
      (∀ z,(b z).val=boundaryPoint τ z) →
      integerWinding (phaseInclusion.comp (κ.comp ⟨b,b.continuous⟩))=1 :=
  rectangleClockTarget_holds

#print axioms rectangleClock_raw_consumer
end Poincare4D.ActualRectangleBoundaryClock
