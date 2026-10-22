import BoundaryTrace
import IntervalArgumentCore
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualRectangleBoundaryClock
open ActualIntegerFramingObstruction RectangleRadialExcision
open EndpointFlatTwistStrip

def clockValue (q : frontier rectangle) : Circle :=
  if q.val.im=0 then Circle.exp (2*Real.pi*flatTime q.val.re) else 1

/-- Literal original rectangle clock, followed by the actual radial parametrization. -/
def rectangleClockTarget : Prop :=
  ∃ κ : C(frontier rectangle,Circle),
    (∀ q, κ q=clockValue q) ∧
    ∀ (τ:ℝ), 0<τ → τ<1 →
    ∀ (b:Circle ≃ₜ frontier rectangle),
      (∀ z,(b z).val=boundaryPoint τ z) →
      integerWinding (phaseInclusion.comp (κ.comp ⟨b,b.continuous⟩))=1
#print axioms rectangleClockTarget
end Poincare4D.ActualRectangleBoundaryClock
