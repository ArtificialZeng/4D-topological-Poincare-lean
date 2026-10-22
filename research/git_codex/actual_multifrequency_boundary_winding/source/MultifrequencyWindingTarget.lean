import SourcePowerCore
import IntegerFrequencyQuotientTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.ActualMultifrequencyBoundaryWinding
open ActualIntegerFramingObstruction ActualWindingSourcePower
open ActualIntegerFrequencyQuotient
open EndpointFlatTwistStrip

def radius (z : Circle) : ℝ := Real.sqrt (1 + (z : ℂ).im ^ 2 / 4)
def denominator (z : Circle) : ℝ := radius z * (radius z - (z : ℂ).im / 2)
def reading (z : Circle) : ℂ := Complex.equivRealProdCLM.symm
  (-(z : ℂ).im * (z : ℂ).re / denominator z,
   -1 + (z : ℂ).im ^ 2 / denominator z)

/-- Actual universal loop and ALL integer source powers. No nonzero-loop,
argument, degree, native quotient success or homotopy is supplied as input. -/
def multifrequencyBoundaryWindingTarget : Prop :=
  (∀ z : Circle, 0 < denominator z ∧ reading z ≠ 0) ∧ Continuous reading ∧
  ∃ R : C(Circle, Punctured),
    (∀ z, (R z : ℂ) = reading z) ∧ integerWinding R = -1 ∧
    (∀ m : ℤ, integerWinding (R.comp (sourcePower m)) = -m) ∧
    ∀ (m : ℤ) (u : ℝ),
      (R ((Circle.exp (2 * Real.pi * flatTime u)) ^ m) : ℂ) = bottomReading m u
end Poincare4D.ActualMultifrequencyBoundaryWinding
#print Poincare4D.ActualMultifrequencyBoundaryWinding.multifrequencyBoundaryWindingTarget
