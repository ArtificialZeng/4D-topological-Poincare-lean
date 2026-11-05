import NormalizedDiskReadGeometry

noncomputable section
set_option autoImplicit false
open Function
open scoped Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology ActualOriginalTwoCoreRelativeRead

/-- Exact independent R2 calibration, with the fixed ACTUAL disk read and
fixed genuine canonical target. No generator/iso/value is a caller input. -/
def normalizedClosedDiskReadTarget : Prop :=
  ∃ μ : integralRelativeHomology 2 sourceBoundary,
    Function.Bijective (fun n : ℤ => n • μ) ∧
      closedDiskRelativeRead μ=targetGenerator

#print axioms normalizedClosedDiskReadTarget
end Poincare4D.ActualAllStrataLocalTwoPair
