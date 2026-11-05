import NormalizedDiskReadCore
import AllStrataLocalTwoPairMain

noncomputable section
set_option autoImplicit false
open Function
open scoped Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology ActualOriginalTwoCoreRelativeRead

/-- Exact fixed normalized disk-read primitive/value calibration, independent
of every original F and valid when its interior index-two family is empty. -/
theorem actual_normalized_closed_disk_read : normalizedClosedDiskReadTarget :=
  normalizedClosedDiskReadTarget_holds

/-- Entire frozen normalization raw, with no chosen generator/value input. -/
theorem actual_normalized_closed_disk_read_literal :
  ∃ μ : integralRelativeHomology 2 sourceBoundary,
    Function.Bijective (fun n : ℤ => n • μ) ∧
      closedDiskRelativeRead μ=targetGenerator := actual_normalized_closed_disk_read

/-- Both genuine components of R2: independent fixed-disk normalization and
ALL original-strata local H2 pair models. This adds no new mathematical input. -/
theorem actual_all_strata_local_two_models :
    normalizedClosedDiskReadTarget ∧ allStrataLocalTwoPairTarget :=
  ⟨actual_normalized_closed_disk_read,actual_all_strata_local_two_pair⟩

#print axioms actual_normalized_closed_disk_read
#print axioms actual_normalized_closed_disk_read_literal
#print axioms actual_all_strata_local_two_models
end Poincare4D.ActualAllStrataLocalTwoPair
