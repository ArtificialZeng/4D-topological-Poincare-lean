import NativeCancelInterpolation

/-! A precise limitation of the existing interpolation formula. This does
not refute the current raw cancellation target, which has no end-fixing clause. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
open NativeCancelInterpolation

/-- Even with total old travel time s+t=L, the existing interpolation can
alter the old height. Both arguments lie beyond its collar cutoffs. -/
theorem existing_interpolation_unmodified_time_example :
    Interp.interpolation 10 1 7 3=(17:ℝ)/5 := by
  rw [Interp.interpolation,
    Interp.lam_eq_zero (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)≤3),
    Interp.lam_eq_zero (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)≤7)]
  norm_num [Interp.bridge]

theorem existing_interpolation_not_identity_on_unmodified_time :
    (7:ℝ)+3=10 ∧ Interp.interpolation 10 1 7 3≠3 := by
  constructor
  · norm_num
  · rw [existing_interpolation_unmodified_time_example]
    norm_num

#print axioms existing_interpolation_not_identity_on_unmodified_time
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
