import NegativeNativeCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3NegativeNativeReadout

theorem negativeNativeTarget_holds : negativeNativeTarget :=
  ⟨isOpen_readoutRect, center_mem_readoutRect, fun T w hk =>
    ⟨readoutIndex T w hk, readoutShift T w, fun _ hx => readout_explicit T w hk hx⟩⟩

/-- Exact frozen consumer with all geometric suppliers discharged. -/
theorem negativeNative_exact_consumer : negativeNativeTarget := negativeNativeTarget_holds

end Poincare4D.ActualC3NegativeNativeReadout
#print axioms Poincare4D.ActualC3NegativeNativeReadout.negativeNativeTarget_holds
#print axioms Poincare4D.ActualC3NegativeNativeReadout.negativeNative_exact_consumer
