import ModelFiveDCollarTarget
import MobiusCollar

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualModelFiveDCollarProof

/-- **`modelFiveDCollarTarget`, PROVED.** The literal frozen sets ARE the core's literal sets. -/
theorem modelFiveDCollarTarget_holds : Poincare4D.ActualModelFiveDCollar.modelFiveDCollarTarget :=
  fun Ω₀ h => exists_bicollar Ω₀ h

end Poincare4D.ActualModelFiveDCollarProof

#print axioms Poincare4D.ActualModelFiveDCollarProof.modelFiveDCollarTarget_holds
