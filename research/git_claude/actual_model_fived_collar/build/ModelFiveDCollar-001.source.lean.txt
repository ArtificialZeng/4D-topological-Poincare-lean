import ModelFiveDCollarTarget
import MobiusCollar

/-!
# CL-ACTUAL-MODEL-FIVED-COLLAR: proof

Proves the frozen `Poincare4D.ActualModelFiveDCollar.modelFiveDCollarTarget` (integration `2e90a5c61`, target
`562fe2cb`).

The frozen sets ARE the core's literal sets, definitionally:
- `referenceIntermediateFrontier` is `modelFrontier`;
- `referenceMarkedFaces` is `modelFaces`;
- `modelLowerRegion` is `slab Base ∪ H2`.

So the target is exactly `MobiusCollar.exists_bicollar`: the explicit Möbius flow, its exact time function, and the
open five-dimensional two-sided collar of every given neighborhood of both whole marked faces.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualModelFiveDCollarProof

/-- **`modelFiveDCollarTarget`, PROVED.** -/
theorem modelFiveDCollarTarget_holds : Poincare4D.ActualModelFiveDCollar.modelFiveDCollarTarget :=
  fun Ω₀ h => exists_bicollar Ω₀ h

end Poincare4D.ActualModelFiveDCollarProof
