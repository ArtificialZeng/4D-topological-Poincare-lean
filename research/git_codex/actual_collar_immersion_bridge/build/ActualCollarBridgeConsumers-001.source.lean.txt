import RawActualGlobalExtensionConsumer
import RawActualCollarBridgeConsumer

set_option autoImplicit false
namespace Poincare4D.ActualCollarImmersionBridge

/-- Both frozen original-data contracts. The collar and interior filling
remain explicit upstream inputs; no global extension is assumed. -/
theorem actualCollarBridgeFinal :
    actualGlobalCollarExtensionTarget ∧ actualCollarImmersionBridgeTarget :=
  ⟨actualGlobalCollarExtensionTarget_holds,actualCollarImmersionBridgeTarget_holds⟩

end Poincare4D.ActualCollarImmersionBridge
#print axioms Poincare4D.ActualCollarImmersionBridge.actualCollarBridgeFinal
