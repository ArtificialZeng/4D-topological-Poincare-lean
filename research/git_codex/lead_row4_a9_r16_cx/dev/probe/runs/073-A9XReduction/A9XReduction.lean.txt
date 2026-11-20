import A9XFamilyWindows
import A9XAssembly

set_option autoImplicit false
namespace Poincare4D.A9X
open Thm51Rows34.R2 Row4Design

/-- The accepted global move supplies transverse incidences once the
native family problem and the normalization of its coefficients are supplied. -/
theorem torusCompressionBridgeTarget_of_nativeFamily
    (hA : roundedAtlasTarget) (hP : nativeFamilyCoefficientTarget) :
    torusCompressionBridgeTarget :=
  torusCompressionBridgeTarget_of_rounding hA (commonPairedPositionTarget_of_family hP)

/-- Conditional endpoint at the exact frozen type. All input propositions
remain named open geometry or coefficient obligations. -/
theorem a9Target_of_nativeFamily (hG : compatibleNativeCoreTorusTarget)
    (hA : roundedAtlasTarget) (hP : nativeFamilyCoefficientTarget) : a9Target :=
  a9Target_of_compressionBridge hG (torusCompressionBridgeTarget_of_nativeFamily hA hP)

end Poincare4D.A9X
