import OriginalIncomingOrientationAssemblyCore
import IncomingPositivePhysicalChangesMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientationAssembly

/-- ONLY the original T/hT/w input. The actual positive physical family is
SUPPLIED, not assumed; native atlas and orientation type are the original ones. -/
theorem originalIncomingOrientationTarget_holds :
    ActualOriginalIncomingOrientation.originalIncomingOrientationTarget :=
  originalIncomingOrientationFromPhysicalTarget_holds
    ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget_holds

end Poincare4D.ActualOriginalIncomingOrientationAssembly
#print axioms Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds
