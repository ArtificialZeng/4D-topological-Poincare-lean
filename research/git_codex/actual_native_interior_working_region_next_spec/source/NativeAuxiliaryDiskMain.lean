import NativeAuxiliaryDiskCore
import SourceSaturationMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.NativeInteriorWorkingRegion
/-- The actual source primitive is proved; no successful whole-source lift is input. -/
theorem nativeAuxiliaryDiskLiftTarget_holds : nativeAuxiliaryDiskLiftTarget :=
  nativeAuxiliaryDiskLift_of_sourceSaturation sourceSaturationTarget_holds
#print axioms nativeAuxiliaryDiskLiftTarget_holds
end Poincare4D.NativeInteriorWorkingRegion
