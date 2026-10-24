import RelativeAnnularFullFeetCore
import NativeAnnularFullDisk

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeAnnularFullFeet

/-- All actual full-disk data are supplied. The same ambient isotopy has small
ENTIRE fixed normal end feet and clears the ENTIRE closed thickened annuli. -/
theorem relativeAnnularFullFeetTarget_holds : relativeAnnularFullFeetTarget :=
  fullFeet_of_actual_fullBand ActualNativeAnnularFullDiskProof.nativeAnnularFullDiskTarget_holds

theorem exact_consumer : relativeAnnularFullFeetTarget := exactRaw relativeAnnularFullFeetTarget_holds

end Poincare4D.ActualRelativeAnnularFullFeet
