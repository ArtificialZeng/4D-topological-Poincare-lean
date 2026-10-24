import OriginalOutsideSeamNativeCore
import SeamHomeomorphMain
import C3OutsideTimeZeroImmersion

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3OriginalOutsideSeamNative

/-- The exact original disk map is a native smooth immersion in its genuine
outside seam source chart, on BOTH sides of the actual time-zero gluing.
Both producer inputs of Core are supplied here by proved theorems. -/
theorem originalOutsideSeamNativeTarget_holds : originalOutsideSeamNativeTarget :=
  originalOutsideSeamNative_of_inputs
    ActualC3OutsideSeamHomeomorph.seamSourceChartTarget_holds
    ActualC3OutsideTimeZero.outsideSeamImmersionTarget_holds

theorem originalOutsideSeamNative_exact_consumer : originalOutsideSeamNativeTarget :=
  originalOutsideSeamNativeTarget_holds

end Poincare4D.ActualC3OriginalOutsideSeamNative
#print axioms Poincare4D.ActualC3OriginalOutsideSeamNative.originalOutsideSeamNativeTarget_holds
#print axioms Poincare4D.ActualC3OriginalOutsideSeamNative.originalOutsideSeamNative_exact_consumer
