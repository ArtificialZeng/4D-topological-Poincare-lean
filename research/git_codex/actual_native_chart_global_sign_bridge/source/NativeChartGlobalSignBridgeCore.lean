import NativeChartGlobalSignBridgeGauge
import NativeChartGlobalSignBridgeDictionary

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeChartGlobalSignBridge

/-- The exact whole raw: genuine chart/global orientation only; unit, true
computed-gauge locality and actual sphere/plane derivative dictionary supplied. -/
theorem nativeChartGlobalSignBridgeTarget_holds : nativeChartGlobalSignBridgeTarget := by
  intro X _ _ _ _ oX c
  refine ⟨?_,actual_gauge_locallyConstant oX c,?_⟩
  · intro x
    exact actualChartOrientationGauge_unit oX c x.val x.property
  · intro S g p y h hc u w
    exact actual_global_coefficient_dictionary oX c S g p y h hc u w

end Poincare4D.ActualNativeChartGlobalSignBridge
#print axioms Poincare4D.ActualNativeChartGlobalSignBridge.nativeChartGlobalSignBridgeTarget_holds
