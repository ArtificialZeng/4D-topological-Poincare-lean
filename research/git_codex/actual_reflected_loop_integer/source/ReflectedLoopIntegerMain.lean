import ReflectedLoopIntegerCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualReflectedLoopInteger
open ActualIntegerFramingObstruction

theorem reflectedLoopIntegerTarget_holds : reflectedLoopIntegerTarget := by
  intro c D
  obtain ⟨E⟩ := integerLoopTarget_holds (reflectedNormalizedLoop c)
  exact ⟨E,reflected_value D E⟩

end Poincare4D.ActualReflectedLoopInteger
#print axioms Poincare4D.ActualReflectedLoopInteger.reflectedLoopIntegerTarget_holds
