import TransitionCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3CornerChartTransition
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly

/-- Both actual producer outputs, all prior geometry retained, with compatible
smooth transitions and exactly the same original descended map. -/
theorem chartTransitionTarget_holds : chartTransitionTarget := by
  intro T hT w hs
  obtain ⟨fnew,ψnew,hn⟩ := ActualC3CornerSourceChart.sourceChartTarget_holds T w hs
  obtain ⟨fold,ψold,ho⟩ := originalDiskNativeTarget_holds T hT w
  have hn' : NewChartData T w fnew ψnew := hn
  have ho' : OldChartData T hT w fold ψold := ho
  exact ⟨fnew,ψnew,fold,ψold,hn',ho',
    maps_eq_of_original_gluing hn'.2.1 ho'.2.1,
    actual_chartTransitionData hs hn' ho'⟩

theorem chartTransition_exact : chartTransitionTarget :=
  chartTransitionRawConsumer chartTransitionTarget_holds

end Poincare4D.ActualC3CornerChartTransition

#print axioms Poincare4D.ActualC3CornerChartTransition.chartTransitionTarget_holds
#print axioms Poincare4D.ActualC3CornerChartTransition.chartTransition_exact
