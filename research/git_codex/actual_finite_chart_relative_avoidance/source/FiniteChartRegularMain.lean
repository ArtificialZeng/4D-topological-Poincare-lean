import ChartPieceTransport

noncomputable section
set_option autoImplicit false
universe u
namespace Poincare4D.ActualFiniteChartRelativeAvoidance
attribute [local instance] blockTopology
open Set Metric
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualSupportedTranslation ActualSupportedCutoffIsotopy

/-- The produced relative clearing ALSO supplies the coordinate regularity
needed for subsequent actual chart moves. No maintenance witness is an input. -/
theorem finiteChartRegularAvoidanceTarget_holds : finiteChartRegularAvoidanceTarget.{u} := by
  intro n sign i ι κ _ _ a I b J c r R ε P hP hneq hr hR hε hball hI hJ ha hb hAs hBs hloc
  obtain ⟨ρ,v,h,hmem,hmem',H,hρ,hv,hiso,hmark,hmark',hcont,hcont',hzero,
    htail,hcomp,hfix,hclosure,hbd,himage,hprotect,havoid⟩ :=
    finiteChartRelativeAvoidanceTarget_holds n sign i
      ι κ a I b J c r R ε P hP hneq hr hR hε hball hI hJ ha hb hAs hBs hloc
  exact ⟨ρ,v,h,hmem,hmem',H,hρ,hv,hiso,hmark,hmark',hcont,hcont',hzero,
    htail,hcomp,hfix,hclosure,hbd,himage,hprotect,
    smooth_chart_transport n sign i c r R ρ v h hmem H hρ hiso hmark hcomp
      (fun t x hx => (hfix t x hx).1),havoid⟩

theorem exact_regular_consumer : finiteChartRegularAvoidanceTarget.{u} :=
  exactRegularRaw finiteChartRegularAvoidanceTarget_holds

end Poincare4D.ActualFiniteChartRelativeAvoidance
