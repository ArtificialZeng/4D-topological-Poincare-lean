import R3CB4SimpleDualChart
import R3CB4DoubleChart

set_option autoImplicit false
namespace Poincare4D.Row34R3

theorem simplePointChartsTarget_holds : SimplePointChartsTarget :=
by
  intro Q E M a z₀ h U hU hx
  exact simplePoint_chart M a (z₀ := z₀) h U hU hx

theorem dualPointChartsTarget_holds : DualPointChartsTarget :=
  dualPoint_chart

theorem doublePointChartsTarget_holds : DoublePointChartsTarget :=
  doublePoint_chart

/-- B4b is exercised on models in R3CB4Model. The pinned, positive-port
moved family in Freedman's application is the open B4a producer. -/
theorem geometricDualNegligibleTarget_holds : geometricDualNegligibleTarget :=
  geometricDualNegligibleTarget_of_localCharts simplePointChartsTarget_holds
    dualPointChartsTarget_holds doublePointChartsTarget_holds

end Poincare4D.Row34R3
