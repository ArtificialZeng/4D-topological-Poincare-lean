import GlobalQuotientConsumers
import QuotientChartContinuity

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualGlobalNormalFrame

/-- The actual global quotient basis satisfies the raw lift supplier's
universal chart-continuity requirement; no such condition is a raw input. -/
theorem globalChartContinuousBasisTarget_holds : globalChartContinuousBasisTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint
  obtain ⟨B,e,he,hlin,b,hcoord,hcont⟩ :=
    globalQuotientBasisFinal X d hd S hS himm hint
  exact ⟨B,e,he,hlin,b,hcoord,hcont,
    fun i=>quotient_section_continuous_in_every_chart hd S (fun z=>b z i) (hcont i)⟩

end Poincare4D.ActualGlobalNormalFrame
