import GlobalChartConsumers
import QuotientSectionLifting

noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalNormalFrame
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualQuotientSectionLifting

/-- Lift BOTH actual continuous quotient basis sections using the actual
rank-only native tangent section-lift supplier. Continuity is in its genuine
native pullback total topology, and the literal quotient identities are retained. -/
theorem globalNativeNormalFrameTarget_holds : globalNativeNormalFrameTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint
  obtain ⟨B,e,he,hlin,b,hcoord,hcont,hcharts⟩ :=
    globalChartContinuousBasisFinal X d hd S hS himm hint
  have hlift : ∀ i : Fin 2, ∃ v : ∀ z : S, TangentSpace JFour (d z),
      Continuous (fun z : S=> (⟨z,v z⟩ : ActualQuotientSectionLifting.NativePullback d S)) ∧
      (∀ z : S, (Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)=b z i) := by
    intro i
    exact rawTarget_holds X d hd S hS himm hint (fun z=>b z i) (hcharts i)
  choose v hvcont hvq using hlift
  exact ⟨B,e,he,hlin,b,hcoord,hcont,hcharts,v,hvcont,fun z i=>hvq i z⟩

end Poincare4D.ActualGlobalNormalFrame
