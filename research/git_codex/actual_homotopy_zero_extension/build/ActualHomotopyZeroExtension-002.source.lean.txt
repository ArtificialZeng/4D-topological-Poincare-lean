import FiberHomotopyZeroTransfer

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualHomotopyZeroExtension
open DifferentialGeometry.Topology ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualIntegerFramingObstruction ActualWholeWhitneyBoundarySection ActualWholeBoundaryInteger
open ActualSmoothPrescribedBoundaryGerm WholeWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualSmoothZeroExtension

/-- Actual missing bridge: ORIGINAL D and ORIGINAL integer zero, plus the REAL
same-base boundary homotopy, supply the exact-boundary producer internally. -/
theorem homotopyZeroExtensionTarget_holds : homotopyZeroExtensionTarget := by
  intro X _ _ _ _ d hd e he sigma D u U hU hfront hu hn H hH hHn h0 h1 hz
  let tau := nativeGermBoundarySection he u H hH hHn h1
  let Dtau := resectionIntegerData D tau
  have hzero : integerWinding Dtau.loop=0 := actual_germ_winding_zero he D u H hH hHn h0 h1 hz
  exact smoothZeroExtensionTarget_holds X d hd e he tau Dtau u U hU hfront hu hn
    (fun _ => rfl) hzero

/-- The produced full-lens section retains every ORIGINAL stationary anchor class.
No original theta is forced to equal a smooth germ away from those anchors. -/
theorem anchoredHomotopyZeroExtensionTarget_holds : anchoredHomotopyZeroExtensionTarget := by
  intro X _ _ _ _ d hd e he sigma D u U hU hfront hu hn H hH hHn h0 h1 hz A hA
  obtain ⟨Ω,hΩ,hK,v,hv,hvn,V,hV,hfrontV,hVU,hEq⟩ :=
    homotopyZeroExtensionTarget_holds X d hd e he sigma D u U hU hfront hu hn H hH hHn h0 h1 hz
  refine ⟨Ω,hΩ,hK,v,hv,hvn,V,hV,hfrontV,hVU,hEq,?_⟩
  intro p hp
  exact (hEq _ (hfrontV p)).trans ((h1 p).symm.trans (hA p hp 1))

end Poincare4D.ActualHomotopyZeroExtension
