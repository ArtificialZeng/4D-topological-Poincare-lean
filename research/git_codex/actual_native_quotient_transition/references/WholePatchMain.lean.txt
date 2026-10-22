import WholePatchLoops
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualWholePatchQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding

theorem wholePatchAllTauTarget_holds : wholePatchAllTauTarget := by
  intro τ h0 h1 ht hp hu
  refine ⟨globalReading,globalReading_continuous,?_,center_normalization ht,
    global_section_continuous,global_section_zero ht hu,?_,transition_continuous,
    transition_center ht,global_local_loops τ h0 h1 ht hp⟩
  · intro q hq
    exact ⟨globalReading_kernel q hq.2.1,globalReading_surjective q hq.2.1,
      globalQuotientEquiv q hq.2.1,globalQuotientEquiv_mk q hq.2.1⟩
  · intro q hq ha
    exact ⟨transition_bijective q hq.2.1 ha,actual_transition q hq.2.1 ha⟩

theorem wholePatchSelectedTarget_holds : wholePatchSelectedTarget := by
  obtain ⟨τ,h0,h1,ht,hp,hu⟩ := EndpointFlatTwistStrip.crossing_parameter
  obtain ⟨R,hR⟩ := wholePatchAllTauTarget_holds τ h0 h1 ht hp hu
  exact ⟨τ,h0,h1,ht,hp,R,hR⟩
end Poincare4D.ActualWholePatchQuotient
