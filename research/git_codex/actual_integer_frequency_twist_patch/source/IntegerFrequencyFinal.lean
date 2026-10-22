import FrequencyFinite
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualIntegerFrequencyTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch

theorem integerFrequencyIncidenceTarget_holds : integerFrequencyIncidenceTarget := by
  intro m
  refine ⟨?_,added_source_finite m,added_source_eq m,?_⟩
  · intro u v _ _ hv _
    exact multi_sheet_incidence m u v hv
  · intro q hq
    have h := hq
    rw [added_source_eq] at h
    obtain ⟨_,hv,hs⟩ := h
    rcases q with ⟨u,v⟩
    change v=1/2 at hv
    subst v
    have hd := sine_one_frequency_and_clock m hs
    exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,multi_crossing_value m hs,
      fun a b=>multi_crossing_derivative m hs a b,multi_crossing_bijective m hs⟩

theorem integerFrequencyPatchTarget_holds : integerFrequencyPatchTarget :=
  ⟨integerFrequencyGeometryTarget_holds,integerFrequencyIncidenceTarget_holds⟩
#print axioms integerFrequencyIncidenceTarget_holds
#print axioms integerFrequencyPatchTarget_holds
end Poincare4D.ActualIntegerFrequencyTwistPatch
