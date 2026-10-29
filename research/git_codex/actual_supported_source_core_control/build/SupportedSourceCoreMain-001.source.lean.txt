import SourceCoreGeometryCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedSourceCoreControl
open Set Function Filter Metric Topology
open ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalTubeWindows
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars ActualSupportedEndpointMatchingWindows
open ActualOriginalSupportedOverlap ActualSupportedCrossOverlapScaling ActualNativeCellCollapse

theorem supportedSourceCoreControlTarget_holds : supportedSourceCoreControlTarget := by
  intro X _ _ _ _ cap g S C J D B H Lold Cx Q P RC RO E Cs hWhole
  have hSource := actual_overlap_source_interior D B H Lold Cx Q P RC RO E Cs
  exact ⟨{
    core_cover := original_core_residual_or_interior hWhole
    residual_zero_domain := actual_residual_zero_domain D B H Lold Cx Q P RC RO E Cs
    zero_value := actual_supported_zero D B H Q P
    core_zero_cover := actual_core_zero_or_interior D B H Q P hWhole
    overlap_source_interior := hSource
    overlap_source := fun tag j p hp hx => interior_subset (hSource tag j p hp hx)
  }⟩

end Poincare4D.ActualSupportedSourceCoreControl
#print axioms Poincare4D.ActualSupportedSourceCoreControl.supportedSourceCoreControlTarget_holds
