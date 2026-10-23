import WholeBoundaryChartCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualNativeWholeBoundaryChart
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualGlobalNormalFrame
open WholeWhitneyCollar ActualMatchedWhitneyCollar SameRichCollarGenericDisk
open ActualWhitneyCircle CollarFillingInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The SAME actual protected disk supplies every premise of the compact
boundary chart. Only its boundary-clean law is used for injectivity. -/
theorem originalWholeBoundaryChartTarget_holds : originalWholeBoundaryChartTarget := by
  intro X _ _ _ _ r s O T Q S a b A C F N B
  obtain ⟨E,_hE⟩ := sourceComparisonTarget_holds
  let : ContractibleSpace (planeCoordinates ⁻¹' lens) := contractible_original_source E
  have hΓc : IsCompact (planeCoordinates ⁻¹' frontier lens) :=
    compact_coordinate_preimage (isCompact_lens.of_isClosed_subset isClosed_frontier
      isCompact_lens.isClosed.frontier_subset)
  have hΓne : (planeCoordinates ⁻¹' frontier lens).Nonempty := by
    have hz : WholeWhitneyCollar.diam (0 : ℝ) ∈ frontier lens :=
      (lens_frontier_iff (lensDiam (0 : unitInterval))).mpr (Or.inl rfl)
    refine ⟨planeCoordinates.symm (WholeWhitneyCollar.diam 0),?_⟩
    change planeCoordinates (planeCoordinates.symm (WholeWhitneyCollar.diam 0)) ∈ frontier lens
    simpa only [planeCoordinates.apply_symm_apply] using hz
  have hΓS : (planeCoordinates ⁻¹' frontier lens) ⊆ planeCoordinates ⁻¹' lens :=
    fun _ hz => isCompact_lens.isClosed.frontier_subset hz
  have hinj : InjOn B.beta (planeCoordinates ⁻¹' frontier lens) := by
    intro z hz y hy he
    exact B.boundary_clean z hz y (hΓS hy) he
  exact compactBoundaryChartTarget_holds X B.beta B.smooth (planeCoordinates ⁻¹' lens)
    (compact_coordinate_preimage isCompact_lens) B.rank B.interior_target
    (planeCoordinates ⁻¹' frontier lens) hΓc hΓne hΓS hinj

#print axioms originalWholeBoundaryChartTarget_holds
end Poincare4D.ActualNativeWholeBoundaryChart
