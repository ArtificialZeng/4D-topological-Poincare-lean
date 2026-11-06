import OriginalNativeWorkingTarget
import NativeWorkingMapSmooth

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar SameRichCollarGenericDisk NormalTubeParallelTransversality

/-- Original native geometry supplies every interiority premise. Finite
charts and actual source saturation construct the true clearing work space. -/
theorem originalNativeDiskWorkingTarget_holds : originalNativeDiskWorkingTarget := by
  intro X _ _ _ _ r s O Q T S a b A C F N B h hh α hcα hα E hE hEsub hs
  let δ := ActualRoundMixedTransport.roundDiskMap B.beta α
  let f : C(CellBoundary 3,X) :=
    ⟨normalSlice O T a, (normalSlice_smooth O T a).continuous⟩
  have hδ : Continuous δ :=
    B.smooth.continuous.comp (ActualCollarImmersionBridge.planeCoordinates.symm.continuous.comp hcα)
  obtain ⟨V, hSC, hm, hc, hi, δV, fV, hsV, hfV, heq, hgerm, hrank, hfib⟩ :=
    nativeCompactDiskWorkingTarget_holds X (CellBoundary 3) f
      (native_normalSlice_interior O T a) δ hδ E hE hEsub hs
      (protected_round_disk_interior C F N B h hh α hα)
  letI := nativeInteriorAtlas X
  letI := nativeInteriorIsManifold X
  refine ⟨V, hSC, hm, hc, hi, δV, fV, hsV, ?_, hfV, heq, hgerm, hrank, hfib⟩
  apply native_working_map_smooth V fV
  have he : (fun u => (fV u).val.val) = normalSlice O T a := funext hfV
  rw [he]
  exact normalSlice_smooth O T a

#print axioms originalNativeDiskWorkingTarget_holds
end Poincare4D.NativeInteriorWorkingRegion
