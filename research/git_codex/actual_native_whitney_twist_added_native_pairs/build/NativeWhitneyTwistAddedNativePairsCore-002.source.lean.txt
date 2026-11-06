import NativeWhitneyTwistAddedNativePairsTransport
import NativeWhitneyTwistSelfPairsGeometry
import FrequencyFinite

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistAddedNativePairs
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource added_source_finite)
open ActualNativeWhitneyTwistSelfPairs (fitted_twist_selfPairs_and_germs)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (selfPairs)

theorem nativeWhitneyTwistAddedNativePairsTarget_holds :
    nativeWhitneyTwistAddedNativePairsTarget := by
  intro X ι _ _ _ _ S g R E i j D Z hS hGeom d
  classical
  obtain ⟨hInjective,hHit⟩ := hGeom
  obtain ⟨hPairSet,hPairGerms⟩ := fitted_twist_selfPairs_and_germs D.β Z.Ψ Z.ε Z.r Z.δ Z.V
    (range S) (g '' Metric.closedBall (0 : ℂ) R ∪ sphereDoubleImages S) Z.m
    Z.original_open_inverse Z.exterior_avoid Z.twist
  have hFinite : (addedSource Z.m).Finite := added_source_finite Z.m
  let s (q : addedSource Z.m) : CellBoundary 3 :=
    Classical.choose (hHit q.val q.property).2.2.2.2
  let _ := hFinite.fintype
  refine ⟨hFinite,s,Set.finite_range _,?_,?_⟩
  · intro q r h
    exact Subtype.ext (hInjective q.property r.property h)
  · intro q x
    obtain ⟨hxI,hxD,hxT,_hxRead,_hSphereExists⟩ := hHit q.val q.property
    obtain ⟨hs,hSphereUnique,_hSphereRange,_hNormal,hChartCompl⟩ :=
      Classical.choose_spec (hHit q.val q.property).2.2.2.2
    have hLens : x ∈ complexLens := interior_subset hxI
    have hxNative := Z.twist.homotopy_interior 1 x hLens
    have hDiskUnique (y : ℂ) (hy : y ∈ complexLens) (he : d y = d x) : y = x := by
      by_contra hne
      have hNew : (x,y) ∈ selfPairs d complexLens := ⟨hLens,hy,fun hxy => hne hxy.symm,he.symm⟩
      have hOld : (x,y) ∈ selfPairs D.β complexLens := hPairSet ▸ hNew
      exact (hPairGerms (x,y) hOld).1 hxD
    exact ⟨hxI,hxD,hxNative,hs,hDiskUnique,hSphereUnique,
      native_ranges_of_added_chart_ranges Z.Ψ d S x (s q) Z.twist.smooth hS hs hxT hChartCompl⟩

end Poincare4D.ActualNativeWhitneyTwistAddedNativePairs
#print axioms Poincare4D.ActualNativeWhitneyTwistAddedNativePairs.nativeWhitneyTwistAddedNativePairsTarget_holds
