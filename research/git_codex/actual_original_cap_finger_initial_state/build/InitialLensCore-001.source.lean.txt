import InitialLensTarget
import NativeWhitneyTwistSelfPairsCore

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOriginalCapFingerInitialState
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (lens)
open ActualNativeWhitneyTwistSelfPairs (nativeWhitneyTwistSelfPairsTarget_holds)

theorem initialLensTarget_holds : initialLensTarget := by
  intro X _ _ _ _ ι S g R E i j D C
  have hPairs := nativeWhitneyTwistSelfPairsTarget_holds X ι S g R E i j D
    C.Ψ C.ε C.r C.δ C.V C.m C.original_open_inverse C.exterior_avoid C.twist
  refine ⟨C.twist.smooth,C.twist.rank,C.twist.homotopy_interior 1,?_,hPairs.2.2.2.2.1⟩
  intro z hz x hx he
  apply C.twist.whole_boundary_clean z ?_ x hx he
  change z ∈ planeCoordinates.toHomeomorph ⁻¹' frontier lens
  rw [planeCoordinates.toHomeomorph.preimage_frontier lens]
  exact hz

end Poincare4D.ActualOriginalCapFingerInitialState
