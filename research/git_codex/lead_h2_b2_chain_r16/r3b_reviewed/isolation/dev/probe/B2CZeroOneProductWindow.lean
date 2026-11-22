import B2CZeroOneProductWindowData
import B2CZeroOneProductGoodPairR3b

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S.ZeroOne
open Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace ProductBorn
variable (B : ProductBorn)

/-- The actual product 0/1 birth already has an isolated window. The
native all-pairs construction selects its unique good arm in that band. -/
theorem isolated_window :
    Nonempty (StandaloneR3b.B2CIsolatedZeroOneWindowR3b
      (A := StandaloneR3b.compactProductInputR3b) B.T) := by
  obtain ⟨K,G,F,ε,hp,hq,hCrit,hε,hR,hGood⟩ := B.native_good_pair_window
  exact B.fromNativeStrip G F ε hε hp hq hR hGood hCrit

end ProductBorn
end Poincare4D.B2S.ZeroOne
