import B2CProductNativePairR3b
import B2CBirthVelocityR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace B2CProductBornStateR3b
abbrev readV (B : B2CProductBornStateR3b) (y : E5) :
    TangentSpace fiveModel (B.e5 y) →L[ℝ] E5 :=
  mfderiv fiveModel 𝓘(ℝ,E5) B.e5.symm (B.e5 y)
end B2CProductBornStateR3b

structure B2CProductCubicStripR3b (B : B2CProductBornStateR3b) where
  strip : B.ProductBornStrip
  flow : RelativeGradientFlow strip
  velocity : ∀ y ∈ B.box, B2CBirthVelocityR3b B.r y
    (B.readV y (strip.V (B.e5 y)))

end Poincare4D.B2S
