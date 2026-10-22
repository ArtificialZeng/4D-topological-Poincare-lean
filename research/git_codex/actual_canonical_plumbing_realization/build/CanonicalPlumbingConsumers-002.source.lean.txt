import CanonicalPlumbingCore
import CanonicalPlumbingRawTarget
import CanonicalPlumbingOriginalTarget
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCanonicalPlumbingRealization
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualFrameFromThickening
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualDoublePointPlumbing ActualPlumbingCutPresentation ActualRealizedPlumbingCut
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth CountableMorseSupplier OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology.Morse ActualRegularLevelOrientation
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem rawCanonicalPlumbingRealizationConsumer : rawCanonicalPlumbingRealizationTarget :=
  actualCanonicalPlumbingRealizationTarget_holds

/-- Uses the SAME native level atlas and derives its genuine orientation. -/
theorem actualOriginalRegularLevelCanonicalPlumbingConsumer :
    actualOriginalRegularLevelCanonicalPlumbingTarget := by
  intro P₀ _ _ _ _ U R c hr
  intro hrI hrB hrT instC instM
  letI := instC
  letI := instM
  intro d hd S hS _ P G
  obtain ⟨oX⟩ := actual_original_orientation_from_realization U R c hr
  exact actualCanonicalPlumbingRealizationTarget_holds
    (FullLevel U R.function c) d hd S hS P G oX

end Poincare4D.ActualCanonicalPlumbingRealization
