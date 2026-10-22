import FullMarkedCoreTarget
import CanonicalMarkedCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualFullLevelMarkedCore
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient ActualRealizedPlumbingCut
open ActualPlumbingCollisionClassification
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualWhitneyCircle ActualCollarImmersionBridge ActualFiniteTripleExclusion
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ActualWholeWhitneyBoundarySection CollarFillingInsertion SameRichCollarGenericDisk
open ActualWholeFiniteCutComparison ActualOriginalOuterMark
open ActualCanonicalPlumbingRealization ActualOriginalLensRoundRooms
open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualDoublePointPlumbing ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy
open ActualCanonicalMarkedFiniteComparison
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth CountableMorseSupplier OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology.Morse ActualRegularLevelOrientation
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem fullLevelMarkedCoreTarget_holds : fullLevelMarkedCoreTarget := by
  intro P₀ _ _ _ _ U R c hr hrI hrB hrT instC instM
  letI := instC
  letI := instM
  intro r s O T Q S a b A D hD
  obtain ⟨γL,γR,E,W,hW,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,⟨G⟩⟩ :=
    originalADPlumbingTarget_holds (FullLevel U R.function c) r s O T Q S a b A D hD
  obtain ⟨oX⟩ := actual_original_orientation_from_realization U R c hr
  letI := B.points.representatives_finite.fintype
  let n := Fintype.card B.points.representatives
  let κ : B.points.representatives ≃ Fin n := Fintype.equivFin B.points.representatives
  refine ⟨γL,γR,E,W,hW,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,G,n,κ,?_⟩
  exact ActualMarkedOriginalCoreAssembly.canonicalMarkedCoreTarget_holds originalLensRoundRoomsTarget_holds
    (FullLevel U R.function c) B.beta B.smooth B.points G oX n κ e he

#print axioms fullLevelMarkedCoreTarget_holds
end Poincare4D.ActualFullLevelMarkedCore
