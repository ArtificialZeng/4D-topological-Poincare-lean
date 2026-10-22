import CanonicalStandardLocalCutTarget
import StandardLocalCutCore
import CanonicalPlumbingCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualStandardLocalCut
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualFrameFromThickening
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualDoublePointPlumbing ActualPlumbingCutPresentation ActualRealizedPlumbingCut
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualLocalSignedQuotient
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth CountableMorseSupplier OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology.Morse ActualRegularLevelOrientation
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Normalize the actual original packet once and retain ALL its original
markings. Its true transition equations, not a new success hypothesis, supply
every signed local comparison at any later given genuine cut radius. -/
theorem canonicalStandardLocalCutTarget_holds : canonicalStandardLocalCutTarget := by
  intro X _ _ _ _ d hd S hS _ P G oX
  obtain ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,hleft,hright,htrans,hfront,_⟩ :=
    ActualCanonicalPlumbingRealization.actualCanonicalPlumbingRealizationTarget_holds
      X d hd S hS P G oX
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,hleft,hright,htrans,hfront,?_⟩
  intro a ha rmax hrmax
  exact standardLocalCutTarget_holds X d S hS P G'
    (fun i => decide (normalDet (G.jets.left i).change < 0)) htrans a ha rmax hrmax

/-- SAME actual original regular level atlas: orientation is derived from its
realization. No boundaryless level or original compact-manifold contractibility
is imposed, and source S is never identified with a disk. -/
theorem originalLevelStandardLocalCutTarget_holds : originalLevelStandardLocalCutTarget := by
  intro P₀ _ _ _ _ U R c hr hrI hrB hrT instC instM
  letI := instC
  letI := instM
  intro d hd S hS _ P G
  obtain ⟨oX⟩ := actual_original_orientation_from_realization U R c hr
  exact canonicalStandardLocalCutTarget_holds
    (FullLevel U R.function c) d hd S hS P G oX

#print axioms canonicalStandardLocalCutTarget_holds
#print axioms originalLevelStandardLocalCutTarget_holds
end Poincare4D.ActualStandardLocalCut
