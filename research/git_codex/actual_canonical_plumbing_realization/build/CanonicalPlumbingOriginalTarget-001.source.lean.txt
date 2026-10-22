import CanonicalPlumbingTarget
import RegularLevelOrientationOriginal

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

/-- Raw original-level consumer, frozen before its proof.
The existing realization and genuine RegularAt value remain explicit; the
level orientation is produced internally, not supplied by the caller. -/
def actualOriginalRegularLevelCanonicalPlumbingTarget : Prop :=
  ∀ (P₀ : Type) [TopologicalSpace P₀] [T2Space P₀] [ChartedSpace Euclidean4 P₀]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P₀]
    (U : Opens P₀) (R : OriginalRealization U) (c : ℝ)
    (hr : RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) c),
    let hrI := fun (w : FullLevel U R.function c) (_ : nativeModel.IsInteriorPoint w.val) =>
      hr.1 w.val w.property
    let hrB := original_bottom_regular U R.function R.bottom_function R.top_function
      R.bottom_baseline c hr
    let hrT := original_top_regular U R.function R.bottom_function R.top_function
      R.top_baseline c hr
    let _ := actualFullLevelSmoothChartedSpace U R.function R.data.smooth c hrI hrB hrT
    let _ := actualFullLevel_isManifold U R.function R.data.smooth c hrI hrB hrT
    ∀ (d : ℂ → FullLevel U R.function c)
      (hd : ContMDiff IPlane JFour ∞ d)
      (S : Set ℂ) (hS : IsCompact S) [ContractibleSpace S]
      (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P),
    ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
      ∃ Z : GlobalNormalization G ε N, ∃ G' : CompatiblePlumbingData d S P,
      G'.H = finalMap Z ∧ G'.jets.free.H = finalMap Z ∧
      G'.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.jets.free.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.rho = min G.rho (ε/2) ∧ G'.jets.free.rho = min G.rho (ε/2) ∧
      G'.delta = min G.delta (ε/2) ∧ G'.jets.rooms = G.jets.rooms ∧
      (∀ i, (G'.jets.left i).change = canonicalChange
        (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ i, (G'.jets.right i).change = canonicalChange
        (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ i, plumbingTransition (G'.jets.left i).change (G'.jets.right i).change =
        KinkyPlumbing.signedSwap (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ z ∈ frontier S, ∀ w : ℂ, G'.H (z,w) = G.H (z,w)) ∧
      ∀ rmax > 0, ∃ (a r : ℝ) (ha : CutRadius G' a),
        0 < r ∧ r < min rmax G'.rho ∧ Nonempty (RealizedCut G' a r ha)

end Poincare4D.ActualCanonicalPlumbingRealization
