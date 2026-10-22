import StandardLocalCutTarget
import CanonicalPlumbingTarget
import CanonicalPlumbingOriginalTarget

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

/-- From the original data, construct the normalized packet and realize its
literal cut. Neither the successful normalized map nor its native frame or
canonical endpoint equations are inputs. This does not identify S with a disk. -/
def canonicalStandardLocalCutTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) [ContractibleSpace S]
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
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
      ∀ (a : ℝ) (ha : CutRadius G' a) (rmax : ℝ), 0<rmax →
      ∃ r : ℝ, 0<r ∧ r<min rmax G'.rho ∧ r/2<a ∧
        ∃ (_R : RealizedCut G' a r ha) (ψ : ℂ ≃ₜ ℂ),
          ψ 0=0 ∧
          ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius ∧
          ψ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius ∧
          (∀ z : ℂ, ψ (Complex.conjCLE z)=Complex.conjCLE (ψ z)) ∧
          (∀ z : ℂ, ‖z‖≤r/2 → ψ z=((1/8:ℝ)/(r/2)) • z) ∧
          Nonempty (∀ i : P.representatives, LocalSignedComparison G' i a r ha
            (decide (normalDet (G.jets.left i).change < 0)) ψ)


open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth CountableMorseSupplier OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology.Morse ActualRegularLevelOrientation

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Raw original-level consumer, frozen before its proof.
The existing realization and genuine RegularAt value remain explicit; the
level orientation is produced internally, not supplied by the caller. -/
def originalLevelStandardLocalCutTarget : Prop :=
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
      ∀ (a : ℝ) (ha : CutRadius G' a) (rmax : ℝ), 0<rmax →
      ∃ r : ℝ, 0<r ∧ r<min rmax G'.rho ∧ r/2<a ∧
        ∃ (_R : RealizedCut G' a r ha) (ψ : ℂ ≃ₜ ℂ),
          ψ 0=0 ∧
          ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius ∧
          ψ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius ∧
          (∀ z : ℂ, ψ (Complex.conjCLE z)=Complex.conjCLE (ψ z)) ∧
          (∀ z : ℂ, ‖z‖≤r/2 → ψ z=((1/8:ℝ)/(r/2)) • z) ∧
          Nonempty (∀ i : P.representatives, LocalSignedComparison G' i a r ha
            (decide (normalDet (G.jets.left i).change < 0)) ψ)


#check @canonicalStandardLocalCutTarget
#check @originalLevelStandardLocalCutTarget
end Poincare4D.ActualStandardLocalCut
