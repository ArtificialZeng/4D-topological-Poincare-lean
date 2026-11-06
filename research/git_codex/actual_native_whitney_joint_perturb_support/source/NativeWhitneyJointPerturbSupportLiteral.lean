import NativeWhitneyJointPerturbSupportTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyJointPerturbSupport
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)

theorem nativeWhitneyJointPerturbSupportTarget_literal : nativeWhitneyJointPerturbSupportTarget ↔ (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D)
    (s : addedSource C.m → CellBoundary 3)
    (h : ∀ q : addedSource C.m, S (s q) =
      lowerTwistActualDisk D.β C.Ψ C.δ C.m (lowerTwistFitSource C.δ q.val))
    (room : addedSource C.m → Set X)
    (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (room q)),
    ContMDiff IPlane JFour ∞ g →
    IsCompact (⋃ q : addedSource C.m, mixedCell (P q).plumbing) →
    Disjoint (⋃ q : addedSource C.m, mixedCell (P q).plumbing)
      ((lowerTwistActualDisk D.β C.Ψ C.δ C.m) '' frontier complexLens ∪ g '' closedBall (0 : ℂ) R) →
    (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) →
    (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) →
    ∃ U₀ U₁ U₂ : Set ℂ,
      IsCompact (frontier complexLens ∪ ⋃ q : addedSource C.m,
        closedBall (lowerTwistFitSource C.δ q.val) (P q).plumbing.plumbing.radius) ∧
      (frontier complexLens ∪ ⋃ q : addedSource C.m,
        closedBall (lowerTwistFitSource C.δ q.val) (P q).plumbing.plumbing.radius) ⊆ complexLens ∧
      IsOpen U₀ ∧ IsOpen U₁ ∧ IsOpen U₂ ∧
      (frontier complexLens ∪ ⋃ q : addedSource C.m,
        closedBall (lowerTwistFitSource C.δ q.val) (P q).plumbing.plumbing.radius) ⊆ U₀ ∧
      closure U₀ ⊆ U₁ ∧ closure U₁ ⊆ U₂ ∧ IsCompact (closure U₂) ∧
      MapsTo (lowerTwistActualDisk D.β C.Ψ C.δ C.m)
        (closure U₂ ∩ interior complexLens) (g '' closedBall (0 : ℂ) R)ᶜ ∧
      IsCompact (complexLens \ U₁) ∧ complexLens \ U₁ ⊆ complexLens ∧
      complexLens \ U₁ ⊆ interior complexLens \ closure U₀ ∧
      IsOpen (interior complexLens \ closure U₀) ∧
      closure (interior complexLens \ closure U₀) ⊆ complexLens ∧
      Disjoint (closure (interior complexLens \ closure U₀))
        (frontier complexLens ∪ ⋃ q : addedSource C.m,
          closedBall (lowerTwistFitSource C.δ q.val) (P q).plumbing.plumbing.radius) ∧
      IsCompact (closure (interior complexLens \ closure U₀) ∩ closure U₁) ∧
      MapsTo (lowerTwistActualDisk D.β C.Ψ C.δ C.m)
        (closure (interior complexLens \ closure U₀) ∩ closure U₁) (g '' closedBall (0 : ℂ) R)ᶜ ∧
      Disjoint ((lowerTwistActualDisk D.β C.Ψ C.δ C.m) '' closure (interior complexLens \ closure U₀))
        (⋃ q : addedSource C.m, mixedCell (P q).plumbing) ∧
      closure (interior complexLens \ closure U₀) ⊆ interior complexLens ∧
      (∀ z ∈ closure U₂ ∩ interior complexLens,
        lowerTwistActualDisk D.β C.Ψ C.δ C.m z ∉ g '' closedBall (0 : ℂ) R ∧
        (lowerTwistActualDisk D.β C.Ψ C.δ C.m z ∈ range S →
          z ∈ range (fun q : addedSource C.m => lowerTwistFitSource C.δ q.val))) ∧
      MapsTo (lowerTwistActualDisk D.β C.Ψ C.δ C.m)
        (closure (interior complexLens \ closure U₀) ∩ closure U₁)
        (g '' closedBall (0 : ℂ) R ∪ range S)ᶜ) := Iff.rfl

end Poincare4D.ActualNativeWhitneyJointPerturbSupport

#print axioms Poincare4D.ActualNativeWhitneyJointPerturbSupport.nativeWhitneyJointPerturbSupportTarget_literal
