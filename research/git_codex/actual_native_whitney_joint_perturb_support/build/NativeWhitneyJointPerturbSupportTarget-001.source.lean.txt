import NativeWhitneyCapPerturbSupportTarget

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
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell correctedMixedDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)

/-- Compact support and the joint cap and sphere control on the same corrected lens. -/
def nativeWhitneyJointPerturbSupportTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    let d := correctedMixedDisk C
    let cap := g '' closedBall (0 : ℂ) R
    ∀ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ q : addedSource C.m, S (s q) = d (lowerTwistFitSource C.δ q.val))
      (room : addedSource C.m → Set X)
      (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (room q)),
      let cells := ⋃ q, mixedCell (P q).plumbing
      let feet := ⋃ q, closedBall (lowerTwistFitSource C.δ q.val) (P q).plumbing.plumbing.radius
      let A := frontier complexLens ∪ feet
      let Xadd := range (fun q : addedSource C.m => lowerTwistFitSource C.δ q.val)
      ContMDiff IPlane JFour ∞ g → IsCompact cells → Disjoint cells (d '' frontier complexLens ∪ cap) →
      (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) →
      (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) →
      ∃ U₀ U₁ U₂ : Set ℂ,
        let K := complexLens \ U₁
        let O := interior complexLens \ closure U₀
        let B := closure O ∩ closure U₁
        IsCompact A ∧ A ⊆ complexLens ∧
        IsOpen U₀ ∧ IsOpen U₁ ∧ IsOpen U₂ ∧ A ⊆ U₀ ∧
        closure U₀ ⊆ U₁ ∧ closure U₁ ⊆ U₂ ∧ IsCompact (closure U₂) ∧
        MapsTo d (closure U₂ ∩ interior complexLens) capᶜ ∧
        IsCompact K ∧ K ⊆ complexLens ∧ K ⊆ O ∧ IsOpen O ∧
        closure O ⊆ complexLens ∧ Disjoint (closure O) A ∧
        IsCompact B ∧ MapsTo d B capᶜ ∧ Disjoint (d '' closure O) cells ∧
        closure O ⊆ interior complexLens ∧
        (∀ z ∈ closure U₂ ∩ interior complexLens, d z ∉ cap ∧ (d z ∈ range S → z ∈ Xadd)) ∧
        MapsTo d B (cap ∪ range S)ᶜ

end Poincare4D.ActualNativeWhitneyJointPerturbSupport

#print axioms Poincare4D.ActualNativeWhitneyJointPerturbSupport.nativeWhitneyJointPerturbSupportTarget
