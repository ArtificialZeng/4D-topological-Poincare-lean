import NativeWhitneyCapRelativeSupportTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCapRelativeSupport
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)
open ActualWholeWhitneyBoundarySection (complexLens)

theorem nativeWhitneyCapRelativeSupportTarget_literal :
    nativeWhitneyCapRelativeSupportTarget ↔ (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) →
    (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) →
    let cap := g '' closedBall (0 : ℂ) R
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    ∃ U : Set ℂ,
      IsOpen U ∧ frontier complexLens ⊆ U ∧
      (∀ z ∈ U ∩ interior complexLens, D.β z ∉ cap ∧ d z ∉ cap) ∧
      IsCompact (complexLens \ U) ∧ (complexLens \ U) ⊆ interior complexLens ∧
      ∀ z ∈ interior complexLens, d z ∈ cap → z ∈ complexLens \ U
    ) := Iff.rfl

end Poincare4D.ActualNativeWhitneyCapRelativeSupport
#print axioms Poincare4D.ActualNativeWhitneyCapRelativeSupport.nativeWhitneyCapRelativeSupportTarget_literal
