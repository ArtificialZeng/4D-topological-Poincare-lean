import NativeWhitneyTwistCorrectPrescribedTarget
import NativeWhitneyEndpointGermCoverTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySphereRelativeSupport
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)
open ActualWholeWhitneyBoundarySection (complexLens)

/-- The original sphere misses the old lens interior near the full frontier.
The corrected lens can meet it there only at its literal added sources. -/
def nativeWhitneySphereRelativeSupportTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) →
    (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) →
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    ∃ U : Set ℂ,
      IsOpen U ∧ frontier complexLens ⊆ U ∧
      ∀ z ∈ U ∩ interior complexLens, D.β z ∉ range S ∧
        (d z ∈ range S →
          z ∈ range (fun a : addedSource C.m => lowerTwistFitSource C.δ a.val))

end Poincare4D.ActualNativeWhitneySphereRelativeSupport
#print axioms Poincare4D.ActualNativeWhitneySphereRelativeSupport.nativeWhitneySphereRelativeSupportTarget
