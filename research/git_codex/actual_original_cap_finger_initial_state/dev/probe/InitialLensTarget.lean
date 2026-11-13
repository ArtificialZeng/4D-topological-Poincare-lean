import NativeWhitneyTwistCorrectPrescribedTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOriginalCapFingerInitialState
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualImmersionSelfPairs (selfPairs tangentTransport doublePointImages)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualCollarImmersionBridge (planeCoordinates)

def initialLensRead (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] (d : ℂ → X) : Prop :=
  ContMDiff IPlane JFour ∞ d ∧
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour d z)) ∧
  (∀ z ∈ complexLens, JFour.IsInteriorPoint (d z)) ∧
  (∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, d z = d x → z = x) ∧
  (selfPairs d complexLens).Finite

/-- SAME D, SAME C, with no fresh correction or perturbed disk. -/
def initialLensTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] (ι : Type)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    initialLensRead X (lowerTwistActualDisk D.β C.Ψ C.δ C.m)

end Poincare4D.ActualOriginalCapFingerInitialState
