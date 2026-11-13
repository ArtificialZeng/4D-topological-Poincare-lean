import OriginalAccumulatedCapFingerStepTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOriginalCapFingerInitialState
open ActualOriginalAccumulatedCapFingerStep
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

/-- The original cap and the SAME corrected lens, with all cumulative ledgers empty. -/
def emptyInitialState {X : Type} (g d : ℂ → X) : CapFingerState X where
  β := d
  f := g
  O := ∅
  Pacc := ∅
  Removed := ∅
  addedPairs := ∅
  addedImages := ∅

/-- No historical geometry is hidden in this algebraic initialization. -/
def initialEmptyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Fw : (ℂ → X) → Prop) (g d : ℂ → X) (R : ℝ)
    (S : CellBoundary 3 → X) (Qt : Set X),
    Fw g → ContMDiff IPlane JFour ∞ d →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour d z)) →
    (∀ z ∈ complexLens, JFour.IsInteriorPoint (d z)) →
    capFingerStateRead X Fw g d d R S Qt (emptyInitialState g d)

end Poincare4D.ActualOriginalCapFingerInitialState
