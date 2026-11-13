from pathlib import Path
r=Path(__file__).resolve().parent.parent
header='''noncomputable section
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
'''
(r/'dev/header.txt').write_text(header)
end='\nend Poincare4D.ActualOriginalCapFingerInitialState\n'
cls='''(X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]'''
(r/'source/InitialEmptyTarget.lean').write_text('import OriginalAccumulatedCapFingerStepTarget\n\n'+header+'''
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
  ∀ '''+cls+'''
    (Fw : (ℂ → X) → Prop) (g d : ℂ → X) (R : ℝ)
    (S : CellBoundary 3 → X) (Qt : Set X),
    Fw g → ContMDiff IPlane JFour ∞ d →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour d z)) →
    (∀ z ∈ complexLens, JFour.IsInteriorPoint (d z)) →
    capFingerStateRead X Fw g d d R S Qt (emptyInitialState g d)
'''+end)
(r/'source/InitialLensTarget.lean').write_text('import NativeWhitneyTwistCorrectPrescribedTarget\n\n'+header.replace('open ActualOriginalAccumulatedCapFingerStep\n','')+'''
def initialLensRead '''+cls+''' (d : ℂ → X) : Prop :=
  ContMDiff IPlane JFour ∞ d ∧
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour d z)) ∧
  (∀ z ∈ complexLens, JFour.IsInteriorPoint (d z)) ∧
  (∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, d z = d x → z = x) ∧
  (selfPairs d complexLens).Finite

/-- SAME D, SAME C, with no fresh correction or perturbed disk. -/
def initialLensTarget : Prop :=
  ∀ '''+cls+''' (ι : Type)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    initialLensRead X (lowerTwistActualDisk D.β C.Ψ C.δ C.m)
'''+end)
(r/'source/InitialExitTarget.lean').write_text('import NativeWhitneySignedBoundaryProtectedRoomTarget\n\n'+header.replace('open ActualOriginalAccumulatedCapFingerStep\n','').replace('open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)\n','').replace('open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)\n','')+'''
/-- A qualified fixed midpoint exit; source-ball membership is explicit. -/
def initialExitTarget : Prop :=
  ∀ '''+cls+''' (ι : Type)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j),
    (1/2 : ℝ) ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) ∧
    (D.Δ (1/2) ∈ ball (0 : ℂ) R →
      ∀ x ∈ closedBall (0 : ℂ) R, g x = g (D.Δ (1/2)) → x = D.Δ (1/2))
'''+end)
