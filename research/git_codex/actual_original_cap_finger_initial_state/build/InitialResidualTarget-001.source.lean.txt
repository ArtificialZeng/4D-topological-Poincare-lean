import InitialEmptyTarget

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

/-- DESIGN-OPEN: the continuous sphere and original mark on the fixed tuple. -/
def initialMarkPacket {X : Type} [TopologicalSpace X]
    (S : CellBoundary 3 → X) (s₀ : CellBoundary 3) (g : ℂ → X) (z₀ : ℂ) : Prop :=
  Continuous S ∧ S s₀ = g z₀

/-- DESIGN-OPEN: complete historical mixed/sphere position for the SAME d and g. -/
def initialMixedPacket
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g d : ℂ → X) (R : ℝ) (S : CellBoundary 3 → X) : Prop :=
  let K := closedBall (0 : ℂ) R
  let M₀ := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ d a.1 = g a.2}
  M₀.Finite ∧
  (∀ z ∈ interior complexLens, ∀ x ∈ K, d z = g x →
    x ∈ ball (0 : ℂ) R ∧
    (∀ x' ∈ K, g x' = g x → x' = x) ∧
    (∀ z' ∈ complexLens, d z' = d z → z' = z)) ∧
  (∀ z ∈ interior complexLens, ∀ x ∈ K, ∀ h : g x = d z,
    IsCompl (mfderiv IPlane JFour d z).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range)) ∧
  {z : ℂ | z ∈ interior complexLens ∧ d z ∈ range S}.Finite ∧
  Disjoint (d '' interior complexLens) (range S ∩ (g '' K))

/-- DESIGN-OPEN: source membership at the SAME D and fixed midpoint. -/
def initialExitPacket
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {E : ι ≃ expandedSphereHits S g R} {i j : ι}
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) : Prop :=
  D.Δ (1/2) ∈ ball (0 : ℂ) R

end Poincare4D.ActualOriginalCapFingerInitialState
