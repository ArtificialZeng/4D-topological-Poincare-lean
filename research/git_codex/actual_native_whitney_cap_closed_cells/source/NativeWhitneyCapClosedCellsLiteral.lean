import NativeWhitneyCapClosedCellsTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeWhitneyCapClosedCells
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (tangentTransport)
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open ActualOriginalFiniteMixedPlumbing (MixedPairs mixedCell)
open ActualOriginalClosedMixedPairs (ClosedMixedPairRecognition)

theorem nativeWhitneyCapClosedCells_literal : nativeWhitneyCapClosedCellsTarget ↔
  (∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β g : ℂ → X) (R : ℝ) (Q : Set X),
    ContMDiff IPlane JFour ∞ β → ContMDiff IPlane JFour ∞ g → IsCompact Q →
    {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧
      p.2 ∈ closedBall (0 : ℂ) R ∧ β p.1 = g p.2}.Finite →
    (∀ z ∈ interior complexLens, JFour.IsInteriorPoint (β z)) →
    (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, ∀ h : g y = β z,
      IsCompl (mfderiv IPlane JFour β z).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) →
    (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, β z = g y →
      y ∈ ball (0 : ℂ) R ∧
      (∀ w ∈ complexLens, β w = β z → w = z) ∧
      (∀ w ∈ closedBall (0 : ℂ) R, g w = g y → w = y) ∧ β z ∉ Q) →
    Nonempty (CapClosedCellFamily β g R Q)) := Iff.rfl
end Poincare4D.ActualNativeWhitneyCapClosedCells
#print axioms Poincare4D.ActualNativeWhitneyCapClosedCells.nativeWhitneyCapClosedCells_literal
