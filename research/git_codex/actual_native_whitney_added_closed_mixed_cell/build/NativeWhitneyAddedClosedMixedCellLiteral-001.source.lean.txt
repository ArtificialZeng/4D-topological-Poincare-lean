import NativeWhitneyAddedClosedMixedCellTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyAddedClosedMixedCell
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualBoundaryTwistStrip (Plane)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (tangentTransport)
open ActualNativeWhitneyAddedSphereSourceRoom
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualOriginalClosedMixedPairs (ClosedMixedPairRecognition leftCore rightCore)

theorem nativeWhitneyAddedClosedMixedCell_exact :
    nativeWhitneyAddedClosedMixedCellTarget ↔
  (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D) (a : Plane) (s : CellBoundary 3) (V : Set X),
    let d := correctedMixedDisk C
    let x := lowerTwistFitSource C.δ a
    ∀ (hs : S s = d x), a ∈ addedSource C.m →
    ContMDiff SphereModel JFour ∞ S → Injective (mfderiv SphereModel JFour S s) →
    (∀ p, S p = d x → p = s) → (∀ z ∈ complexLens, d z = d x → z = x) →
    IsCompl (mfderiv IPlane JFour d x).range
      (((tangentTransport hs).toContinuousLinearMap.comp (mfderiv SphereModel JFour S s)).range) →
    IsOpen V → d x ∈ V → Nonempty (AddedClosedMixedCell C a s hs V)) := Iff.rfl

end Poincare4D.ActualNativeWhitneyAddedClosedMixedCell
#print axioms Poincare4D.ActualNativeWhitneyAddedClosedMixedCell.nativeWhitneyAddedClosedMixedCell_exact
