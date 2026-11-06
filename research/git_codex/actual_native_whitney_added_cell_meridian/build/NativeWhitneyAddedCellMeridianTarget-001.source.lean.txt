import NativeWhitneyAddedClosedMixedCellTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyAddedCellMeridian
open CoreReembedding.WhitneyGeneralPosition (Ambient)
open ManifoldRelativeImmersion (JFour)
open ActualBoundaryTwistStrip (Plane)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell correctedMixedDisk)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

/-- Puncture the whole original sphere image out of this exact physical cell,
keeping the same chart and the literal parametrization of the left rim. -/
def nativeWhitneyAddedCellMeridianTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D) (a : Plane) (s : CellBoundary 3) (V : Set X),
    let d := correctedMixedDisk C
    let x := lowerTwistFitSource C.δ a
    ∀ (hs : S s = d x) (P : AddedClosedMixedCell C a s hs V),
    let r := P.plumbing.plumbing.radius
    let physical := mixedCell P.plumbing \ range S
    let model : Set Ambient := (closedBall (0 : ℂ) r \ {0}) ×ˢ closedBall (0 : ℂ) r
    ∃ F : physical ≃ₜ model,
      (∀ z : physical, (F z).val = P.plumbing.plumbing.normalForm.chart z.val) ∧
      ∀ u ∈ sphere (0 : ℂ) r, ∃ hu : d (x + u) ∈ physical, (F ⟨d (x + u), hu⟩).val = (u, 0)

end Poincare4D.ActualNativeWhitneyAddedCellMeridian
#print axioms Poincare4D.ActualNativeWhitneyAddedCellMeridian.nativeWhitneyAddedCellMeridianTarget
