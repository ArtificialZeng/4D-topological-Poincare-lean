import NativeWhitneyAddedClosedMixedCellTarget

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology
open scoped ContDiff Manifold
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyClosedFootSphereRoom
open ManifoldRelativeImmersion (IPlane JFour)
open ActualBoundaryTwistStrip (Plane)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyAddedClosedMixedCell (correctedMixedDisk AddedClosedMixedCell)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

/-- An open room around the whole retained closed foot in the same physical plumbing chart. -/
def nativeWhitneyClosedFootSphereRoomTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D) (a : Plane) (s : CellBoundary 3) (V : Set X),
    a ∈ addedSource C.m →
    let d := correctedMixedDisk C
    let x := lowerTwistFitSource C.δ a
    ∀ (hs : S s = d x) (P : AddedClosedMixedCell C a s hs V),
    let foot := closedBall x P.plumbing.plumbing.radius
    let cap := g '' closedBall (0 : ℂ) R
    let roomRead := fun U : Set ℂ =>
      IsOpen U ∧ foot ⊆ U ∧ U ⊆ d ⁻¹' P.plumbing.neighborhood ∧
      ∀ z ∈ U ∩ complexLens, d z ∈ range S → z = x
    (∃ U : Set ℂ, roomRead U) ∧
    (ContMDiff IPlane JFour ∞ g → Disjoint (mixedCell P.plumbing) cap →
      ∃ U : Set ℂ, roomRead U ∧ ∀ z ∈ U, d z ∉ cap)

end Poincare4D.ActualNativeWhitneyClosedFootSphereRoom

#print axioms Poincare4D.ActualNativeWhitneyClosedFootSphereRoom.nativeWhitneyClosedFootSphereRoomTarget
