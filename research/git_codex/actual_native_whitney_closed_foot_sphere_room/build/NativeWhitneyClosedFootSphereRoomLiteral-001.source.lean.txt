import NativeWhitneyClosedFootSphereRoomTarget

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
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

theorem nativeWhitneyClosedFootSphereRoomTarget_literal : nativeWhitneyClosedFootSphereRoomTarget ↔ (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D) (a : Plane) (s : CellBoundary 3) (V : Set X),
    a ∈ addedSource C.m →
    ∀ (hs : S s = lowerTwistActualDisk D.β C.Ψ C.δ C.m (lowerTwistFitSource C.δ a))
      (P : AddedClosedMixedCell C a s hs V),
    (∃ U : Set ℂ,
      IsOpen U ∧ closedBall (lowerTwistFitSource C.δ a) P.plumbing.plumbing.radius ⊆ U ∧
      U ⊆ (lowerTwistActualDisk D.β C.Ψ C.δ C.m) ⁻¹' P.plumbing.neighborhood ∧
      ∀ z ∈ U ∩ complexLens, lowerTwistActualDisk D.β C.Ψ C.δ C.m z ∈ range S →
        z = lowerTwistFitSource C.δ a) ∧
    (ContMDiff IPlane JFour ∞ g → Disjoint (mixedCell P.plumbing) (g '' closedBall (0 : ℂ) R) →
      ∃ U : Set ℂ,
        (IsOpen U ∧ closedBall (lowerTwistFitSource C.δ a) P.plumbing.plumbing.radius ⊆ U ∧
          U ⊆ (lowerTwistActualDisk D.β C.Ψ C.δ C.m) ⁻¹' P.plumbing.neighborhood ∧
          ∀ z ∈ U ∩ complexLens, lowerTwistActualDisk D.β C.Ψ C.δ C.m z ∈ range S →
            z = lowerTwistFitSource C.δ a) ∧
        ∀ z ∈ U, lowerTwistActualDisk D.β C.Ψ C.δ C.m z ∉ g '' closedBall (0 : ℂ) R)) := Iff.rfl

end Poincare4D.ActualNativeWhitneyClosedFootSphereRoom

#print axioms Poincare4D.ActualNativeWhitneyClosedFootSphereRoom.nativeWhitneyClosedFootSphereRoomTarget_literal
