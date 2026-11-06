import NativeWhitneyAddedSphereSourceRoomTarget
import ClosedMixedPairTarget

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

variable {X ι : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X] {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
  {E : ι ≃ expandedSphereHits S g R} {i j : ι}
  {D : ProtectedOriginalSignedBoundaryData S g R E i j}

abbrev correctedMixedDisk (C : CorrectedOriginalWhitneyData D) : ℂ → X :=
  lowerTwistActualDisk D.β C.Ψ C.δ C.m

/-- The physical closed plumbing with the actual fitted disk source and the
literal original sphere source, together with full-source recognition. -/
structure AddedClosedMixedCell (C : CorrectedOriginalWhitneyData D) (a : Plane)
    (s : CellBoundary 3) (hs : S s = correctedMixedDisk C (lowerTwistFitSource C.δ a))
    (V : Set X) where
  sphere_room : AddedSphereSourceRoom S s
    (correctedMixedDisk C (lowerTwistFitSource C.δ a)) hs 1 V
  plumbing : IsolatedMixedPlumbing (correctedMixedDisk C) (addedSphereBranch S s)
    complexLens (closedBall (0 : ℂ) 1) (lowerTwistFitSource C.δ a) 0
    (correctedMixedDisk C (lowerTwistFitSource C.δ a))
  recognition : ClosedMixedPairRecognition plumbing
  neighborhood_in_sphere_room : plumbing.neighborhood ⊆ sphere_room.room
  cell_inside : mixedCell plumbing ⊆ V
  sphere_remainder_disjoint : Disjoint (mixedCell plumbing)
    (S '' (addedSphereSourceParam s '' ball (0 : ℂ) 1)ᶜ)
  sphere_original_preimage : S ⁻¹' mixedCell plumbing =
    addedSphereSourceParam s '' closedBall (0 : ℂ) plumbing.plumbing.radius
  disk_original_preimage : complexLens ∩ correctedMixedDisk C ⁻¹' mixedCell plumbing =
    closedBall (lowerTwistFitSource C.δ a) plumbing.plumbing.radius
  sphere_model_image : plumbing.plumbing.normalForm.chart '' (range S ∩ mixedCell plumbing) =
    rightCore plumbing.plumbing.radius
  disk_model_image : plumbing.plumbing.normalForm.chart ''
      (correctedMixedDisk C '' complexLens ∩ mixedCell plumbing) = leftCore plumbing.plumbing.radius
  common_image : (correctedMixedDisk C '' complexLens ∩ range S) ∩ mixedCell plumbing =
    {correctedMixedDisk C (lowerTwistFitSource C.δ a)}

def nativeWhitneyAddedClosedMixedCellTarget : Prop :=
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
    IsOpen V → d x ∈ V → Nonempty (AddedClosedMixedCell C a s hs V)

end Poincare4D.ActualNativeWhitneyAddedClosedMixedCell
#print axioms Poincare4D.ActualNativeWhitneyAddedClosedMixedCell.nativeWhitneyAddedClosedMixedCellTarget
