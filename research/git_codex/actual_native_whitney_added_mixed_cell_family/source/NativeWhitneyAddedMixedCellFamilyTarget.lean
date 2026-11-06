import NativeWhitneyTwistAddedNativePairsTarget
import NativeWhitneyAddedClosedMixedCellTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyAddedMixedCellFamily
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistSphereReadRetained (correctedAddedHitGeometry)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell correctedMixedDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs sphereDoubleImages)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

/-- The labels are precisely the fitted new labels. Each closed cell uses
its own original sphere source and preserves both whole-source preimages. -/
def nativeWhitneyAddedMixedCellFamilyTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    ContMDiff SphereModel JFour ∞ S → (∀ s, Injective (mfderiv SphereModel JFour S s)) →
    Continuous g → (spherePairs S).Finite → correctedAddedHitGeometry C →
    let d := correctedMixedDisk C
    let center := fun q : addedSource C.m => d (lowerTwistFitSource C.δ q.val)
    let protectedSet := d '' frontier complexLens ∪
      (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)
    ∃ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ q : addedSource C.m, S (s q) = center q)
      (V : addedSource C.m → Set X)
      (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q)),
      (addedSource C.m).Finite ∧ Injective center ∧
      (∀ q, IsOpen (V q) ∧ center q ∈ V q ∧ Disjoint (V q) protectedSet) ∧
      Pairwise (fun q q' => Disjoint (V q) (V q')) ∧
      Pairwise (fun q q' => Disjoint (mixedCell (P q).plumbing) (mixedCell (P q').plumbing)) ∧
      IsCompact (⋃ q, mixedCell (P q).plumbing) ∧
      Disjoint (⋃ q, mixedCell (P q).plumbing) protectedSet

end Poincare4D.ActualNativeWhitneyAddedMixedCellFamily
#print axioms Poincare4D.ActualNativeWhitneyAddedMixedCellFamily.nativeWhitneyAddedMixedCellFamilyTarget
