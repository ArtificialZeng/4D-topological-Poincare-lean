import NativeWhitneyAddedMixedCellFamilyTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyPuncturedCorrectedLens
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

/-- The simultaneous original punctures and literal chart reads for the
subsequent attachment. Old intersections outside these cells are allowed. -/
def nativeWhitneyPuncturedCorrectedLensTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    ContMDiff SphereModel JFour ∞ S → (∀ s, Injective (mfderiv SphereModel JFour S s)) →
    Continuous g → (spherePairs S).Finite → correctedAddedHitGeometry C →
    let d := correctedMixedDisk C
    let x := fun q : addedSource C.m => lowerTwistFitSource C.δ q.val
    ∃ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ q, S (s q) = d (x q))
      (V : addedSource C.m → Set X)
      (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q)),
      let r := fun q => (P q).plumbing.plumbing.radius
      let K := fun q => mixedCell (P q).plumbing
      let A := complexLens \ ⋃ q, ball (x q) (r q)
      (addedSource C.m).Finite ∧ Injective (d ∘ x) ∧
      (∀ q, IsOpen (V q) ∧ d (x q) ∈ V q ∧ Disjoint (V q)
        (d '' frontier complexLens ∪ (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S))) ∧
      Pairwise (fun q q' => Disjoint (V q) (V q')) ∧
      Pairwise (fun q q' => Disjoint (K q) (K q')) ∧
      IsCompact (⋃ q, K q) ∧ Disjoint (⋃ q, K q)
        (d '' frontier complexLens ∪ (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)) ∧
      Pairwise (fun q q' => Disjoint (closedBall (x q) (r q)) (closedBall (x q') (r q'))) ∧
      IsCompact A ∧ frontier complexLens ⊆ A ∧
      ∀ q, A ∩ d ⁻¹' K q = sphere (x q) (r q) ∧
        ∀ z ∈ sphere (x q) (r q),
          d z ∈ K q \ range S ∧ (P q).plumbing.plumbing.normalForm.chart (d z) = (z - x q,0)

end Poincare4D.ActualNativeWhitneyPuncturedCorrectedLens
#print axioms Poincare4D.ActualNativeWhitneyPuncturedCorrectedLens.nativeWhitneyPuncturedCorrectedLensTarget
