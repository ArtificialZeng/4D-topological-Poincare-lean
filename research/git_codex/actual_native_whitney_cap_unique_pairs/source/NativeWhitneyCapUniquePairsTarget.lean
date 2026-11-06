import NativeWhitneyCleanCapLedgerTarget
import NativeWhitneyCapSphereTransportTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCapUniquePairs
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell correctedMixedDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualImmersionSelfPairs (NativeSelfTransverse tangentTransport doublePointImages)
open ActualFiniteTripleExclusion (selfTriples)
open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

/-- Each actual interior cap crossing of the final relative immersion has
one source in the whole Whitney lens and one source in the whole cap.
The original corrected disk, cap and selected closed cells are retained. -/
def nativeWhitneyCapUniquePairsTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    0 < R → ContMDiff IPlane JFour ∞ g → (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    let d := correctedMixedDisk C
    let x := fun q : addedSource C.m => lowerTwistFitSource C.δ q.val
    ∀ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ q, S (s q) = d (x q))
      (V : addedSource C.m → Set X)
      (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q))
      (A O : Set ℂ),
      let cap := g '' closedBall (0 : ℂ) R
      let Q := ⋃ q, mixedCell (P q).plumbing
      let K := complexLens \ A
      let H := Q ∪ (g '' sphere (0 : ℂ) R ∪ doublePointImages g (closedBall (0 : ℂ) R))
      IsOpen A → IsOpen O → K ⊆ O → closure O ⊆ interior complexLens →
      (∀ z ∈ closure A ∩ interior complexLens, d z ∉ cap) →
      IsCompact Q → MapsTo d (closure O) Qᶜ →
      ∃ β : ℂ → X,
        ContMDiff IPlane JFour ∞ β ∧
        (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) ∧
        (∀ z ∈ complexLens, JFour.IsInteriorPoint (β z)) ∧
        NativeSelfTransverse β complexLens ∧ selfTriples β complexLens = ∅ ∧
        (∀ z ∈ frontier complexLens, ∀ y ∈ complexLens, β z = β y → z = y) ∧
        RelativeReplacement d β O ∧ EqOn β d (closure O)ᶜ ∧
        MapsTo β (closure O) Qᶜ ∧ MapsTo β (closure O) Hᶜ ∧
        (∀ q, complexLens ∩ β ⁻¹' mixedCell (P q).plumbing =
          closedBall (x q) (P q).plumbing.plumbing.radius ∧
          β '' complexLens ∩ mixedCell (P q).plumbing =
            d '' complexLens ∩ mixedCell (P q).plumbing) ∧
        (∀ z ∈ interior complexLens, β z ∈ cap → z ∈ O) ∧
        PlaneMixedSurjectiveOn β g (interior complexLens ×ˢ closedBall (0 : ℂ) R) ∧
        (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, ∀ hg : g y = β z,
          IsCompl (mfderiv IPlane JFour β z).range
            (((tangentTransport hg).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
        {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧
          p.2 ∈ closedBall (0 : ℂ) R ∧ β p.1 = g p.2}.Finite
        ∧ Disjoint (β '' interior complexLens) (g '' sphere (0 : ℂ) R)
        ∧ Disjoint (β '' interior complexLens) (doublePointImages g (closedBall (0 : ℂ) R))
        ∧ ∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, β z = g y →
          y ∈ ball (0 : ℂ) R ∧ (∀ y' ∈ closedBall (0 : ℂ) R, g y' = g y → y' = y)
        ∧ ∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, β z = g y →
          ∀ z' ∈ complexLens, β z' = β z → z' = z

end Poincare4D.ActualNativeWhitneyCapUniquePairs
#print axioms Poincare4D.ActualNativeWhitneyCapUniquePairs.nativeWhitneyCapUniquePairsTarget
