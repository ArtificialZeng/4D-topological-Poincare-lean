import NativeWhitneyAddedMixedCellFamilyTarget
import OriginalMixedPreparationTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCapTransverseLedger
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell correctedMixedDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualImmersionSelfPairs (NativeSelfTransverse tangentTransport)
open ActualFiniteTripleExclusion (selfTriples)
open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

/-- A finite transverse ledger for the whole cap against the actual lens
interior. The old boundary and all selected closed sphere cells are retained. -/
def nativeWhitneyCapTransverseLedgerTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    ContMDiff IPlane JFour ∞ g →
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
        MapsTo β (closure O) Qᶜ ∧
        (∀ q, complexLens ∩ β ⁻¹' mixedCell (P q).plumbing =
          closedBall (x q) (P q).plumbing.plumbing.radius ∧
          β '' complexLens ∩ mixedCell (P q).plumbing =
            d '' complexLens ∩ mixedCell (P q).plumbing) ∧
        (∀ z ∈ interior complexLens, β z ∈ cap → z ∈ K) ∧
        PlaneMixedSurjectiveOn β g (interior complexLens ×ˢ closedBall (0 : ℂ) R) ∧
        (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, ∀ hg : g y = β z,
          IsCompl (mfderiv IPlane JFour β z).range
            (((tangentTransport hg).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
        {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧
          p.2 ∈ closedBall (0 : ℂ) R ∧ β p.1 = g p.2}.Finite

end Poincare4D.ActualNativeWhitneyCapTransverseLedger
#print axioms Poincare4D.ActualNativeWhitneyCapTransverseLedger.nativeWhitneyCapTransverseLedgerTarget
