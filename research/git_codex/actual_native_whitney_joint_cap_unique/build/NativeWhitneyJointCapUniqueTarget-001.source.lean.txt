import NativeWhitneyJointCapLedgerTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeWhitneyJointGeneralPosition

open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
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

/-- Preserve the exact original sphere ledger through a smaller cap-uniqueness perturbation. -/
def nativeWhitneyJointCapUniqueTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    0 < R → ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    let d := correctedMixedDisk C
    let x := fun q : addedSource C.m => lowerTwistFitSource C.δ q.val
    ∀ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ q, S (s q) = d (x q))
      (V : addedSource C.m → Set X)
      (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q))
      (A O : Set ℂ) (β₁ : ℂ → X),
      let M := fun q => mixedCell (P q).plumbing
      let ρ := fun q => (P q).plumbing.plumbing.radius
      let Q := ⋃ q, M q
      let K := closedBall (0 : ℂ) R
      let cap := g '' K
      let H := Q ∪ (g '' sphere (0 : ℂ) R ∪ doublePointImages g K)
      IsOpen O → complexLens \ A ⊆ O → closure O ⊆ interior complexLens →
      IsCompact Q → originalJointCapLedgerRead S g d β₁ R A O Q →
      originalJointCapCellRead β₁ d x M ρ →
      ∃ (O' : Set ℂ) (β : ℂ → X),
        IsOpen O' ∧ IsCompact (closure O') ∧
        closure O' ⊆ (O ∩ (closure A)ᶜ) ∩ β₁ ⁻¹' (range S)ᶜ ∧
        RelativeReplacement β₁ β O' ∧
        MapsTo β (closure O') (range S ∪ H)ᶜ ∧
        originalJointCapLedgerRead S g d β R A O Q ∧
        originalJointCapCellRead β d x M ρ ∧
        MapsTo β (closure O) Hᶜ ∧
        (∀ z ∈ interior complexLens, β z ∈ cap → z ∈ O') ∧
        complexLens ∩ β ⁻¹' range S = complexLens ∩ β₁ ⁻¹' range S ∧
        (∀ z ∈ complexLens ∩ β₁ ⁻¹' range S, β =ᶠ[𝓝 z] β₁) ∧
        (∀ z ∈ interior complexLens, ∀ y ∈ K, β z = g y →
          ∀ z' ∈ complexLens, β z' = β z → z' = z)

end Poincare4D.ActualNativeWhitneyJointGeneralPosition

#print axioms Poincare4D.ActualNativeWhitneyJointGeneralPosition.nativeWhitneyJointCapUniqueTarget
