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

theorem nativeWhitneyJointCapLedgerTarget_literal :
    nativeWhitneyJointCapLedgerTarget ↔
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    0 < R → ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (univ : Set (expandedSphereHits S g R)).Finite →
    (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    let d := correctedMixedDisk C
    let x := fun q : addedSource C.m => lowerTwistFitSource C.δ q.val
    ∀ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ q, S (s q) = d (x q))
      (V : addedSource C.m → Set X)
      (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q))
      (A O : Set ℂ),
      let M := fun q => mixedCell (P q).plumbing
      let ρ := fun q => (P q).plumbing.plumbing.radius
      let Q := ⋃ q, M q
      let cap := g '' closedBall (0 : ℂ) R
      let Kres := complexLens \ A
      let Bann := closure O ∩ closure A
      IsOpen A → IsOpen O → Kres ⊆ O → closure O ⊆ interior complexLens →
      (∀ z ∈ closure A ∩ interior complexLens, d z ∉ cap ∧
        (d z ∈ range S → z ∈ range x)) →
      MapsTo d Bann (cap ∪ range S)ᶜ →
      IsCompact Q → MapsTo d (closure O) Qᶜ →
      ∃ β₁ : ℂ → X, (
  let K := closedBall (0 : ℂ) R
  let cap := g '' K
  let Kres := complexLens \ A
  let qR := fun p : CellBoundary 3 => R • CompressionSphere.sxy p
  ContMDiff IPlane JFour ∞ β₁ ∧
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β₁ z)) ∧
  (∀ z ∈ complexLens, JFour.IsInteriorPoint (β₁ z)) ∧
  NativeSelfTransverse β₁ complexLens ∧ selfTriples β₁ complexLens = ∅ ∧
  (∀ z ∈ frontier complexLens, ∀ z' ∈ complexLens, β₁ z = β₁ z' → z = z') ∧
  RelativeReplacement d β₁ O ∧ EqOn β₁ d (closure O)ᶜ ∧
  MapsTo β₁ (closure O) Qᶜ ∧
  (∀ z ∈ interior complexLens, β₁ z ∈ cap → z ∈ complexLens \ closure A) ∧
  PlaneMixedSurjectiveOn β₁ g (interior complexLens ×ˢ K) ∧
  (∀ z ∈ interior complexLens, ∀ y ∈ K, ∀ he : g y = β₁ z,
    IsCompl (mfderiv IPlane JFour β₁ z).range
      (((tangentTransport he).toContinuousLinearMap.comp
        (mfderiv IPlane JFour g y)).range)) ∧
  {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧ p.2 ∈ K ∧ β₁ p.1 = g p.2}.Finite ∧
  Disjoint (β₁ '' interior complexLens) (g '' sphere (0 : ℂ) R) ∧
  Disjoint (β₁ '' interior complexLens) (doublePointImages g K) ∧
  (∀ z ∈ interior complexLens, ∀ y ∈ K, β₁ z = g y →
    y ∈ ball (0 : ℂ) R ∧ (∀ y' ∈ K, g y' = g y → y' = y)) ∧
  NativeMixedSurjectiveOn β₁ S (Kres ×ˢ univ) ∧
  NativeMixedSurjectiveOn β₁ (g ∘ qR) (Kres ×ˢ univ) ∧
  {z : ℂ | z ∈ interior complexLens ∧ β₁ z ∈ range S}.Finite ∧
  Disjoint (β₁ '' interior complexLens) (range S ∩ cap)
  ) ∧ (
∀ q, complexLens ∩ β₁ ⁻¹' M q = closedBall (x q) (ρ q) ∧
    β₁ '' complexLens ∩ M q = d '' complexLens ∩ M q
  ) := Iff.rfl

end Poincare4D.ActualNativeWhitneyJointGeneralPosition
#print axioms Poincare4D.ActualNativeWhitneyJointGeneralPosition.nativeWhitneyJointCapLedgerTarget_literal
