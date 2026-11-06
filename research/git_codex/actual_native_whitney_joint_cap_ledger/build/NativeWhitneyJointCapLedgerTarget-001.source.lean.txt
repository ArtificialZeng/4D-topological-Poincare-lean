import NativeWhitneyCapUniquePairsTarget
import NativeWhitneyCapSphereTransportCore
import CrossFiniteOpenFamily
import ControlledMixedTripleCore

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

def originalJointCapCellRead {X κ : Type} [TopologicalSpace X]
    (β d : ℂ → X) (x : κ → ℂ) (M : κ → Set X) (r : κ → ℝ) : Prop :=
  ∀ q, complexLens ∩ β ⁻¹' M q = closedBall (x q) (r q) ∧
    β '' complexLens ∩ M q = d '' complexLens ∩ M q

def originalJointCapLedgerRead {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g d β : ℂ → X) (R : ℝ)
    (A O : Set ℂ) (Q : Set X) : Prop :=
  let K := closedBall (0 : ℂ) R
  let cap := g '' K
  let Kres := complexLens \ A
  let qR := fun p : CellBoundary 3 => R • CompressionSphere.sxy p
  ContMDiff IPlane JFour ∞ β ∧
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) ∧
  (∀ z ∈ complexLens, JFour.IsInteriorPoint (β z)) ∧
  NativeSelfTransverse β complexLens ∧ selfTriples β complexLens = ∅ ∧
  (∀ z ∈ frontier complexLens, ∀ z' ∈ complexLens, β z = β z' → z = z') ∧
  RelativeReplacement d β O ∧ EqOn β d (closure O)ᶜ ∧
  MapsTo β (closure O) Qᶜ ∧
  (∀ z ∈ interior complexLens, β z ∈ cap → z ∈ complexLens \ closure A) ∧
  PlaneMixedSurjectiveOn β g (interior complexLens ×ˢ K) ∧
  (∀ z ∈ interior complexLens, ∀ y ∈ K, ∀ he : g y = β z,
    IsCompl (mfderiv IPlane JFour β z).range
      (((tangentTransport he).toContinuousLinearMap.comp
        (mfderiv IPlane JFour g y)).range)) ∧
  {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧ p.2 ∈ K ∧ β p.1 = g p.2}.Finite ∧
  Disjoint (β '' interior complexLens) (g '' sphere (0 : ℂ) R) ∧
  Disjoint (β '' interior complexLens) (doublePointImages g K) ∧
  (∀ z ∈ interior complexLens, ∀ y ∈ K, β z = g y →
    y ∈ ball (0 : ℂ) R ∧ (∀ y' ∈ K, g y' = g y → y' = y)) ∧
  NativeMixedSurjectiveOn β S (Kres ×ˢ univ) ∧
  NativeMixedSurjectiveOn β (g ∘ qR) (Kres ×ˢ univ) ∧
  {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S}.Finite ∧
  Disjoint (β '' interior complexLens) (range S ∩ cap)

def nativeWhitneyJointCapLedgerTarget : Prop :=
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
      ∃ β₁ : ℂ → X, originalJointCapLedgerRead S g d β₁ R A O Q ∧
        originalJointCapCellRead β₁ d x M ρ

end Poincare4D.ActualNativeWhitneyJointGeneralPosition
#print axioms Poincare4D.ActualNativeWhitneyJointGeneralPosition.nativeWhitneyJointCapLedgerTarget
