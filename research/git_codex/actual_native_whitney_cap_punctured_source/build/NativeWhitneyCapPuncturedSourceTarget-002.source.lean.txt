import NativeWhitneyCapLedgerFromPairTarget
import NativeWhitneyCapUniquePairsTarget
import ActualSelfPairsTarget
import NativeWhitneyCapClosedCellsTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCapPuncturedSource
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs sphereDoubleImages)
open ActualImmersionSelfPairs (doublePointImages NativeSelfTransverse tangentTransport selfPairs)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistSphereReadRetained (correctedSphereRead correctedAddedHitGeometry)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell correctedMixedDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualFiniteTripleExclusion (selfTriples)
open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)

open ActualNativeWhitneyCapClosedCells (CapInteriorPairs CapClosedCellFamily)

/-- Remove actual open feet at the finite interior cap hits; keep every rim. -/
def capPuncturedSource {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {β g : ℂ → X} {R : ℝ} {Q : Set X} (N : CapClosedCellFamily β g R Q) : Set ℂ :=
  complexLens \ ⋃ p : CapInteriorPairs β g R, ball p.val.1 (N.localData p).plumbing.radius

def capPuncturedSourceProperty {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {β g : ℂ → X} {R : ℝ} {Q : Set X} (N : CapClosedCellFamily β g R Q) : Prop :=
  IsCompact (capPuncturedSource N) ∧ frontier complexLens ⊆ capPuncturedSource N ∧
  (∀ p, capPuncturedSource N ∩ β ⁻¹' mixedCell (N.localData p) =
    sphere p.val.1 (N.localData p).plumbing.radius) ∧
  Disjoint (β '' (capPuncturedSource N ∩ interior complexLens)) (g '' closedBall (0 : ℂ) R)

def nativeWhitneyCapPuncturedSourceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β g : ℂ → X) (R : ℝ) (Q : Set X) (N : CapClosedCellFamily β g R Q),
    capPuncturedSourceProperty N

def nativeWhitneyCapPuncturedFromPairTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) (μ : ℤ),
    0 < R → ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) → (∀ z, JFour.IsInteriorPoint (S z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (spherePairs S).Finite → (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    matchedCircleWithBothThickeningsForPairProperty S g R E i j →
    (μ = 1 ∨ μ = -1) →
    (∀ v w, positiveFrame (E i).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2 (E i).property v w = -μ) →
    (∀ v w, positiveFrame (E j).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2 (E j).property v w = μ) →
    ∃ (D : ProtectedOriginalSignedBoundaryData S g R E i j)
      (C : CorrectedOriginalWhitneyData D),
      let d := correctedMixedDisk C
      let x := fun q : addedSource C.m => lowerTwistFitSource C.δ q.val
      correctedSphereRead C ∧ correctedAddedHitGeometry C ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) ∧
      ∃ (s : addedSource C.m → CellBoundary 3) (h : ∀ q, S (s q) = d (x q))
        (V : addedSource C.m → Set X)
        (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q)),
        let Q := ⋃ q, mixedCell (P q).plumbing
        (addedSource C.m).Finite ∧ Injective (d ∘ x) ∧
        Pairwise (fun q q' => Disjoint (mixedCell (P q).plumbing) (mixedCell (P q').plumbing)) ∧
        IsCompact Q ∧ Disjoint Q (d '' frontier complexLens ∪
          (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)) ∧
        ∃ (O : Set ℂ) (β : ℂ → X),
          let feet := (Prod.fst '' selfPairs β complexLens) ∪
            (Prod.snd '' selfPairs β complexLens)
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ interior complexLens ∧
          RelativeReplacement d β O ∧ EqOn β d (closure O)ᶜ ∧
          (∀ z ∈ frontier complexLens, β =ᶠ[𝓝 z] d) ∧
          EqOn β D.β (frontier complexLens) ∧
          ContMDiff IPlane JFour ∞ β ∧
          (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) ∧
          (∀ z ∈ complexLens, JFour.IsInteriorPoint (β z)) ∧
          NativeSelfTransverse β complexLens ∧ selfTriples β complexLens = ∅ ∧
          (selfPairs β complexLens).Finite ∧
          (doublePointImages β complexLens).Finite ∧ feet.Finite ∧ feet ⊆ interior complexLens ∧
          (∀ z ∈ frontier complexLens, ∀ y ∈ complexLens, β z = β y → z = y) ∧
          MapsTo β (closure O) Qᶜ ∧
          MapsTo β (closure O)
            (Q ∪ (g '' sphere (0 : ℂ) R ∪ doublePointImages g (closedBall (0 : ℂ) R)))ᶜ ∧
          (∀ z ∈ interior complexLens, β z ∈ g '' closedBall (0 : ℂ) R → z ∈ O) ∧
          (∀ q, complexLens ∩ β ⁻¹' mixedCell (P q).plumbing =
            closedBall (x q) (P q).plumbing.plumbing.radius ∧
            β '' complexLens ∩ mixedCell (P q).plumbing =
              d '' complexLens ∩ mixedCell (P q).plumbing) ∧
          PlaneMixedSurjectiveOn β g (interior complexLens ×ˢ closedBall (0 : ℂ) R) ∧
          (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, ∀ hg : g y = β z,
            IsCompl (mfderiv IPlane JFour β z).range
              (((tangentTransport hg).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
          {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧
            p.2 ∈ closedBall (0 : ℂ) R ∧ β p.1 = g p.2}.Finite ∧
          Disjoint (β '' interior complexLens) (g '' sphere (0 : ℂ) R) ∧
          Disjoint (β '' interior complexLens) (doublePointImages g (closedBall (0 : ℂ) R)) ∧
          (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, β z = g y →
            y ∈ ball (0 : ℂ) R ∧
            (∀ y' ∈ closedBall (0 : ℂ) R, g y' = g y → y' = y) ∧
            (∀ z' ∈ complexLens, β z' = β z → z' = z)) ∧
          ∃ N : CapClosedCellFamily β g R Q, capPuncturedSourceProperty N

end Poincare4D.ActualNativeWhitneyCapPuncturedSource
#print axioms Poincare4D.ActualNativeWhitneyCapPuncturedSource.nativeWhitneyCapPuncturedSourceTarget
#print axioms Poincare4D.ActualNativeWhitneyCapPuncturedSource.nativeWhitneyCapPuncturedFromPairTarget
