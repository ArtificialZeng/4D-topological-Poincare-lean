import NativeWhitneyPipingPhysicalArcTarget
import NativeWhitneyCapUniqueFromPairTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyPipingCellAvoidance
open WholeWhitneyCollar (upper)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualImmersionSelfPairs (selfPairs)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

/-- The full physical read of the chosen arc, plus avoidance of B at every
actual parameter including the endpoints. -/
def pipingArcAvoidanceRead {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {E : ι ≃ expandedSphereHits S g R} {i j : ι}
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (β : ℂ → X) (p y : ℂ) (t₀ : ℝ) (B : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  let q := planeCoordinates.symm (upper t₀)
  let cap := g '' closedBall (0 : ℂ) R
  γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧ ContDiff ℝ ∞ γ ∧
  (∀ t : ℝ, deriv γ t ≠ 0) ∧
  (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens) ∧
  deriv (pipingUpperHeight ∘ γ) 1 =
    (planeCoordinates (deriv γ 1)).2 - (1-2*t₀)*(planeCoordinates (deriv γ 1)).1 ∧
  0 < deriv (pipingUpperHeight ∘ γ) 1 ∧
  ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (β ∘ γ) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour (β ∘ γ) t (1 : ℝ) ≠ 0) ∧
  IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 => β (γ t.val)) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ complexLens, β w = β (γ t) → w = γ t) ∧
  β (γ 0) = g y ∧ β (γ 1) = g (D.Δ t₀) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, β (γ t) ∈ cap ↔ t = 0 ∨ t = 1) ∧
  (β ∘ γ) '' Icc (0 : ℝ) 1 ∩ cap = {g y,g (D.Δ t₀)} ∧
  (∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ B)

def nativeWhitneyPipingArcFiniteAvoidanceTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D)
    (β : ℂ → X) (O : Set ℂ),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let hits := {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧
      z.2 ∈ closedBall (0 : ℂ) R ∧ β z.1 = g z.2}
    closure O ⊆ interior complexLens → EqOn β d (closure O)ᶜ →
    ContMDiff IPlane JFour ∞ β →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) →
    (∀ z ∈ frontier complexLens, ∀ w ∈ complexLens, β z = β w → z = w) →
    (selfPairs β complexLens).Finite → hits.Finite →
    ∀ (p y : ℂ) (t₀ : ℝ), (p,y) ∈ hits →
    (∀ w ∈ complexLens, β w = β p → w = p) →
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    ∀ B : Set ℂ, B.Finite → p ∉ B → planeCoordinates.symm (upper t₀) ∉ B →
      ∃ γ : ℝ → ℂ, pipingArcAvoidanceRead D β p y t₀ B γ

/-- No arbitrary prechosen arc is used. Choose the arc off the actual finite
centers, then shrink the same cells off the entire compact physical trace. -/
def nativeWhitneyPipingCellAvoidanceTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D)
    (β : ℂ → X) (O : Set ℂ),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let cap := g '' closedBall (0 : ℂ) R
    let hits := {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧
      z.2 ∈ closedBall (0 : ℂ) R ∧ β z.1 = g z.2}
    closure O ⊆ interior complexLens → EqOn β d (closure O)ᶜ →
    ContMDiff IPlane JFour ∞ β →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) →
    (∀ z ∈ frontier complexLens, ∀ w ∈ complexLens, β z = β w → z = w) →
    (selfPairs β complexLens).Finite → hits.Finite →
    let x := fun a : addedSource C.m => lowerTwistFitSource C.δ a.val
    ∀ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ a, S (s a) = d (x a))
      (V : addedSource C.m → Set X)
      (P : ∀ a : addedSource C.m, AddedClosedMixedCell C a.val (s a) (h a) (V a)),
    let Q := ⋃ a, mixedCell (P a).plumbing
    (addedSource C.m).Finite →
    Pairwise (fun a a' => Disjoint (mixedCell (P a).plumbing) (mixedCell (P a').plumbing)) →
    Disjoint Q (d '' frontier complexLens ∪ cap) →
    MapsTo β (closure O) Qᶜ →
    (∀ a, complexLens ∩ β ⁻¹' mixedCell (P a).plumbing =
      closedBall (x a) (P a).plumbing.plumbing.radius) →
    ∀ (p y : ℂ) (t₀ : ℝ), (p,y) ∈ hits →
    (∀ w ∈ complexLens, β w = β p → w = p) →
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    ∃ γ : ℝ → ℂ, pipingArcAvoidanceRead D β p y t₀ (range x) γ ∧
      ∃ P' : ∀ a : addedSource C.m, AddedClosedMixedCell C a.val (s a) (h a) (V a),
        let trace := (β ∘ γ) '' Icc (0 : ℝ) 1
        let Q' := ⋃ a, mixedCell (P' a).plumbing
        IsCompact trace ∧
        (∀ a, (P' a).sphere_room = (P a).sphere_room ∧
          (P' a).plumbing.plumbing.normalForm = (P a).plumbing.plumbing.normalForm ∧
          (P' a).plumbing.plumbing.radius < (P a).plumbing.plumbing.radius ∧
          (P' a).plumbing.neighborhood ⊆ (P a).plumbing.neighborhood ∩ traceᶜ ∧
          mixedCell (P' a).plumbing ⊆ mixedCell (P a).plumbing ∧
          complexLens ∩ β ⁻¹' mixedCell (P' a).plumbing =
            closedBall (x a) (P' a).plumbing.plumbing.radius ∧
          β '' complexLens ∩ mixedCell (P' a).plumbing =
            d '' complexLens ∩ mixedCell (P' a).plumbing) ∧
        Pairwise (fun a a' => Disjoint (mixedCell (P' a).plumbing) (mixedCell (P' a').plumbing)) ∧
        IsCompact Q' ∧ Q' ⊆ Q ∧ Disjoint Q' trace

end Poincare4D.ActualNativeWhitneyPipingCellAvoidance
#print axioms Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingArcFiniteAvoidanceTarget
#print axioms Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingCellAvoidanceTarget
