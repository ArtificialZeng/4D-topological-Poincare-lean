import NativeWhitneyPipingCellAvoidanceTarget
import NativeFiniteWorkingCore
import WholeRegularArcTube

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyPipingWholeArcTube
open ManifoldRelativeImmersion (JFour)
open ManifoldArcRealization (ArcModel ArcParameters)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualWholeWhitneyBoundarySection (complexLens)

/-- The actual original physical tube, not just an auxiliary working-region map.
The same original axis is retained on an open germ at every original parameter. -/
def nativeWholeArcTubeRead {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (Γ : ℝ → X) (Q : Set X)
    (T : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (r : ℝ) : Prop :=
  0 < r ∧
  (∀ t ∈ Icc (0 : ℝ) 1, T (t,0) = Γ t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => T (s,0)) =ᶠ[𝓝 t] Γ) ∧
  (∀ q : ClosedArcTubeDomain r, (q.1.val,q.2.val) ∈ T.source) ∧
  IsClosedEmbedding (fun q : ClosedArcTubeDomain r => T (q.1.val,q.2.val)) ∧
  (∀ q : ClosedArcTubeDomain r, T (q.1.val,q.2.val) ∉ Q) ∧
  (∀ z ∈ T.source, JFour.IsInteriorPoint (T z))

/-- No global countability, complete metric, normal frame, or successful tube
is assumed. The compact original interior arc supplies its own work region. -/
def nativeWholeArcTubeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Γ : ℝ → X), ContMDiff 𝓘(ℝ,ℝ) JFour ∞ Γ →
    (∀ t ∈ Icc (0 : ℝ) 1, JFour.IsInteriorPoint (Γ t)) →
    (∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour Γ t (1 : ℝ) ≠ 0) →
    InjOn Γ (Icc (0 : ℝ) 1) →
    ∀ Q : Set X, IsCompact Q → Disjoint Q (Γ '' Icc (0 : ℝ) 1) →
    ∃ (T : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (r : ℝ),
      nativeWholeArcTubeRead Γ Q T r

/-- Consume the actual same physical piping arc. The interior-point condition
is precisely an existing field of the original relative cap-unique producer. -/
def nativeWhitneyPipingWholeArcTubeTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (β : ℂ → X) (p y : ℂ) (t₀ : ℝ) (B : Set ℂ) (γ : ℝ → ℂ),
    pipingArcAvoidanceRead D β p y t₀ B γ →
    (∀ z ∈ complexLens, JFour.IsInteriorPoint (β z)) →
    ∀ Q : Set X, IsCompact Q → Disjoint Q ((β ∘ γ) '' Icc (0 : ℝ) 1) →
    ∃ (T : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (r : ℝ),
      nativeWholeArcTubeRead (β ∘ γ) Q T r

end Poincare4D.ActualNativeWhitneyPipingWholeArcTube
#print axioms Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWholeArcTubeTarget
#print axioms Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWhitneyPipingWholeArcTubeTarget
