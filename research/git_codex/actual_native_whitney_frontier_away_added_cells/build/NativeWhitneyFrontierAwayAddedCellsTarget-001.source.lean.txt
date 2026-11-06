import NativeWhitneyAddedMixedCellFamilyTarget
import NativeWhitneyPrescribedEmbeddedFrontierTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyFrontierAwayAddedCells
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyTwistCoordinateTube (CorrectedWhitneyCoordinateTube)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame)
open ActualNativeWhitneyTwistPrescribedTube (prescribedTubeMap)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualNormalQuotientBundle (NormalTotal)

open ActualBoundaryTwistStrip (Plane)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

/-- Shrink around the literal original frontier of the same corrected disk
while retaining its actual prescribed tube and avoiding the full compact
union of the actual dependent closed-cell family. -/
def nativeWhitneyFrontierAwayAddedCellsTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let J := planeCoordinates ⁻¹' frontier lens
    ∀ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ q : addedSource C.m, S (s q) = d (lowerTwistFitSource C.δ q.val))
      (room : addedSource C.m → Set X)
      (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (room q)),
      let K := ⋃ q, mixedCell (P q).plumbing
      IsCompact K → Disjoint K (d '' frontier complexLens) →
      ∃ (T : CorrectedWhitneyCoordinateTube C)
        (F : WhitneyContinuousNormalFrame C.coordinates C.extension)
        (H : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ))
        (U : Set ℂ) (V : Set X) (W : Set ℂ) (ρ : ℝ),
        IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ J ⊆ W ∧
        IsCompact (closure W) ∧ closure W ⊆ U ∧ 0 < ρ ∧
        IsCompact (closure W ×ˢ closedBall (0 : ℂ) ρ) ∧
        (closure W ×ˢ closedBall (0 : ℂ) ρ) ⊆ H.source ∧
        MapsTo H (closure W ×ˢ closedBall (0 : ℂ) ρ) (T.room ×ˢ ball 0 T.radius) ∧
        (T.map ∘ H) '' (closure W ×ˢ closedBall (0 : ℂ) ρ) ⊆ V ∧
        InjOn (T.map ∘ H) (closure W ×ˢ closedBall (0 : ℂ) ρ) ∧
        IsOpenEmbedding (fun p : W ×ˢ ball (0 : ℂ) ρ => T.map (H p.val)) ∧
        Disjoint ((T.map ∘ H) '' (closure W ×ˢ closedBall (0 : ℂ) ρ)) (d '' (complexLens \ U)) ∧
        Disjoint ((T.map ∘ H) '' (closure W ×ˢ closedBall (0 : ℂ) ρ)) K ∧
        (∀ z ∈ closure W, T.map (H (z,0)) = d z) ∧
        (∀ (z : complexLens) (w : ℂ), T.map (H ((z : ℂ),w)) = prescribedTubeMap T F (z,w)) ∧
        (∀ (z : complexLens) (w : ℂ),
          Submodule.Quotient.mk
            (mfderiv IPlane JFour (fun a : ℂ => T.map (H ((z : ℂ),a))) 0 w) = F.fiber z w) ∧
        ∀ p : Frontier,
          (⟨frontierBase p, Submodule.Quotient.mk
            (mfderiv IPlane JFour (fun a : ℂ => T.map (H (↑(frontierBase p),a))) 0 (1 : ℂ))⟩ :
              NormalTotal d complexLens) =
          ⟨frontierBase p,Submodule.Quotient.mk
            (tangentSpaceCast JFour (D.β (frontierBase p)) (d (frontierBase p)) (D.lift p))⟩

end Poincare4D.ActualNativeWhitneyFrontierAwayAddedCells
#print axioms Poincare4D.ActualNativeWhitneyFrontierAwayAddedCells.nativeWhitneyFrontierAwayAddedCellsTarget
