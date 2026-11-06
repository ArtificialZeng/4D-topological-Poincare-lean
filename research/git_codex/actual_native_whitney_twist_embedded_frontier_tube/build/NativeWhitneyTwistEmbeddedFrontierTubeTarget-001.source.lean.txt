import NativeWhitneyTwistCoordinateTubeTarget
import NativeWhitneyTwistFrontierCollarTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistEmbeddedFrontierTube
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyTwistCoordinateTube (CorrectedWhitneyCoordinateTube)
open ActualWholeWhitneyBoundarySection (complexLens)

/-- Restrict the literal supplied physical tube to one uniform radius around
its compact original frontier. The entire closed buffer stays in the given
ambient separator of the corrected disk exterior. -/
def nativeWhitneyTwistEmbeddedFrontierTubeTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D) (T : CorrectedWhitneyCoordinateTube C)
    (U : Set ℂ) (V : Set X),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let F := planeCoordinates ⁻¹' frontier lens
    IsOpen U → F ⊆ U → IsEmbedding (fun z : U => d z.val) →
    IsOpen V → d '' F ⊆ V → Disjoint V (d '' (complexLens \ U)) →
    ∃ (W : Set ℂ) (ρ : ℝ),
      IsOpen W ∧ F ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
      0 < ρ ∧ ρ < T.radius ∧
      (closure W ×ˢ closedBall (0 : ℂ) ρ) ⊆ (T.room ×ˢ ball (0 : ℂ) T.radius) ∧
      T.map '' (closure W ×ˢ closedBall (0 : ℂ) ρ) ⊆ V ∧
      InjOn T.map (closure W ×ˢ closedBall (0 : ℂ) ρ) ∧
      IsOpenEmbedding (fun p : W ×ˢ ball (0 : ℂ) ρ => T.map p.val) ∧
      Disjoint (T.map '' (closure W ×ˢ closedBall (0 : ℂ) ρ)) (d '' (complexLens \ U))

end Poincare4D.ActualNativeWhitneyTwistEmbeddedFrontierTube
#print axioms Poincare4D.ActualNativeWhitneyTwistEmbeddedFrontierTube.nativeWhitneyTwistEmbeddedFrontierTubeTarget
