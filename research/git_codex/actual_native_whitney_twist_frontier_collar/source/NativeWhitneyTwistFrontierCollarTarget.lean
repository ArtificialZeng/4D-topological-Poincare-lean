import NativeWhitneyTwistCorrectPrescribedTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistFrontierCollar
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (complexLens)

/-- An embedded neighborhood of the literal frontier on the same corrected
Whitney immersion. The ambient room excludes the entire source exterior of
the chosen neighborhood inside the closed disk. -/
def nativeWhitneyTwistFrontierCollarTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let F := planeCoordinates ⁻¹' frontier lens
    ∃ (U : Set ℂ) (V : Set X),
      IsOpen U ∧ F ⊆ U ∧ IsCompact (closure U) ∧
      ContMDiff IPlane JFour ∞ d ∧
      (∀ z ∈ closure U, Injective (mfderiv IPlane JFour d z) ∧ JFour.IsInteriorPoint (d z)) ∧
      IsClosedEmbedding (fun z : closure U => d z.val) ∧
      IsEmbedding (fun z : U => d z.val) ∧
      EqOn d D.β F ∧
      IsOpen V ∧ d '' F ⊆ V ∧ V ⊆ {x | JFour.IsInteriorPoint x} ∧
      Disjoint V (d '' (complexLens \ U))

end Poincare4D.ActualNativeWhitneyTwistFrontierCollar
#print axioms Poincare4D.ActualNativeWhitneyTwistFrontierCollar.nativeWhitneyTwistFrontierCollarTarget
