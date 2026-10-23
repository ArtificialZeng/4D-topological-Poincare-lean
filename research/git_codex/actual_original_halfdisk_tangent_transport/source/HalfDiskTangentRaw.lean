import HalfDiskClosedSheetMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalHalfDiskTangentTransport
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualWhitneyCircle
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r s : ℝ} {O Q : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
    {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
    {a : NormalBall r} {b : NormalBall s} {A : TubeArcData O T Q S a b}
    {C : WholeCollar O T Q S a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

open ActualOpenEdgeWhitney

theorem actual_original_halfDisk_tangent_range (B : ProtectedGenericDisk C F N) :
  ∀ t ∈ Icc (-1:ℝ) 1,
    (mfderiv IPlane JFour
      (globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial) (t:ℂ)).range =
      (mfderiv planeModel JFour C.map (diam ((t+1)/2))).range ∧
    Injective (mfderiv IPlane JFour
      (globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial) (t:ℂ))
 := actualHalfDiskTangentTarget_holds B

theorem actual_original_halfDisk_closed_sheet_line :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (gammaL gammaR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set WholeWhitneyCollar.Plane)
    (B : ProtectedGenericDisk W.collar F N),
    RichBoundaryGeometry W → ∀ t ∈ Icc (-1:ℝ) 1,
      (mfderiv IPlane (𝓡∂ 4) (globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial) (t:ℂ)).range ⊓
        originalSheetTangent O T a (gammaL ((t+1)/2)) =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension ((t+1)/2) 1)
 := actualHalfDiskClosedSheetTarget_holds

end Poincare4D.ActualOriginalHalfDiskTangentTransport
#print axioms Poincare4D.ActualOriginalHalfDiskTangentTransport.actual_original_halfDisk_tangent_range
#print axioms Poincare4D.ActualOriginalHalfDiskTangentTransport.actual_original_halfDisk_closed_sheet_line
