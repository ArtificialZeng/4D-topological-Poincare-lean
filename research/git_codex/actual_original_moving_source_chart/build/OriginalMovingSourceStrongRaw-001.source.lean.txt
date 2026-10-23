import OriginalMovingSourceMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalMovingSourceChart
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization CleanArcRealization ActualNativeRoundPositionProducer
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Strong right source-chart output retains the literal inverse variation
for the SAME cM that has the required J and Uχ. The minimal spec is unchanged. -/
theorem actual_original_moving_source_chart_strong :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk W.collar F N)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞),
    (planeCoordinates ⁻¹' frontier lens) ×ˢ ({0} : Set ℂ) ⊆ Φ.source →
    (∀ z ∈ planeCoordinates ⁻¹' lens, Φ (z,0) = B.beta z) →
    ∃ cM : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞,
    ∃ J : Set ℝ, ∃ Uχ : Set ℂ,
      IsOpen J ∧ Icc (-1:ℝ) 1 ⊆ J ∧
      (∀ t ∈ J, (t:ℂ) ∈ cM.target) ∧
      (∀ t : ℝ, cM.symm (t:ℂ) = γR ((t+1)/2)) ∧
      (∀ t : unitInterval, γR t ∈ cM.source ∧
        cM (γR t) = ((2*(t:ℝ)-1:ℝ):ℂ)) ∧
      (∀ t ∈ J, originalSphereMap Q S b (cM.symm (t:ℂ)) =
        globalHalfDiskMap B.beta (t:ℂ)) ∧
      IsOpen Uχ ∧ Complex.ofReal '' Icc (-1:ℝ) 1 ⊆ Uχ ∧
      Uχ ⊆ cM.target ∧
      ContMDiffOn IPlane JFour ∞ (originalSphereMap Q S b ∘ cM.symm) Uχ ∧
      MapsTo (originalSphereMap Q S b ∘ cM.symm) Uχ Φ.target ∧
      (∀ z : ℂ, cM.symm z =
        CanonicalSphereArcNormal.sphereVariation γR ((z.re+1)/2,z.im))
 :=
  originalMovingSourceChartStrongTarget_holds

#print axioms actual_original_moving_source_chart_strong
#print actual_original_moving_source_chart_strong

end Poincare4D.ActualOriginalMovingSourceChart
