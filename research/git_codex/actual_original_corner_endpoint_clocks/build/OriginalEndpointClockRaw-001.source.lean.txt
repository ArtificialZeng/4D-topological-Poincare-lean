import OriginalEndpointClockMain
import EndpointSignBridgeConsumer
import CircularStationaryBand

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalCornerEndpointClocks
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization CleanArcRealization ActualNativeRoundPositionProducer
open ActualSphereCoorientationIndex
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Literal original-data consumer; the kernel checks this complete telescope
against the frozen target, not a renamed weaker proposition. -/
theorem actual_original_endpoint_clocks :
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
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (c cM : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (cleared : C(CellBoundary 3,X)),
    (planeCoordinates ⁻¹' frontier lens) ×ˢ ({0} : Set ℂ) ⊆ Φ.source →
    (∀ z ∈ planeCoordinates ⁻¹' lens, Φ (z,0) = B.beta z) →
    (∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ c.target ∧
      c.symm (t:ℂ) = γL ((t+1)/2)) →
    (∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ cM.target ∧
      cM.symm (t:ℂ) = γR ((t+1)/2)) →
    (∀ t ∈ Icc (-1:ℝ) 1,
      cleared =ᶠ[𝓝 (c.symm (t:ℂ))] originalSphereMap O T a) →
    let δ := Φ.symm ∘ globalHalfDiskMap B.beta
    let χ := Φ.symm ∘ originalSphereMap Q S b ∘ cM.symm
    let stationary := Φ.symm ∘ cleared ∘ c.symm
    fderiv ℝ δ (-1 : ℂ) 1 = fderiv ℝ χ (-1 : ℂ) 1 ∧
    fderiv ℝ δ (1 : ℂ) 1 = fderiv ℝ χ (1 : ℂ) 1 ∧
    fderiv ℝ δ (-1 : ℂ) Complex.I = fderiv ℝ stationary (-1 : ℂ) 1 ∧
    fderiv ℝ δ (1 : ℂ) Complex.I = -fderiv ℝ stationary (1 : ℂ) 1
 := by
  exact originalEndpointClockTarget_holds

#print axioms actual_original_endpoint_clocks

end Poincare4D.ActualOriginalCornerEndpointClocks
