import OriginalMovingSourceTarget
import EndpointSignBridgeConsumer
import CircularStationaryBand

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalCornerCompatibilityNext
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization CleanArcRealization ActualNativeRoundPositionProducer
open ActualSphereCoorientationIndex
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The literal fourth-column volume required by the two circular corner
patches, computed in the SAME actual ambient chart. -/
def cornerEndpointVolume (δ χ S : ℂ → FourSpace) (e : ℝ) : ℝ :=
  volumeCovector (boundaryColumns δ χ e) (fderiv ℝ S (e:ℂ) Complex.I)

/-- Specification only: genuine opposite native intersection indices must
produce equal signs of the two ACTUAL corner volumes. No source-chart or
ambient-chart orientation is silently assigned +1. The common orientation
factors must be proved constant and hence cancel positively in this product.
The original stationary chart c is fixed throughout. This is a signed caller
of the unsigned 62de stationary construction, not an unconditional upgrade
of that theorem. -/
def originalSignedCornerCoordinateTarget : Prop :=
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
    actualCoorientedArcIndex O T Q S a γL 0 +
      actualCoorientedArcIndex O T Q S a γL 1 = 0 →
    let δ := Φ.symm ∘ globalHalfDiskMap B.beta
    let χ := Φ.symm ∘ originalSphereMap Q S b ∘ cM.symm
    let stationary := Φ.symm ∘ cleared ∘ c.symm
    0 < cornerEndpointVolume δ χ stationary (-1) * cornerEndpointVolume δ χ stationary 1

end Poincare4D.ActualOriginalCornerCompatibilityNext
