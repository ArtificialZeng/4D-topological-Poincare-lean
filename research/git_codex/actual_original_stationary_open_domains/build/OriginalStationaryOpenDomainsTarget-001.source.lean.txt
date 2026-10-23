import OriginalNativeCleanColumnsTarget
import ClearedSourceChartSmoothRegion

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalStationaryOpenDomains
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData ActualNativeRoundPositionProducer
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Original fixed disk, cleared sphere, source chart and ambient chart. Only
original whole-boundary chart facts and actual closed-axis source germs enter.
The successful smooth open domains and disk arc injectivity are conclusions. -/
def originalStationaryOpenDomainsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (A : TubeArcData O T Q S a b)
    (C : WholeCollar O T Q S a b A) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk C F N)
    (cleared : C(CellBoundary 3,X))
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞),
    (planeCoordinates ⁻¹' frontier lens) ×ˢ ({0} : Set ℂ) ⊆ Φ.source →
    (∀ z ∈ planeCoordinates ⁻¹' lens, Φ (z,0) = B.beta z) →
    (∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ c.target) →
    (∀ t ∈ Icc (-1:ℝ) 1,
      cleared (c.symm (t:ℂ)) = globalHalfDiskMap B.beta (UpperArc.circle t)) →
    (∀ t ∈ Icc (-1:ℝ) 1,
      cleared =ᶠ[𝓝 (c.symm (t:ℂ))] originalSphereMap O T a) →
    InjOn (fun t : ℝ => globalHalfDiskMap B.beta (UpperArc.circle t)) (Icc (-1:ℝ) 1) ∧
    ∃ Uδ Uσ : Set ℂ, IsOpen Uδ ∧ IsOpen Uσ ∧
      UpperArc.circle '' Icc (-1:ℝ) 1 ⊆ Uδ ∧
      Complex.ofReal '' Icc (-1:ℝ) 1 ⊆ Uσ ∧
      ContMDiffOn IPlane JFour ∞ (globalHalfDiskMap B.beta) Uδ ∧
      ContMDiffOn IPlane JFour ∞ (cleared ∘ c.symm) Uσ ∧
      MapsTo (globalHalfDiskMap B.beta) Uδ Φ.target ∧
      MapsTo (cleared ∘ c.symm) Uσ Φ.target ∧
      Uσ ⊆ c.target ∧
      EqOn (cleared ∘ c.symm) (originalSphereMap O T a ∘ c.symm) Uσ

end Poincare4D.ActualOriginalStationaryOpenDomains
