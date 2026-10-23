import SourceDomainStationaryRaw
import LocalStationaryCleanCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualNativeAdaptedStationaryChart
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- The native adapted chart retains the actual stationary map and its exact
source-local identities, with a uniform room on the whole closed axis. -/
def nativeAdaptedStationaryChartTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (δ σ : Plane → X) (Uδ Uσ : Set Plane) (_hUδ : IsOpen Uδ) (_hUσ : IsOpen Uσ)
    (_hδ : ContMDiffOn IPlane JFour ∞ δ Uδ) (_hσ : ContMDiffOn IPlane JFour ∞ σ Uσ)
    (_hδtarget : MapsTo δ Uδ Φ.target) (_hσtarget : MapsTo σ Uσ Φ.target)
    (_hδarc : UpperArc.circle '' Icc (-1 : ℝ) 1 ⊆ Uδ)
    (_hσarc : Complex.ofReal '' Icc (-1 : ℝ) 1 ⊆ Uσ)
    (_hinj : InjOn (fun t : ℝ => δ (UpperArc.circle t)) (Icc (-1 : ℝ) 1))
    (_hclean : ∀ t∈Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns ((Φ.symm ∘ δ) ∘ UpperArc.radial) (Φ.symm ∘ σ) t)),
    ∃ D : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞,
    ∃ ε : ℝ,0<ε ∧
      (D : FourSpace → X)=Φ ∘ stationaryBoundaryMap (Φ.symm ∘ δ) (Φ.symm ∘ σ) ∧
      (∀ z : Plane,(z,0)∈D.source → D (z,0)=δ (UpperArc.radial z)) ∧
      (∀ t v : ℝ,((t : Plane),(v : Plane)*Complex.I)∈D.source →
        σ (t : Plane)=δ (UpperArc.circle t) →
        D ((t : Plane),(v : Plane)*Complex.I)=σ (⟨t,v⟩ : Plane)) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source)

end Poincare4D.ActualNativeAdaptedStationaryChart
