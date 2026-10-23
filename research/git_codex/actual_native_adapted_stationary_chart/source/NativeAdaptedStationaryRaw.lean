import NativeAdaptedStationaryCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualNativeAdaptedStationaryChart
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Exact native adapted producer for source-local stationary chart cleaning. -/
theorem actual_native_adapted_stationary_chart
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (δ σ : Plane → X) (Uδ Uσ : Set Plane) (hUδ : IsOpen Uδ) (hUσ : IsOpen Uσ)
    (hδ : ContMDiffOn IPlane JFour ∞ δ Uδ) (hσ : ContMDiffOn IPlane JFour ∞ σ Uσ)
    (hδtarget : MapsTo δ Uδ Φ.target) (hσtarget : MapsTo σ Uσ Φ.target)
    (hδarc : UpperArc.circle '' Icc (-1 : ℝ) 1 ⊆ Uδ)
    (hσarc : Complex.ofReal '' Icc (-1 : ℝ) 1 ⊆ Uσ)
    (hinj : InjOn (fun t : ℝ => δ (UpperArc.circle t)) (Icc (-1 : ℝ) 1))
    (hclean : ∀ t∈Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns ((Φ.symm ∘ δ) ∘ UpperArc.radial) (Φ.symm ∘ σ) t)) :
    ∃ D : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞,
    ∃ ε : ℝ,0<ε ∧
      (D : FourSpace → X)=Φ ∘ stationaryBoundaryMap (Φ.symm ∘ δ) (Φ.symm ∘ σ) ∧
      (∀ z : Plane,(z,0)∈D.source → D (z,0)=δ (UpperArc.radial z)) ∧
      (∀ t v : ℝ,((t : Plane),(v : Plane)*Complex.I)∈D.source →
        σ (t : Plane)=δ (UpperArc.circle t) →
        D ((t : Plane),(v : Plane)*Complex.I)=σ (⟨t,v⟩ : Plane)) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source) :=
  nativeAdaptedStationaryChartTarget_holds Φ δ σ Uδ Uσ hUδ hUσ hδ hσ hδtarget hσtarget
    hδarc hσarc hinj hclean

#print axioms Poincare4D.ActualNativeAdaptedStationaryChart.actual_native_adapted_stationary_chart
#print axioms Poincare4D.ActualNativeAdaptedStationaryChart.productModelChart
#print axioms Poincare4D.ActualNativeAdaptedStationaryChart.contDiffOn_inverse_coordinates
end Poincare4D.ActualNativeAdaptedStationaryChart
