import OriginalAdaptedStationaryTarget
import NativeChartColumnsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalAdaptedStationaryAssembly
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open CleanArcRealization WhitneyBoundaryRealization
open ActualNativeAdaptedStationaryChart ActualLocalNativeStationaryChartClean
open ActualNativeColumnChartTransport ActualNativeStartData

/-- Actual local-domain and native-derivative data construct the adapted chart,
then the full original fibers supply its stationary-image characterization. -/
theorem adapted_clean_of_domains
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (cleared : C(CellBoundary 3,X))
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (δ : ℂ → X) (Uδ Uσ : Set ℂ) (hUδ : IsOpen Uδ) (hUσ : IsOpen Uσ)
    (hδ : ContMDiffOn IPlane JFour ∞ δ Uδ)
    (hσ : ContMDiffOn IPlane JFour ∞ (cleared ∘ c.symm) Uσ)
    (hδtarget : MapsTo δ Uδ Φ.target)
    (hσtarget : MapsTo (cleared ∘ c.symm) Uσ Φ.target)
    (hδarc : UpperArc.circle '' Icc (-1:ℝ) 1 ⊆ Uδ)
    (hσarc : Complex.ofReal '' Icc (-1:ℝ) 1 ⊆ Uσ)
    (hinj : InjOn (fun t : ℝ => δ (UpperArc.circle t)) (Icc (-1:ℝ) 1))
    (hclosed : IsClosedMap cleared)
    (J : Set ℝ) (hJ : IsOpen J) (hIJ : Icc (-1:ℝ) 1 ⊆ J)
    (htarget : ∀ t ∈ J, (t:ℂ) ∈ c.target)
    (hshared : ∀ t ∈ J, cleared (c.symm (t:ℂ)) = δ (UpperArc.circle t))
    (hfull : ∀ t ∈ Icc (-1:ℝ) 1, ∀ x : CellBoundary 3,
      cleared x = δ (UpperArc.circle t) ↔ x = c.symm (t:ℂ))
    (hclean : ∀ t ∈ Icc (-1:ℝ) 1,
      LinearIndependent ℝ
        (![mfderiv IPlane JFour (δ ∘ UpperArc.radial) (t:ℂ) (1:ℂ),
           mfderiv IPlane JFour (δ ∘ UpperArc.radial) (t:ℂ) Complex.I,
           mfderiv IPlane JFour (cleared ∘ c.symm) (t:ℂ) Complex.I] :
          Fin 3 → TangentSpace JFour ((δ ∘ UpperArc.radial) (t:ℂ)))) :
    ∃ D₀ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (D₀ : FourSpace → X) = Φ ∘ stationaryBoundaryMap
        (Φ.symm ∘ δ) (Φ.symm ∘ cleared ∘ c.symm) ∧
      (∀ z : ℂ, (z,0) ∈ D₀.source → D₀ (z,0) = δ (UpperArc.radial z)) ∧
      (∀ t v : ℝ, ((t:ℂ),(v:ℂ)*Complex.I) ∈ D₀.source →
        cleared (c.symm (t:ℂ)) = δ (UpperArc.circle t) →
        D₀ ((t:ℂ),(v:ℂ)*Complex.I) = cleared (c.symm (⟨t,v⟩:ℂ))) ∧
      (∀ t ∈ Icc (-1:ℝ) 1, ∀ v : ℝ, ∀ w : ℂ,
        max |v| ‖w‖ ≤ ε₀ → ((⟨t,v⟩:ℂ),w) ∈ D₀.source) ∧
      ∃ D : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞,
      ∃ ε : ℝ, 0 < ε ∧
        (D : FourSpace → X) = D₀ ∧
        (∀ z : ℂ, (z,0) ∈ D.source → D (z,0) = δ (UpperArc.radial z)) ∧
        (∀ t ∈ Icc (-1:ℝ) 1, ∀ v : ℝ, ∀ w : ℂ,
          max |v| ‖w‖ ≤ ε → ((⟨t,v⟩:ℂ),w) ∈ D.source) ∧
        (∀ p ∈ D.source, D p ∈ range cleared ↔
          Complex.normSq (UpperArc.radial p.1) = 1 ∧ p.2.re = 0) := by
  have hcoord (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      LinearIndependent ℝ (boundaryColumns ((Φ.symm ∘ δ) ∘ UpperArc.radial)
        (Φ.symm ∘ cleared ∘ c.symm) t) := by
    have harc : UpperArc.circle t ∈ Uδ := hδarc ⟨t,ht,rfl⟩
    have hreal : (t:ℂ) ∈ Uσ := hσarc ⟨t,ht,rfl⟩
    have hx : (δ ∘ UpperArc.radial) (t:ℂ) ∈ Φ.target := by
      simpa only [Function.comp_apply,UpperArc.radial_real] using hδtarget harc
    have hdf : ContMDiffAt IPlane JFour ∞ (δ ∘ UpperArc.radial) (t:ℂ) := by
      have hd' : ContMDiffAt IPlane JFour ∞ δ (UpperArc.radial (t:ℂ)) := by
        rw [UpperArc.radial_real]
        exact hδ.contMDiffAt (hUδ.mem_nhds harc)
      exact hd'.comp (t:ℂ) UpperArc.contDiff_radial.contMDiff.contMDiffAt
    have hdg := hσ.contMDiffAt (hUσ.mem_nhds hreal)
    have he : (δ ∘ UpperArc.radial) (t:ℂ) = (cleared ∘ c.symm) (t:ℂ) := by
      simpa only [Function.comp_apply,UpperArc.radial_real] using (hshared t (hIJ ht)).symm
    exact nativeColumnChartTransportTarget_holds X Φ
      (δ ∘ UpperArc.radial) (cleared ∘ c.symm) t hx hdf hdg he (hclean t ht)
  obtain ⟨D₀,ε₀,hε₀,hmap,hzero,hsheet,hroom⟩ :=
    actual_native_adapted_stationary_chart Φ δ (cleared ∘ c.symm) Uδ Uσ hUδ hUσ
      hδ hσ hδtarget hσtarget hδarc hσarc hinj hcoord
  have hcentral (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : boundaryAxis t ∈ D₀.source := by
    change ((⟨t,0⟩:ℂ),(0:ℂ)) ∈ D₀.source
    exact hroom t ht 0 0 (by simpa using hε₀.le)
  have hfull' (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (x : CellBoundary 3)
      (hx : cleared x = δ (UpperArc.circle t)) : x ∈ c.source ∧ c x = (t:ℂ) := by
    rw [(hfull t ht x).mp hx]
    exact ⟨c.map_target (htarget t (hIJ ht)),c.right_inv (htarget t (hIJ ht))⟩
  obtain ⟨D,ε,hε,hD,hDzero,hDroom,hiff⟩ :=
    actual_local_native_clean_stationary_chart_from_fibers cleared hclosed c
      δ (cleared ∘ c.symm) D₀ hcentral hzero hsheet
      (fun t ht => htarget t (hIJ ht)) (fun _ _ => rfl) J hJ hIJ hshared hfull'
  exact ⟨D₀,ε₀,hε₀,hmap,hzero,hsheet,hroom,D,ε,hε,hD,hDzero,hDroom,hiff⟩

end Poincare4D.ActualOriginalAdaptedStationaryAssembly
#print axioms Poincare4D.ActualOriginalAdaptedStationaryAssembly.adapted_clean_of_domains
