import PatchedNativeStationaryCore
import NativePhysicalStationaryCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualPatchedNativeStationaryChart
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualCollarImmersionBridge

/-- The actual patched stationary map in Phi coordinates gives a native chart
with the complete stationary-range inverse image. Closed original fibers are
inputs; a successful native chart or neighborhood membership iff is not. -/
theorem actual_patched_native_stationary_chart :
  ∀ {X H N : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ Plane H}
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (f : N → X) (_hf : IsClosedMap f)
    (c : PartialDiffeomorph I IPlane N Plane ∞)
    (δ σ : Plane → X) (Uδ Uσ : Set Plane)
    (_hUδ : IsOpen Uδ) (_hUσ : IsOpen Uσ)
    (_hδarc : UpperArc.circle '' Icc (-1 : ℝ) 1 ⊆ Uδ)
    (_hσarc : Complex.ofReal '' Icc (-1 : ℝ) 1 ⊆ Uσ)
    (_hδtarget : MapsTo δ Uδ Φ.target) (_hσtarget : MapsTo σ Uσ Φ.target)
    (Fs : FourSpace → FourSpace) (_hFs : ContDiff ℝ ∞ Fs)
    (Os : Set FourSpace) (_hOs : IsOpen Os) (_haxis : movingZero ⊆ Os)
    (_hzero : ∀ z : Plane, (z,0)∈Os → Fs (z,0)=Φ.symm (δ (UpperArc.radial z)))
    (_hsheet : ∀ p∈Os, p.2.re=0 →
      Fs p=stationaryBoundaryMap (Φ.symm ∘ δ) (Φ.symm ∘ σ) p)
    (_hlocal : ∀ t∈Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ Fs (boundaryAxis t))
    (_htarget : ∀ t∈Icc (-1 : ℝ) 1, (t:Plane)∈c.target)
    (_hformula : ∀ u∈c.target, σ u=f (c.symm u))
    (J : Set ℝ) (_hJ : IsOpen J) (_hIJ : Icc (-1 : ℝ) 1 ⊆ J)
    (_hshared : ∀ t∈J, σ (t:Plane)=δ (UpperArc.circle t))
    (_hfull : ∀ t∈Icc (-1 : ℝ) 1, ∀ x : N,
      f x=δ (UpperArc.circle t) → x∈c.source ∧ c x=(t:Plane)),
    ∃ D : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞,
    ∃ ε : ℝ, 0<ε ∧
      (D : FourSpace → X)=Φ ∘ Fs ∧
      (∀ z : Plane, (z,0)∈D.source → D (z,0)=δ (UpperArc.radial z)) ∧
      (∀ t∈Icc (-1 : ℝ) 1, ∀ v : ℝ, ∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩:Plane),w)∈D.source) ∧
      (∀ p∈D.source, D p∈range f ↔
        Complex.normSq (UpperArc.radial p.1)=1 ∧ p.2.re=0) :=
  patchedNativeStationaryTarget_holds

end Poincare4D.ActualPatchedNativeStationaryChart
