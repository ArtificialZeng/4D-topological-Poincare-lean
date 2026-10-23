import LocalNativeBandCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualLocalNativeOpenBand
open CleanArcRealization WhitneyBoundaryRealization ActualNativeOpenBandGluing

/-- Expanded exact actual-domain consumer, retaining both output inclusions. -/
theorem actual_local_native_clean_open_band_map
    {X : Type} [TopologicalSpace X]
    (S : Set X) (hS : IsClosed S) (δ : Plane → X) (M : FourSpace → X)
    (Fm Fs : FourSpace → X)
    (Om0 : Set FourSpace) (hOm0 : IsOpen Om0) (hKm0 : movingZero ⊆ Om0)
    (hFm : ContinuousOn Fm Om0)
    (O : Set FourSpace) (hO : IsOpen O) (hKs : stationaryZero ⊆ O)
    (hFs : ContinuousOn Fs O)
    (hMzero : ∀ z : Plane, (z,0) ∈ Om0 → Fm (z,0) = δ z)
    (hSzero : ∀ z : Plane, (z,0) ∈ O → Fs (z,0) = δ z)
    (hMplane : ∀ p ∈ Om0, p.2.im = 0 → Fm p = M p)
    (hpreS : ∀ p ∈ O, Fs p ∈ S ↔ p ∈ stationaryModel)
    (hdiam : ∀ t ∈ Ioo (-1 : ℝ) 1, δ (t : Plane) ∉ S)
    (hminus : Fm =ᶠ[𝓝 (boundaryAxis (-1))] Fs)
    (hplus : Fm =ᶠ[𝓝 (boundaryAxis 1)] Fs) :
    ∃ U V : Set FourSpace, IsOpen U ∧ IsOpen V ∧ movingZero ⊆ U ∧ stationaryZero ⊆ V ∧
      U ⊆ Om0 ∧ V ⊆ O ∧
    ∃ F : C(↥(U ∪ V), X),
      (∀ z : Plane, ∀ hz : (z,0) ∈ U ∪ V, F ⟨(z,0),hz⟩ = δ z) ∧
      (∀ p : ↥(U ∪ V), F p ∈ S ↔ p.val ∈ stationaryModel) ∧
      (∀ p : ↥(U ∪ V), p.val ∈ U → p.val.2.im = 0 → F p = M p.val) :=
  localNativeOpenBandTarget_holds S hS δ M Fm Fs Om0 hOm0 hKm0 hFm O hO hKs hFs hMzero
    hSzero hMplane hpreS hdiam hminus hplus

/-- Exact old global statement, now obtained from the local proof at univ. -/
theorem actual_native_global_band_from_local
    {X : Type} [TopologicalSpace X]
    (S : Set X) (hS : IsClosed S) (δ : Plane → X) (M : FourSpace → X)
    (Fm Fs : FourSpace → X) (hFm : Continuous Fm)
    (O : Set FourSpace) (hO : IsOpen O) (hKs : stationaryZero ⊆ O)
    (hFs : ContinuousOn Fs O)
    (hMzero : ∀ z : Plane, Fm (z,0) = δ z)
    (hSzero : ∀ z : Plane, (z,0) ∈ O → Fs (z,0) = δ z)
    (hMplane : ∀ p : FourSpace, p.2.im = 0 → Fm p = M p)
    (hpreS : ∀ p ∈ O, Fs p ∈ S ↔ p ∈ stationaryModel)
    (hdiam : ∀ t ∈ Ioo (-1 : ℝ) 1, δ (t : Plane) ∉ S)
    (hminus : Fm =ᶠ[𝓝 (boundaryAxis (-1))] Fs)
    (hplus : Fm =ᶠ[𝓝 (boundaryAxis 1)] Fs) :
    ∃ U V : Set FourSpace, IsOpen U ∧ IsOpen V ∧ movingZero ⊆ U ∧ stationaryZero ⊆ V ∧
    ∃ F : C(↥(U ∪ V), X),
      (∀ z : Plane, ∀ hz : (z,0) ∈ U ∪ V, F ⟨(z,0),hz⟩ = δ z) ∧
      (∀ p : ↥(U ∪ V), F p ∈ S ↔ p.val ∈ stationaryModel) ∧
      (∀ p : ↥(U ∪ V), p.val ∈ U → p.val.2.im = 0 → F p = M p.val) :=
  nativeGlobalBandRecoveredTarget_holds S hS δ M Fm Fs hFm O hO hKs hFs hMzero hSzero
    hMplane hpreS hdiam hminus hplus

#print axioms Poincare4D.ActualLocalNativeOpenBand.actual_local_native_clean_open_band_map
#print axioms Poincare4D.ActualLocalNativeOpenBand.actual_native_global_band_from_local
end Poincare4D.ActualLocalNativeOpenBand
