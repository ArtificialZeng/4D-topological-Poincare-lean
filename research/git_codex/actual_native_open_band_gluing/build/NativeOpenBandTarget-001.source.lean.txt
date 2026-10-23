import CleanOpenBandMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualNativeOpenBandGluing
open CleanArcRealization WhitneyBoundaryRealization

/-- Native target band assembly, preserving full corner germs. Moving-band
membership is derived, not assumed, from the closed original stationary set. -/
def nativeOpenBandGluingTarget : Prop :=
  ∀
    {X : Type} [TopologicalSpace X]
    (S : Set X) (_hS : IsClosed S) (δ : Plane → X) (M : FourSpace → X)
    (Fm Fs : FourSpace → X) (_hFm : Continuous Fm)
    (O : Set FourSpace) (_hO : IsOpen O) (_hKs : stationaryZero ⊆ O)
    (_hFs : ContinuousOn Fs O)
    (_hMzero : ∀ z : Plane, Fm (z,0) = δ z)
    (_hSzero : ∀ z : Plane, (z,0) ∈ O → Fs (z,0) = δ z)
    (_hMplane : ∀ p : FourSpace, p.2.im = 0 → Fm p = M p)
    (_hpreS : ∀ p ∈ O, Fs p ∈ S ↔ p ∈ stationaryModel)
    (_hdiam : ∀ t ∈ Ioo (-1 : ℝ) 1, δ (t : Plane) ∉ S)
    (_hminus : Fm =ᶠ[𝓝 (boundaryAxis (-1))] Fs)
    (_hplus : Fm =ᶠ[𝓝 (boundaryAxis 1)] Fs),
    ∃ U V : Set FourSpace, IsOpen U ∧ IsOpen V ∧ movingZero ⊆ U ∧ stationaryZero ⊆ V ∧
    ∃ F : C(↥(U ∪ V), X),
      (∀ z : Plane, ∀ hz : (z,0) ∈ U ∪ V, F ⟨(z,0),hz⟩ = δ z) ∧
      (∀ p : ↥(U ∪ V), F p ∈ S ↔ p.val ∈ stationaryModel) ∧
      (∀ p : ↥(U ∪ V), p.val ∈ U → p.val.2.im = 0 → F p = M p.val)

end Poincare4D.ActualNativeOpenBandGluing
