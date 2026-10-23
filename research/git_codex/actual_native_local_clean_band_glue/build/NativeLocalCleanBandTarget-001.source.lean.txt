import NativeOpenBandHelpers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualNativeLocalCleanBandGlue
open CleanArcRealization WhitneyBoundaryRealization ActualNativeOpenBandGluing

/-- Gluing in an arbitrary actual topological target, retaining both complete
branch functions on the genuine source domains and the full stationary iff.
No vector-valued moving formula is needed: the consumer uses the branch value. -/
def nativeLocalCleanBandGlueTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X]
    (S : Set X) (_hS : IsClosed S) (δ : Plane → X)
    (Fm Fs : FourSpace → X)
    (Om : Set FourSpace) (_hOm : IsOpen Om) (_hKm : movingZero ⊆ Om)
    (_hFm : ContinuousOn Fm Om)
    (Os : Set FourSpace) (_hOs : IsOpen Os) (_hKs : stationaryZero ⊆ Os)
    (_hFs : ContinuousOn Fs Os)
    (_hMzero : ∀ z : Plane, (z,0) ∈ Om → Fm (z,0) = δ z)
    (_hSzero : ∀ z : Plane, (z,0) ∈ Os → Fs (z,0) = δ z)
    (_hpreS : ∀ p ∈ Os, Fs p ∈ S ↔ p ∈ stationaryModel)
    (_hdiam : ∀ t ∈ Ioo (-1 : ℝ) 1, δ (t : Plane) ∉ S)
    (_hminus : Fm =ᶠ[𝓝 (boundaryAxis (-1))] Fs)
    (_hplus : Fm =ᶠ[𝓝 (boundaryAxis 1)] Fs),
    ∃ U V : Set FourSpace, IsOpen U ∧ IsOpen V ∧ movingZero ⊆ U ∧ stationaryZero ⊆ V ∧
      U ⊆ Om ∧ V ⊆ Os ∧
    ∃ F : C(↥(U ∪ V),X),
      (∀ p : ↥(U ∪ V), p.val ∈ U → F p = Fm p.val) ∧
      (∀ p : ↥(U ∪ V), p.val ∈ V → F p = Fs p.val) ∧
      (∀ z : Plane, ∀ hz : (z,0) ∈ U ∪ V, F ⟨(z,0),hz⟩ = δ z) ∧
      (∀ p : ↥(U ∪ V), F p ∈ S ↔ p.val ∈ stationaryModel)

end Poincare4D.ActualNativeLocalCleanBandGlue
