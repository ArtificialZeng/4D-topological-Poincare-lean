import B2CZeroOneFiniteWindowR3b
import B2CZeroOneProductPath
import B2CProductCancellationR3b

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S.ZeroOne
open Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance


namespace ProductBorn

variable (B : ProductBorn)

theorem ambient_critical (x : ProductNativeR3b) :
    IsCriticalPointAt nativeModel B.T.val.f x ↔ x = B.p ∨ x = B.q := by
  have h : IsCriticalPointAt nativeModel B.T.val.f x ↔ x ∈ Crit B.T.val :=
    ⟨fun hx => ⟨mem_univ x,hx⟩,fun hx => hx.2⟩
  rw [h,B.critical]
  rfl

theorem fromNativeStrip {crit : Finset ProductNativeR3b}
    (G : GradientLikeStrip fiveModel B.T.val.f productBirthOuterA productBirthOuterB crit)
    (F : RelativeGradientFlow G) (ε : ℝ) (hε : 0 < ε)
    (hp : B.p ∈ crit) (hq : B.q ∈ crit)
    (hr : 2*ε < G.rm B.q hq^2) (hGood : F.nativeGoodPairAt ε B.p B.q hp hq)
    (hc : ∀ x, x ∈ crit ↔ x = B.p ∨ x = B.q) :
    Nonempty (StandaloneR3b.B2CIsolatedZeroOneWindowR3b
      (A := StandaloneR3b.compactProductInputR3b) B.T) := by
  let A := StandaloneR3b.compactProductInputR3b
  let S : StandaloneR3b.AdmissibleState A := B.T
  have hpC : B.p ∈ Crit S.val := B.critical.symm ▸ mem_insert _ _
  have hqC : B.q ∈ Crit S.val := B.critical.symm ▸ mem_insert_of_mem _ (mem_singleton _)
  have hActive : StandaloneR3b.B2CActiveStripBand A S.val G := by
    refine ⟨by change (1/8 : ℝ) < 1/4; norm_num,by change (3/4 : ℝ) < 1-1/8; norm_num,?_,?_⟩
    · intro x hx hf
      exact ((B.band_room hf).2 hx.1).elim
    · intro x hx
      have hClosed : IsClosed (S.val.f ⁻¹' Icc productBirthOuterA productBirthOuterB) :=
        isClosed_Icc.preimage S.val.smooth.continuous
      exact B.band_room (closure_minimal (fun _ h => h.1) hClosed hx)
  refine ⟨mkIsolatedWindowOfFinite (P := Sphere4) (U := productCapR2)
    (Z := productTriadR2) (D := productBoundaryR2) (A := A)
    S B.p B.q productBirthOuterA productBirthOuterB hpC hqC B.p_index B.q_index
    ⟨B.p_in_window.1,B.pq_order,B.q_in_window.2⟩ G F hActive
    (fun x _ => B.ambient_critical x) hc ε hε hp hq hr hGood⟩

end ProductBorn
end Poincare4D.B2S.ZeroOne
