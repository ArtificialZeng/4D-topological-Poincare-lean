import B2CLocalDescentRate
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

/-- Local Lyapunov descent uses the full tangent space at a physical end.
Completeness and tangency of this local extension play no role. -/
theorem b2c_exists_local_descent_at_ends {g : W U → ℝ}
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {x : W U}
    (hx : ¬ IsCriticalPointAt nativeModel g x) :
    ∃ O : Set (W U), ∃ V : (y : W U) → TangentSpace fiveModel y,
      IsOpen O ∧ x ∈ O ∧ ContMDiffOn fiveModel fiveModel.tangent ∞
        (fun y => (⟨y,V y⟩ : TangentBundle fiveModel (W U))) O ∧
      ∀ y ∈ O, dfV fiveModel g V y < 0 := by
  have hg₅ : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr hg
  let L : TangentSpace fiveModel x →L[ℝ] ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) g x
  have hL : L ≠ 0 := fun h =>
    hx ((isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates g x).mp h)
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! H
    exact hL (ContinuousLinearMap.ext fun u => (H u).trans (ContinuousLinearMap.zero_apply _).symm)
  let v₀ := (-(L v)⁻¹) • v
  have hv₀ : L v₀ = -1 := by
    rw [show v₀ = (-(L v)⁻¹) • v from rfl,map_smul,smul_eq_mul,neg_mul,inv_mul_cancel₀ hv]
  let V := FiberBundle.extend (Fin 5 → ℝ) v₀
  have hV : ContMDiffAt fiveModel fiveModel.tangent ∞
      (fun y => (⟨y,V y⟩ : TangentBundle fiveModel (W U))) x :=
    FiberBundle.contMDiffAt_extend fiveModel (Fin 5 → ℝ) v₀
  have hEq : V x = v₀ := FiberBundle.extend_apply_self (Fin 5 → ℝ) v₀
  have hRate : ContinuousAt (dfV fiveModel g V) x :=
    b2c_rate_continuousAt hg₅ hV
  have hneg : dfV fiveModel g V x < 0 := by
    change L (V x) < 0
    rw [hEq,hv₀]
    norm_num
  obtain ⟨s,hs,hSm⟩ := FiberBundle.exists_contMDiffOn_extend fiveModel (Fin 5 → ℝ) (k := ∞) v₀
  have h := inter_mem hs (hRate.eventually_lt continuousAt_const hneg)
  obtain ⟨O,hO,hopen,hxO⟩ := mem_nhds_iff.mp h
  exact ⟨O,V,hopen,hxO,hSm.mono (fun _ hy => (hO hy).1),fun _ hy => (hO hy).2⟩

end Poincare4D.B2S.StandaloneR3b
