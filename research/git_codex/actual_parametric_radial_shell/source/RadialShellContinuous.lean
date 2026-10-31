import RadialDirectionCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualParametricRadialShell
open Set Function Filter Metric Topology
open PositiveRadialCompactCollar

/-- Direction-dependent real shell maps lift continuously through the plane
origin: a uniform inner radius and slope bound control the actual zero fibre. -/
theorem continuous_radialLift {B : Type} [TopologicalSpace B]
    (p : B → Circle → Parameters)
    (hp : Continuous (fun q : B × Circle => p q.1 q.2))
    (epsilon C : ℝ) (hEpsilon : 0<epsilon)
    (hInner : ∀ b u,epsilon≤(p b u).a)
    (hSlope : ∀ b u,(p b u).b/(p b u).a≤C) :
    Continuous (fun q : B × ℂ => radialLift (p q.1) q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hw : q.2=0
  · change Tendsto (fun z : B × ℂ => radialLift (p z.1) z.2) (𝓝 q)
      (𝓝 (radialLift (p q.1) q.2))
    rw [hw,radialLift_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hsmall : ∀ᶠ z : B × ℂ in 𝓝 q,‖z.2‖<epsilon :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually
        (Iio_mem_nhds (by simpa [hw] using hEpsilon))
    have hbound : ∀ᶠ z : B × ℂ in 𝓝 q,
        ‖radialLift (p z.1) z.2‖≤C*‖z.2‖ := by
      filter_upwards [hsmall] with z hz
      rw [radialLift_norm,radial,ite_eq_left (hz.le.trans (hInner z.1 (direction z.2)))]
      exact mul_le_mul_of_nonneg_right (hSlope z.1 (direction z.2)) (norm_nonneg z.2)
    have hUpper : Tendsto (fun z : B × ℂ => C*‖z.2‖) (𝓝 q) (𝓝 0) := by
      have hUC : Continuous (fun z : B × ℂ => C*‖z.2‖) :=
        continuous_const.mul (continuous_norm.comp continuous_snd)
      have hU : Tendsto (fun z : B × ℂ => C*‖z.2‖) (𝓝 q) (𝓝 (C*‖q.2‖)) :=
        hUC.continuousAt
      simpa only [hw,norm_zero,mul_zero] using hU
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hUpper
  · have hdir : ContinuousAt (fun z : B × ℂ => direction z.2) q :=
      (direction_continuousAt hw).comp continuous_snd.continuousAt
    have hParam : ContinuousAt (fun z : B × ℂ => p z.1 (direction z.2)) q :=
      hp.continuousAt.comp (continuous_fst.continuousAt.prodMk hdir)
    have hRadial : ContinuousAt
        (fun z : B × ℂ => radial (p z.1 (direction z.2)) ‖z.2‖) q :=
      continuous_radial.continuousAt.comp
        (hParam.prodMk (continuous_norm.comp continuous_snd).continuousAt)
    exact hRadial.smul (continuous_subtype_val.continuousAt.comp hdir)

/-- The inverse is the literal radius-swap lift; it has its own genuine
uniform inner room and slope control, rather than a successful inverse input. -/
def liftedHomeomorph {B : Type} [TopologicalSpace B]
    (p : B → Circle → Parameters)
    (hForward : Continuous (fun q : B × ℂ => radialLift (p q.1) q.2))
    (hInverse : Continuous (fun q : B × ℂ => radialLift (fun u => (p q.1 u).swap) q.2))
    (b : B) : ℂ ≃ₜ ℂ where
  toFun := radialLift (p b)
  invFun := radialLift (fun u => (p b u).swap)
  left_inv := radialLift_swap_left (p b)
  right_inv := radialLift_swap_right (p b)
  continuous_toFun := hForward.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := hInverse.comp (continuous_const.prodMk continuous_id)

end Poincare4D.ActualParametricRadialShell
#print axioms Poincare4D.ActualParametricRadialShell.continuous_radialLift
