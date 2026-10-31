import RadialShellContinuous
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualParametricRadialShell
open Set Function Filter Metric Topology
open PositiveRadialCompactCollar

theorem radial_on_shell (p : Parameters) (r : ℝ) (ha : p.a≤r) (hR : r≤p.outer) :
    radial p r=middle p r := by
  by_cases h : r≤p.a
  · have heq : r=p.a := le_antisymm h ha
    rw [heq,radial,ite_eq_left le_rfl]
    exact (inner_at_a p).trans (middle_at_a p).symm
  · rw [radial,ite_eq_right h,ite_eq_left hR]

theorem parametricRadialShellTarget_holds : parametricRadialShellTarget := by
  intro B _ k hk r0 m M R hr0 hm _h_mM hBound hRoom
  have hkPos (b : B) (u : Circle) : 0<k b u := hm.trans_le (hBound b u).1
  have hr0R : r0<R :=
    (show r0≤r0*max 1 M by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left 1 M) hr0.le).trans_lt hRoom
  have hkR (b : B) (u : Circle) : r0*k b u<R :=
    ((mul_le_mul_of_nonneg_left (hBound b u).2 hr0.le).trans
      (mul_le_mul_of_nonneg_left (le_max_right 1 M) hr0.le)).trans_lt hRoom
  let p : B → Circle → Parameters := fun b u =>
    ⟨(r0,r0*k b u,R),hr0,mul_pos hr0 (hkPos b u),hr0R,hkR b u⟩
  have hp : Continuous (fun q : B × Circle => p q.1 q.2) :=
    (continuous_const.prodMk ((continuous_const.mul hk).prodMk continuous_const)).subtype_mk _
  have hForward : Continuous (fun q : B × ℂ => radialLift (p q.1) q.2) := by
    apply continuous_radialLift p hp r0 M hr0 (fun _ _ => le_rfl)
    intro b u
    change (r0*k b u)/r0≤M
    rw [mul_div_cancel_left₀ _ (ne_of_gt hr0)]
    exact (hBound b u).2
  have hInverse : Continuous
      (fun q : B × ℂ => radialLift (fun u => (p q.1 u).swap) q.2) := by
    apply continuous_radialLift (fun b u => (p b u).swap)
      (Parameters.continuous_swap.comp hp) (r0*m) (1/m) (mul_pos hr0 hm)
    · intro b u
      exact mul_le_mul_of_nonneg_left (hBound b u).1 hr0.le
    · intro b u
      change r0/(r0*k b u)≤1/m
      have heq : r0/(r0*k b u)=1/k b u := by
        field_simp [ne_of_gt hr0,ne_of_gt (hkPos b u)]
      rw [heq]
      exact one_div_le_one_div_of_le hm (hBound b u).1
  let H := liftedHomeomorph p hForward hInverse
  have hFix (b : B) (w : ℂ) (hw : R≤‖w‖) : H b w=w :=
    radialLift_fixed (p b) w hw
  have hFixI (b : B) (w : ℂ) (hw : R≤‖w‖) : (H b).symm w=w :=
    radialLift_fixed (fun u => (p b u).swap) w hw
  refine ⟨{
    plane := H
    joint_forward := hForward
    joint_inverse := hInverse
    zero := fun b => radialLift_zero (p b)
    inverse_zero := fun b => radialLift_zero (fun u => (p b u).swap)
    inner := ?_
    shell := ?_
    fixed_outside := hFix
    inverse_fixed_outside := hFixI
    closedBall_maps := fun b => mapsTo_closedBall_of_fixed_outside (H b).injective R (hFix b)
    inverse_closedBall_maps := fun b => mapsTo_closedBall_of_fixed_outside (H b).symm.injective R (hFixI b)
    diagonal := ?_
  }⟩
  · intro b u r hr hrr
    change radialLift (p b) (r • (u:ℂ))=(r*k b u) • (u:ℂ)
    have hRad : radial (p b u) r=r*k b u := by
      rw [radial,ite_eq_left (show r≤(p b u).a from hrr)]
      change ((r0*k b u)/r0)*r=r*k b u
      rw [mul_div_cancel_left₀ _ (ne_of_gt hr0),mul_comm (k b u) r]
    exact (radialLift_ray (p b) u r hr).trans (congrArg (fun s : ℝ => s • (u:ℂ)) hRad)
  · intro b u r hr hrr
    change radialLift (p b) (r • (u:ℂ))=_
    rw [radialLift_ray (p b) u r (hr0.le.trans hr),radial_on_shell (p b u) r hr hrr]
    apply congrArg (fun s : ℝ => s • (u:ℂ))
    change r0*k b u+(R-r0*k b u)/(R-r0)*(r-r0)=_
    ring
  · intro b hDiag
    apply Homeomorph.ext
    intro w
    change radialLift (p b) w=w
    rw [radialLift,radial_diagonal (p b (direction w)) (by
      change r0*k b (direction w)=r0
      rw [hDiag,mul_one])]
    exact norm_smul_direction w

end Poincare4D.ActualParametricRadialShell
#print axioms Poincare4D.ActualParametricRadialShell.parametricRadialShellTarget_holds
