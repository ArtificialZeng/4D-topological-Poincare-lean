import PatchNormalZero
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

@[fun_prop] theorem uColumn_smooth : ContDiff ℝ ∞ uColumn := by
  have hd := (contDiff_infty_iff_fderiv.mp patch_smooth).2
  unfold uColumn
  fun_prop
@[fun_prop] theorem vColumn_smooth : ContDiff ℝ ∞ vColumn := by
  have hd := (contDiff_infty_iff_fderiv.mp patch_smooth).2
  unfold vColumn
  fun_prop
@[fun_prop] theorem a_smooth : ContDiff ℝ ∞ aCoeff := by unfold aCoeff; fun_prop
@[fun_prop] theorem b_smooth : ContDiff ℝ ∞ bCoeff := by unfold bCoeff; fun_prop
@[fun_prop] theorem d_smooth : ContDiff ℝ ∞ dCoeff := by unfold dCoeff; fun_prop

theorem reading_domain_open : IsOpen {q | aCoeff q≠0} := isOpen_ne_fun a_smooth.continuous continuous_const

theorem joint_reading_smooth :
    ContDiffOn ℝ ∞ (fun z : Plane × Four => reading z.1 z.2) {z | aCoeff z.1≠0} := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have he : (fun z : Plane × Four=>reading z.1 z.2)=
      (fun z : Plane × Four=>
        (z.2 2-uColumn z.1 2*z.2 0-(bCoeff z.1/aCoeff z.1)*(z.2 1-uColumn z.1 1*z.2 0),
         z.2 3-uColumn z.1 3*z.2 0-(dCoeff z.1/aCoeff z.1)*(z.2 1-uColumn z.1 1*z.2 0))) := by
    funext z
    simp [reading,smul_eq_mul]
  rw [he]
  fun_prop (disch := exact hz)
end Poincare4D.ClosedBoundaryTwistPatch
