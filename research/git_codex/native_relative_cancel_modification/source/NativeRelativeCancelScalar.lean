import NativeCancelTimeCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Calibrate the existing interpolation by its actual unit-speed profile.
The same interpolation and transit construction remain in use. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.NativeRelativeCancelScalar
open DifferentialGeometry.Topology Poincare4D.NativeCancelInterpolation

variable (lower upper margin : ℝ) (hm : 0<margin) (hgap : 2*margin<upper-lower)

def profile (x : ℝ) : ℝ :=
  if x∈Ioo lower upper then
    lower+Interp.interpolation (upper-lower) margin (upper-x) (x-lower) else x

theorem profile_of_mem {x : ℝ} (hx : x∈Ioo lower upper) :
    profile lower upper margin x=lower+Interp.interpolation (upper-lower) margin (upper-x) (x-lower) := by
  rw [profile,ite_eq_left hx]

theorem profile_of_notMem {x : ℝ} (hx : x∉Ioo lower upper) : profile lower upper margin x=x := by
  rw [profile,ite_eq_right hx]

include hm hgap

theorem profile_eq_of_le {x : ℝ} (hx : x≤lower+margin/2) : profile lower upper margin x=x := by
  by_cases hi : x∈Ioo lower upper
  · rw [profile_of_mem lower upper margin hi,Interp.interpolation_of_le_half hm (by linarith : x-lower≤margin/2)]
    ring
  · exact profile_of_notMem lower upper margin hi

theorem profile_eq_of_ge {x : ℝ} (hx : upper-margin/2≤x) : profile lower upper margin x=x := by
  by_cases hi : x∈Ioo lower upper
  · rw [profile_of_mem lower upper margin hi,Interp.interpolation_of_le_half_left hm
      (by linarith : upper-x≤margin/2) (by linarith : margin≤x-lower)]
    ring
  · exact profile_of_notMem lower upper margin hi

theorem profile_contDiff : ContDiff ℝ ∞ (profile lower upper margin) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hl : x≤lower
  · have he : profile lower upper margin=ᶠ[𝓝 x] id := by
      filter_upwards [continuousAt_id.eventually_lt continuousAt_const (by linarith : x<lower+margin/2)] with y hy
      exact profile_eq_of_le lower upper margin hm hgap hy.le
    exact contDiffAt_id.congr_of_eventuallyEq he
  by_cases hu : upper≤x
  · have he : profile lower upper margin=ᶠ[𝓝 x] id := by
      filter_upwards [continuousAt_const.eventually_lt continuousAt_id (by linarith : upper-margin/2<x)] with y hy
      exact profile_eq_of_ge lower upper margin hm hgap hy.le
    exact contDiffAt_id.congr_of_eventuallyEq he
  have hi : x∈Ioo lower upper := ⟨lt_of_not_ge hl,lt_of_not_ge hu⟩
  have hp : ContDiffAt ℝ ∞ (fun y : ℝ=>(upper-y,y-lower)) x :=
    (contDiffAt_const.sub contDiffAt_id).prodMk (contDiffAt_id.sub contDiffAt_const)
  have hne : (upper-x)+(x-lower)≠0 := by linarith
  have hc := (Interp.contDiffAt_interpolation_pair (upper-lower) margin hne).comp x hp
  refine ((contDiffAt_const (c:=lower)).add hc).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hi] with y hy
  exact profile_of_mem lower upper margin hy

theorem profile_deriv_pos (x : ℝ) : 0<deriv (profile lower upper margin) x := by
  by_cases hl : x≤lower
  · have he : profile lower upper margin=ᶠ[𝓝 x] id := by
      filter_upwards [continuousAt_id.eventually_lt continuousAt_const (by linarith : x<lower+margin/2)] with y hy
      exact profile_eq_of_le lower upper margin hm hgap hy.le
    rw [Filter.EventuallyEq.deriv_eq he]
    norm_num
  by_cases hu : upper≤x
  · have he : profile lower upper margin=ᶠ[𝓝 x] id := by
      filter_upwards [continuousAt_const.eventually_lt continuousAt_id (by linarith : upper-margin/2<x)] with y hy
      exact profile_eq_of_ge lower upper margin hm hgap hy.le
    rw [Filter.EventuallyEq.deriv_eq he]
    norm_num
  have hi : x∈Ioo lower upper := ⟨lt_of_not_ge hl,lt_of_not_ge hu⟩
  have hd := Interp.hasDerivAt_interpolation_line (upper-lower) margin (upper-x) (x-lower)
  have hneg := Interp.interpolationLineDeriv_neg hm hgap (sub_pos.mpr hi.2) (sub_pos.mpr hi.1)
    (show margin≤upper-x ∨ margin≤x-lower by by_contra hh;push_neg at hh;linarith)
  have hd' : HasDerivAt (fun r : ℝ=>Interp.interpolation (upper-lower) margin (upper-x+r) (x-lower-r))
      (Interp.interpolationLineDeriv (upper-lower) margin (upper-x) (x-lower)) (x-id x) := by
    simpa only [id_eq,sub_self] using hd
  have hc := (hd'.comp x ((hasDerivAt_id x).const_sub x)).const_add lower
  have hpoly : HasDerivAt (fun y : ℝ=>lower+Interp.interpolation (upper-lower) margin (upper-y) (y-lower))
      (-Interp.interpolationLineDeriv (upper-lower) margin (upper-x) (x-lower)) x := by
    convert! hc using 1
    · funext y
      congr 2 <;> ring
    · ring
  have he : profile lower upper margin=ᶠ[𝓝 x]
      (fun y=>lower+Interp.interpolation (upper-lower) margin (upper-y) (y-lower)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with y hy
    exact profile_of_mem lower upper margin hy
  rw [(hpoly.congr_of_eventuallyEq he).deriv]
  linarith

theorem profile_strictMono : StrictMono (profile lower upper margin) :=
  strictMono_of_deriv_pos (profile_deriv_pos lower upper margin hm hgap)

theorem profile_surjective : Surjective (profile lower upper margin) := by
  intro y
  by_cases hi : y∈Ioo lower upper
  · have hlo : profile lower upper margin lower=lower := profile_of_notMem lower upper margin (by simp)
    have hhi : profile lower upper margin upper=upper := profile_of_notMem lower upper margin (by simp)
    have hv : y∈Icc (profile lower upper margin lower) (profile lower upper margin upper) := by
      rw [hlo,hhi];exact ⟨hi.1.le,hi.2.le⟩
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : lower≤upper)
      (profile_contDiff lower upper margin hm hgap).continuous.continuousOn hv
    exact ⟨x,hx⟩
  · exact ⟨y,profile_of_notMem lower upper margin hi⟩

def profileIso : ℝ ≃o ℝ :=
  (profile_strictMono lower upper margin hm hgap).orderIsoOfRightInverse
    (profile lower upper margin) (invFun (profile lower upper margin))
    (rightInverse_invFun (profile_surjective lower upper margin hm hgap))

@[simp] theorem profileIso_apply (x : ℝ) : profileIso lower upper margin hm hgap x=profile lower upper margin x := rfl

theorem inverse_contDiff : ContDiff ℝ ∞ ((profileIso lower upper margin hm hgap).symm : ℝ→ℝ) := by
  apply (profileIso lower upper margin hm hgap).toHomeomorph.contDiff_symm_deriv
    (f':=deriv (profile lower upper margin))
  · intro x
    exact (profile_deriv_pos lower upper margin hm hgap x).ne'
  · intro x
    exact ((profile_contDiff lower upper margin hm hgap).differentiable (by simp) x).hasDerivAt
  · exact profile_contDiff lower upper margin hm hgap

theorem inverse_deriv_pos (x : ℝ) : 0<deriv ((profileIso lower upper margin hm hgap).symm : ℝ→ℝ) x := by
  let e := (profileIso lower upper margin hm hgap).toHomeomorph
  have hd := e.toOpenPartialHomeomorph.hasDerivAt_symm (a:=x) (mem_univ x)
    (profile_deriv_pos lower upper margin hm hgap (e.symm x)).ne'
    (((profile_contDiff lower upper margin hm hgap).differentiable (by simp) (e.symm x)).hasDerivAt)
  change HasDerivAt ((profileIso lower upper margin hm hgap).symm : ℝ→ℝ)
    (deriv (profile lower upper margin) (e.symm x))⁻¹ x at hd
  rw [hd.deriv]
  exact inv_pos.mpr (profile_deriv_pos lower upper margin hm hgap _)

theorem inverse_eq_of_notMem {x : ℝ} (hx : x∉Ioo lower upper) :
    (profileIso lower upper margin hm hgap).symm x=x := by
  apply (profileIso lower upper margin hm hgap).injective
  rw [(profileIso lower upper margin hm hgap).apply_symm_apply,profileIso_apply,
    profile_of_notMem lower upper margin hx]

theorem inverse_mem_Ioo_iff (x : ℝ) :
    (profileIso lower upper margin hm hgap).symm x∈Ioo lower upper ↔ x∈Ioo lower upper := by
  have ha : profileIso lower upper margin hm hgap lower=lower := profile_of_notMem lower upper margin (by simp)
  have hb : profileIso lower upper margin hm hgap upper=upper := profile_of_notMem lower upper margin (by simp)
  constructor
  · intro hx
    have hm0 := (profileIso lower upper margin hm hgap).strictMono hx.1
    have hm1 := (profileIso lower upper margin hm hgap).strictMono hx.2
    simpa only [mem_Ioo,(profileIso lower upper margin hm hgap).apply_symm_apply,ha,hb] using And.intro hm0 hm1
  · intro hx
    constructor
    · apply (profileIso lower upper margin hm hgap).lt_iff_lt.mp
      simpa only [(profileIso lower upper margin hm hgap).apply_symm_apply,ha] using hx.1
    · apply (profileIso lower upper margin hm hgap).lt_iff_lt.mp
      simpa only [(profileIso lower upper margin hm hgap).apply_symm_apply,hb] using hx.2

end Poincare4D.NativeRelativeCancelScalar
