import NativeEndHeightProfileInverseTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff
open Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
open Poincare4D.NativeCancelInterpolation
namespace Poincare4D.NativeEndHeightProfileInverse
variable {a b h : ℝ} (hh : 0<h) (hgap : 2*h<b-a)
include hh hgap

/-- The existing piecewise profile is the same everywhere as the original
interpolation on its constant-positive-sum affine line. -/
theorem profile_eq_global_interpolation (r : ℝ) :
    endHeightProfile a b h r=a+Interp.interpolation (b-a) h (b-r) (r-a) := by
  by_cases hr : r∈Ioo a b
  · exact ite_eq_left hr
  · rw [endHeightProfile,ite_eq_right hr]
    rcases le_or_gt r a with hra | hra
    · rw [Interp.interpolation_of_le_half hh (by linarith : r-a≤h/2)]
      ring
    · have hrb : b≤r := le_of_not_gt (fun hb=>hr ⟨hra,hb⟩)
      rw [Interp.interpolation_of_le_half_left hh (by linarith : b-r≤h/2)
        (by linarith : h≤r-a)]
      ring

theorem profile_contDiff : ContDiff ℝ ∞ (endHeightProfile a b h) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  have H := (Interp.contDiffAt_interpolation_pair (b-a) h
    (p:=(b-r,r-a)) (by dsimp; linarith)).comp r
      ((contDiffAt_const.sub contDiffAt_id).prodMk (contDiffAt_id.sub contDiffAt_const))
  exact (contDiffAt_const.add H).congr_of_eventuallyEq
    (Eventually.of_forall (profile_eq_global_interpolation hh hgap))

theorem profile_eq_id_left {r : ℝ} (hr : r≤a+h/2) :
    endHeightProfile a b h r=r := by
  rw [profile_eq_global_interpolation hh hgap,
    Interp.interpolation_of_le_half hh (by linarith : r-a≤h/2)]
  ring

theorem profile_eq_id_right {r : ℝ} (hr : b-h/2≤r) :
    endHeightProfile a b h r=r := by
  rw [profile_eq_global_interpolation hh hgap,
    Interp.interpolation_of_le_half_left hh (by linarith : b-r≤h/2)
      (by linarith : h≤r-a)]
  ring

/-- Derivative along the exact original interpolation line; no new profile. -/
theorem profile_hasDerivAt_line (r : ℝ) :
    HasDerivAt (endHeightProfile a b h)
      (-Interp.interpolationLineDeriv (b-a) h (b-r) (r-a)) r := by
  have H0 := Interp.hasDerivAt_interpolation_line (b-a) h (b-r) (r-a)
  have H := HasDerivAt.comp_const_sub r r (by simpa only [sub_self] using H0)
  have H' := H.const_add a
  apply H'.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro y
  rw [profile_eq_global_interpolation hh hgap]
  congr 2 <;> ring

theorem profile_deriv_pos (r : ℝ) : 0<deriv (endHeightProfile a b h) r := by
  by_cases hr : r∈Ioo a b
  · rw [(profile_hasDerivAt_line hh hgap r).deriv]
    have hs : 0<b-r := sub_pos.mpr hr.2
    have ht : 0<r-a := sub_pos.mpr hr.1
    have hreg : h≤b-r ∨ h≤r-a := by
      by_contra hn
      push Not at hn
      linarith
    exact neg_pos.mpr (Interp.interpolationLineDeriv_neg hh hgap hs ht hreg)
  · have H : HasDerivAt (endHeightProfile a b h) 1 r := by
      rcases le_or_gt r a with hra | hra
      · have hrsmall : r<a+h/2 := by linarith
        apply (hasDerivAt_id r).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hrsmall] with y hy
        exact profile_eq_id_left hh hgap hy.le
      · have hrb : b≤r := le_of_not_gt (fun hb=>hr ⟨hra,hb⟩)
        have hrlarge : b-h/2<r := by linarith
        apply (hasDerivAt_id r).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hrlarge] with y hy
        exact profile_eq_id_right hh hgap hy.le
    rw [H.deriv]
    norm_num

theorem profile_strictMono : StrictMono (endHeightProfile a b h) :=
  strictMono_of_deriv_pos (profile_deriv_pos hh hgap)

theorem profile_surjective : Surjective (endHeightProfile a b h) := by
  have htop : Tendsto (endHeightProfile a b h) atTop atTop :=
    Filter.Tendsto.congr' (eventually_atTop.2 ⟨b,fun r hr=>
      (profile_eq_id_right hh hgap (by linarith : b-h/2≤r)).symm⟩) tendsto_id
  have hbot : Tendsto (endHeightProfile a b h) atBot atBot :=
    Filter.Tendsto.congr' (eventually_atBot.2 ⟨a,fun r hr=>
      (profile_eq_id_left hh hgap (by linarith : r≤a+h/2)).symm⟩) tendsto_id
  exact (profile_contDiff hh hgap).continuous.surjective htop hbot

end Poincare4D.NativeEndHeightProfileInverse
