import CompactConeInnerAgreement

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeCompactCollar
open PositiveConeGauge PositiveRadialCompactCollar
variable {m : ℕ}

theorem continuousAt_scaleForward (C : Config) (z : unitInterval × Cone m) (hz : z.2≠0) :
    ContinuousAt (fun z : unitInterval × Cone m => scaleForward C z.1 z.2) z := by
  have hp := (continuousAt_parameters C z.2 hz).comp continuous_snd.continuousAt
  have hcoords : ContinuousAt (fun y : unitInterval × Cone m =>
      (parameters C y.2,(y.1,radius y.2))) z :=
    hp.prodMk (continuous_fst.continuousAt.prodMk
      (continuous_radius.continuousAt.comp continuous_snd.continuousAt))
  have hr := continuous_isotopy.continuousAt.comp hcoords
  have hc := NNReal.continuous_coe.continuousAt.comp hr
  exact hc.div ((NNReal.continuous_coe.comp continuous_radius).comp continuous_snd).continuousAt
    (radius_pos z.2 hz).ne'

theorem continuousAt_scaleBackward (C : Config) (z : unitInterval × Cone m) (hz : z.2≠0) :
    ContinuousAt (fun z : unitInterval × Cone m => scaleBackward C z.1 z.2) z := by
  have hp := (continuousAt_parameters C z.2 hz).comp continuous_snd.continuousAt
  have hcoords : ContinuousAt (fun y : unitInterval × Cone m =>
      (parameters C y.2,(y.1,radius y.2))) z :=
    hp.prodMk (continuous_fst.continuousAt.prodMk
      (continuous_radius.continuousAt.comp continuous_snd.continuousAt))
  have hr := continuous_isotopy_symm.continuousAt.comp hcoords
  have hc := NNReal.continuous_coe.continuousAt.comp hr
  exact hc.div ((NNReal.continuous_coe.comp continuous_radius).comp continuous_snd).continuousAt
    (radius_pos z.2 hz).ne'

theorem continuous_compactForward (C : Config) :
    Continuous (fun z : unitInterval × Cone m => compactForward C z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.2=0
  · have hr := (continuous_forward C.r₀ C.h C.r₁ C.r₀_pos C.h_pos C.r₁_pos).continuousAt (x:=z)
    apply hr.congr_of_eventuallyEq
    have hB : Continuous (fun y : unitInterval × Cone m => gauge C.r₀ C.h y.2) :=
      (continuous_gauge C.r₀ C.h).comp continuous_snd
    have hBz : gauge C.r₀ C.h z.2<1 := by rw [hz,gauge_zero]; norm_num
    have hevent := (isOpen_lt hB continuous_const).mem_nhds hBz
    filter_upwards [hevent] with y hy
    exact compactForward_eq_raw_on_rectangle C y.1 y.2
      ((gauge_le_one_iff C.r₀ C.h C.r₀_pos C.h_pos y.2).mp hy.le)
  · exact continuous_dilate.continuousAt.comp
      ((continuousAt_scaleForward C z hz).prodMk continuous_snd.continuousAt)

theorem continuous_compactBackward (C : Config) :
    Continuous (fun z : unitInterval × Cone m => compactBackward C z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.2=0
  · have hr := (continuous_backward C.r₀ C.h C.r₁ C.r₀_pos C.h_pos C.r₁_pos).continuousAt (x:=z)
    apply hr.congr_of_eventuallyEq
    have hB : Continuous (fun y : unitInterval × Cone m =>
        gauge C.r₀ C.h (backward C.r₀ C.h C.r₁ y.1 y.2)) :=
      (continuous_gauge C.r₀ C.h).comp
        (continuous_backward C.r₀ C.h C.r₁ C.r₀_pos C.h_pos C.r₁_pos)
    have hBz : gauge C.r₀ C.h (backward C.r₀ C.h C.r₁ z.1 z.2)<1 := by
      simp only [hz,backward_zero,gauge_zero]
      norm_num
    have hevent := (isOpen_lt hB continuous_const).mem_nhds hBz
    filter_upwards [hevent] with y hy
    exact compactBackward_eq_raw_when_preimage_in_rectangle C y.1 y.2
      ((gauge_le_one_iff C.r₀ C.h C.r₀_pos C.h_pos _).mp hy.le)
  · exact continuous_dilate.continuousAt.comp
      ((continuousAt_scaleBackward C z hz).prodMk continuous_snd.continuousAt)

end Poincare4D.PositiveConeCompactCollar
