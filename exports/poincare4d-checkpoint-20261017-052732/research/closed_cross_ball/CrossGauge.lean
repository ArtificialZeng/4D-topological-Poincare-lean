import Poincare4D.KinkyPlumbing
import Poincare4D.StandardKirbyReference

/-! A positive homogeneous radial gauge for the actual union of two closed
plumbing tubes. No convexity of that union is assumed. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ClosedCrossBall
open Set Metric Topology
open KinkyPlumbing

abbrev E4 := StandardKirbyReference.E4
abbrev coordinates := StandardKirbyReference.realCoordinates

def crossGauge (r R:ℝ) (p:Ambient) : ℝ :=
  min (max (‖p.1‖/R) (‖p.2‖/r)) (max (‖p.1‖/r) (‖p.2‖/R))

@[fun_prop] theorem continuous_crossGauge (r R:ℝ) : Continuous (crossGauge r R) := by
  unfold crossGauge
  fun_prop

@[simp] theorem crossGauge_zero (r R:ℝ) : crossGauge r R 0=0 := by simp [crossGauge]

theorem crossGauge_nonneg {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:Ambient) :
    0≤crossGauge r R p := by
  have hR:=hr.trans_le hrR
  apply le_min
  · exact (div_nonneg (norm_nonneg _) hR.le).trans (le_max_left _ _)
  · exact (div_nonneg (norm_nonneg _) hr.le).trans (le_max_left _ _)

theorem crossGauge_smul (r R t:ℝ) (ht:0≤t) (p:Ambient) :
    crossGauge r R (t • p)=t*crossGauge r R p := by
  simp only [crossGauge,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht,mul_div_assoc]
  rw [←mul_max_of_nonneg _ _ ht,←mul_max_of_nonneg _ _ ht,←mul_min_of_nonneg _ _ ht]

theorem norm_div_le_crossGauge {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:Ambient) :
    ‖p‖/R≤crossGauge r R p := by
  have hR:=hr.trans_le hrR
  have ha:=div_le_div_of_nonneg_left (norm_nonneg p.1) hr hrR
  have hb:=div_le_div_of_nonneg_left (norm_nonneg p.2) hr hrR
  rw [Prod.norm_def,←max_div_div_right hR.le]
  exact le_min (max_le_max le_rfl hb) (max_le_max ha le_rfl)

theorem crossGauge_le_norm_div {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:Ambient) :
    crossGauge r R p≤‖p‖/r := by
  have ha:=div_le_div_of_nonneg_left (norm_nonneg p.1) hr hrR
  rw [Prod.norm_def,←max_div_div_right hr.le]
  exact (min_le_left _ _).trans (max_le_max ha le_rfl)

theorem crossGauge_pos {r R:ℝ} (hr:0<r) (hrR:r≤R) {p:Ambient} (hp:p≠0) :
    0<crossGauge r R p :=
  (div_pos (norm_pos_iff.mpr hp) (hr.trans_le hrR)).trans_le
    (norm_div_le_crossGauge hr hrR p)

theorem crossGauge_eq_zero_iff {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:Ambient) :
    crossGauge r R p=0 ↔ p=0 := by
  constructor
  · intro h
    by_contra hp
    exact (crossGauge_pos hr hrR hp).ne' h
  · rintro rfl
    exact crossGauge_zero r R

theorem mem_closedCrossSet_iff {r R:ℝ} (hr:0<r) (hrR:r≤R) (p:Ambient) :
    p∈closedCrossSet r R ↔ crossGauge r R p≤1 := by
  have hR:=hr.trans_le hrR
  simp only [closedCrossSet,mem_union,closedTube,mem_ofPred_eq,crossGauge,
    min_le_iff,max_le_iff,div_le_one hr,div_le_one hR]

theorem isCompact_closedCrossSet (r R:ℝ) : IsCompact (closedCrossSet r R) :=
  (isCompact_closedTube r R).union (isCompact_closedTube R r)

@[simp] theorem coordinates_zero : coordinates (0:Ambient)=0 := by
  ext i
  fin_cases i <;> rfl

theorem coordinates_smul (t:ℝ) (p:Ambient) : coordinates (t•p)=t•coordinates p := by
  change WithLp.toLp 2 ![(t•p.1).re,(t•p.1).im,(t•p.2).re,(t•p.2).im]=
    t • WithLp.toLp 2 ![p.1.re,p.1.im,p.2.re,p.2.im]
  ext i
  fin_cases i <;> simp

@[simp] theorem coordinates_symm_zero : coordinates.symm (0:E4)=0 := by
  apply coordinates.injective
  rw [Homeomorph.apply_symm_apply,coordinates_zero]

theorem coordinates_symm_smul (t:ℝ) (y:E4) :
    coordinates.symm (t•y)=t•coordinates.symm y := by
  apply coordinates.injective
  rw [Homeomorph.apply_symm_apply,coordinates_smul,Homeomorph.apply_symm_apply]

theorem norm_coordinates_pos {p:Ambient} (hp:p≠0) : 0<‖coordinates p‖ := by
  apply norm_pos_iff.mpr
  exact fun h => hp (coordinates.injective (h.trans coordinates_zero.symm))

theorem norm_coordinates_sq (p:Ambient) :
    ‖coordinates p‖^2=‖p.1‖^2+‖p.2‖^2 :=
  StandardKirbyReference.norm_realCoordinates_sq p

end Poincare4D.ClosedCrossBall
