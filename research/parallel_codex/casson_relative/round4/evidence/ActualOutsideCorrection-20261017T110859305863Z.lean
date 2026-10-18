import ActualPageStrip
import Poincare4D.PuncturedNormalWinding
import Mathlib.Analysis.Real.Pi.Bounds

/-! Immediate consumer: the global nonvanishing outside page field, matched
to BOTH whole port circles and the actual closed outside tube strip. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round4ActualOutsideCorrection
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPeriodicOutside

abbrev PortCircle := sphere (0:Plane) portRadius
abbrev Strip (d : ℝ) := I × Icc (-d) d

private def leftBase (v : PortCircle) : outsideBase :=
  ⟨1+(v:Plane), by simpa only [GlobalSelfPlumbing.center, Bool.false_eq_true, ite_false] using
    innerPort_mem_outsideBase false v⟩
private def rightBase (v : PortCircle) : outsideBase :=
  ⟨-1+(v:Plane), by simpa only [GlobalSelfPlumbing.center, ite_true] using
    innerPort_mem_outsideBase true v⟩

private def leftReal (negative : Bool) (z : Plane) : ℝ :=
  BoundaryPeriodicLocal.epsilon negative * Complex.arg (z+1)
private def rightReal (negative : Bool) (z : Plane) : ℝ :=
  BoundaryPeriodicLocal.epsilon negative * (Real.pi+Complex.arg (1-z))
private def stripReal (negative : Bool) {d : ℝ} (p : Strip d) : ℝ :=
  BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0 -
    BoundaryPeriodicLocal.phaseConstant negative +
    BoundaryPeriodicLocal.epsilon negative *
      (Complex.arg (gamma p.1 p.2-1)+Complex.arg (gamma p.1 p.2+1))

private theorem arg_direction {d : ℝ} (hdw : d < BoundaryPeriodicFamily.width)
    (u : Icc (-d) d) :
    Complex.arg (portRadius • direction u) = Real.pi/2+(u:ℝ)/2 := by
  have hdg := hdw.trans BoundaryPeriodicFamily.width_lt_local
  have hu : |(u:ℝ)| < 1/8 := by
    exact (abs_le.mpr u.property).trans_lt (by
      norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius] at hdg ⊢
      exact hdg)
  have hangle : Real.pi/2+(u:ℝ)/2 ∈ Ioc (-Real.pi) Real.pi := by
    have h := abs_lt.mp hu
    constructor <;> linarith [Real.pi_gt_three]
  have he : direction u = Complex.cos ((Real.pi/2+(u:ℝ)/2):ℝ) +
      Complex.sin ((Real.pi/2+(u:ℝ)/2):ℝ)*Complex.I := by
    apply Complex.ext <;> simp [direction_re,direction_im,Complex.cos_ofReal,Complex.sin_ofReal,Real.cos_add,Real.sin_add]
  rw [he, Complex.real_smul]
  exact Complex.arg_mul_cos_add_sin_mul_I (by norm_num : (0:ℝ)<portRadius) hangle

private theorem strip_left {d : ℝ} (hdw : d < BoundaryPeriodicFamily.width)
    (negative : Bool) (u : Icc (-d) d) :
    stripReal negative ((0:I),u) = leftReal negative (gamma 0 u) := by
  have ha : Complex.arg (gamma 0 u-1) = Real.pi/2+(u:ℝ)/2 := by
    rw [gamma_zero, add_sub_cancel_left]
    exact arg_direction hdw u
  dsimp only [stripReal,leftReal]
  simp only [unitInterval.coe_zero]
  rw [ha]
  cases negative <;>
    dsimp [BoundaryPeriodicFamily.normalAngle, smoothstep,
      BoundaryPeriodicLocal.epsilon,BoundaryPeriodicLocal.phaseConstant] <;> ring

private theorem strip_right {d : ℝ} (hdw : d < BoundaryPeriodicFamily.width)
    (hup : ∀ p : Strip d, 0 < (gamma p.1 p.2).im)
    (negative : Bool) (u : Icc (-d) d) :
    stripReal negative ((1:I),u) = rightReal negative (gamma 1 u) := by
  have ha : Complex.arg (gamma 1 u+1) = Real.pi/2-(u:ℝ)/2 := by
    rw [gamma_one, show -1+portRadius • direction (-(u:ℝ))+1 =
      portRadius • direction (-(u:ℝ)) by abel]
    have hn : -(u:ℝ) ∈ Icc (-d) d := ⟨by linarith [u.property.2], by linarith [u.property.1]⟩
    simpa only [neg_div, sub_eq_add_neg] using arg_direction hdw ⟨-(u:ℝ),hn⟩
  have hb : Real.pi+Complex.arg (1-gamma 1 u) = Complex.arg (gamma 1 u-1) := by
    have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos
      (x:=gamma 1 u-1) (by simpa using hup ((1:I),u))
    rw [show -(gamma 1 u-1)=1-gamma 1 u by abel] at h
    linarith
  dsimp only [stripReal,rightReal]
  simp only [unitInterval.coe_one]
  rw [ha,hb]
  cases negative <;>
    dsimp [BoundaryPeriodicFamily.normalAngle, smoothstep,
      BoundaryPeriodicLocal.epsilon,BoundaryPeriodicLocal.phaseConstant] <;> ring

private theorem continuous_left_real (negative : Bool) :
    Continuous (fun v : PortCircle => leftReal negative (leftBase v)) := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro v
  apply (Complex.continuousAt_arg ?_).comp
    ((continuous_const.add continuous_subtype_val).add continuous_const).continuousAt
  apply Or.inl
  change 0 < (1+(v:Plane)+1).re
  have h := (Complex.abs_re_le_norm (v:Plane)).trans_eq
    (mem_sphere_zero_iff_norm.mp v.property)
  have hv := (le_abs_self (v:Plane).re).trans h
  have hl := (neg_le_neg h).trans (neg_abs_le (v:Plane).re)
  norm_num [portRadius] at *
  linarith

private theorem continuous_right_real (negative : Bool) :
    Continuous (fun v : PortCircle => rightReal negative (rightBase v)) := by
  apply continuous_const.mul
  apply continuous_const.add
  apply continuous_iff_continuousAt.mpr
  intro v
  apply (Complex.continuousAt_arg ?_).comp
    (continuous_const.sub (continuous_const.add continuous_subtype_val)).continuousAt
  apply Or.inl
  change 0 < (1-(-1+(v:Plane))).re
  have h := (Complex.abs_re_le_norm (v:Plane)).trans_eq
    (mem_sphere_zero_iff_norm.mp v.property)
  have hv := (le_abs_self (v:Plane).re).trans h
  norm_num [portRadius] at *
  linarith

private theorem continuous_strip_real {d : ℝ}
    (hup : ∀ p : Strip d, 0 < (gamma p.1 p.2).im) (negative : Bool) :
    Continuous (stripReal negative : Strip d → ℝ) := by
  have hg : Continuous (fun p : Strip d => gamma p.1 p.2) :=
    continuous_gamma.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have ha : Continuous (fun p : Strip d => Complex.arg (gamma p.1 p.2-1)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (Complex.continuousAt_arg (Or.inr (by simpa using (hup p).ne'))).comp
      (hg.sub continuous_const).continuousAt
  have hb : Continuous (fun p : Strip d => Complex.arg (gamma p.1 p.2+1)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (Complex.continuousAt_arg (Or.inr (by simpa using (hup p).ne'))).comp
      (hg.add continuous_const).continuousAt
  have hn : Continuous (fun p : Strip d =>
      BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0) := by
    unfold BoundaryPeriodicFamily.normalAngle smoothstep
    fun_prop
  exact (hn.sub continuous_const).add (continuous_const.mul (ha.add hb))

end Poincare4D.Round4ActualOutsideCorrection
