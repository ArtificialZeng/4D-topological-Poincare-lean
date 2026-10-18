import ClaspOriginalBandCoordinates
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricRadialCompactification

/-! A constructed supported ambient plane shear for the SAME fixed cut bands.
Its explicit inverse precedes compactification; no isotopy/comparison is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspBandShear
open Set Metric Topology
open IndependentSignedClasp ClaspRelativeCut

def clip (x : ℝ) : ℝ := max (-1) (min 1 x)
theorem clip_bounds (x : ℝ) : |clip x| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
theorem clip_eq {x : ℝ} (hx : |x|≤1) : clip x=x := by
  rw [clip,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

def slope (b : Bool) (t : unitInterval) : ℝ :=
  (if b then -1 else 1)*(4/3)*((t:ℝ)-1/2)
theorem slope_bound (b : Bool) (t : unitInterval) : |slope b t|≤2/3 := by
  have h : 0≤(t:ℝ) ∧ (t:ℝ)≤1:=t.property
  rw [abs_le]
  cases b <;> dsimp [slope] <;> constructor <;> linarith

def raw (a : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := z-(a*clip z.re:ℝ)*Complex.I
  invFun z := z+(a*clip z.re:ℝ)*Complex.I
  left_inv z := by apply Complex.ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun := by unfold clip; fun_prop
  continuous_invFun := by unfold clip; fun_prop

theorem raw_bound (b : Bool) (t : unitInterval) (z : ℂ) :
    ‖raw (slope b t) z-z‖≤2/3 := by
  have he : raw (slope b t) z-z=(-(slope b t)*clip z.re:ℝ)*Complex.I := by
    apply Complex.ext <;> simp [raw]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_mul,abs_neg]
  calc
    _ ≤ (2/3)*1 := mul_le_mul (slope_bound b t) (clip_bounds z.re) (abs_nonneg _) (by norm_num)
    _ = _ := by ring

def frame : ℂ ≃ₜ ℂ where
  toFun z := 6*(z-1/2)
  invFun z := z/6+1/2
  left_inv z := by ring
  right_inv z := by ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem frame_norm (z : ℂ) : ‖frame z‖=6*‖z-1/2‖ := by
  change ‖(6:ℂ)*(z-1/2)‖=_
  rw [norm_mul]
  norm_num

def plane (b : Bool) (t : unitInterval) : ℂ ≃ₜ ℂ :=
  (frame.trans ((raw (slope b t)).radialCompactification (raw_bound b t))).trans frame.symm

theorem plane_apply (b : Bool) (t : unitInterval) (z : ℂ) :
    plane b t z=frame.symm ((raw (slope b t)).radialCompactification (raw_bound b t) (frame z)) := rfl

theorem plane_fixed (b : Bool) (t : unitInterval) {z : ℂ} (hz : 1/3≤‖z-1/2‖) :
    plane b t z=z := by
  rw [plane_apply]
  have hh : frame z∈(ball (0:ℂ) 2)ᶜ := by
    rw [mem_compl_iff,mem_ball_zero_iff,not_lt,frame_norm]
    linarith
  rw [((raw (slope b t)).radialCompactification_eqOn_compl (raw_bound b t)).1 hh]
  exact frame.symm_apply_apply z

theorem plane_symm_fixed (b : Bool) (t : unitInterval) {z : ℂ} (hz : 1/3≤‖z-1/2‖) :
    (plane b t).symm z=z := by
  apply (plane b t).injective
  rw [Homeomorph.apply_symm_apply,plane_fixed b t hz]

theorem continuous_plane (b : Bool) : Continuous (fun p : unitInterval × ℂ => plane b p.1 p.2) := by
  have hf : Continuous (fun p : unitInterval × ℂ => raw (slope b p.1) p.2) := by
    change Continuous (fun p : unitInterval × ℂ => p.2-(slope b p.1*clip p.2.re:ℝ)*Complex.I)
    unfold slope clip
    fun_prop
  have hc := Homeomorph.continuous_parametric_radialCompactification
    (fun t => raw (slope b t)) hf (raw_bound b)
  exact frame.symm.continuous.comp (hc.comp (continuous_fst.prodMk (frame.continuous.comp continuous_snd)))

theorem continuous_plane_symm (b : Bool) : Continuous (fun p : unitInterval × ℂ => (plane b p.1).symm p.2) := by
  have hf : Continuous (fun p : unitInterval × ℂ => (raw (slope b p.1)).symm p.2) := by
    change Continuous (fun p : unitInterval × ℂ => p.2+(slope b p.1*clip p.2.re:ℝ)*Complex.I)
    unfold slope clip
    fun_prop
  have hc := Homeomorph.continuous_parametric_radialCompactification_symm
    (fun t => raw (slope b t)) hf (raw_bound b)
  exact frame.symm.continuous.comp (hc.comp (continuous_fst.prodMk (frame.continuous.comp continuous_snd)))

/-- Actual agreement, with both compactification norm conditions retained. -/
theorem plane_linear (b : Bool) (t : unitInterval) (z : ℂ)
    (hz : ‖frame z‖≤1) (hi : ‖raw (slope b t) (frame z)‖≤1) :
    plane b t z=⟨z.re,z.im-slope b t*(z.re-1/2)⟩ := by
  rw [plane_apply,(raw (slope b t)).radialCompactification_apply_of_norm_le (raw_bound b t) hz hi]
  have hr : |(frame z).re|≤1 := (Complex.abs_re_le_norm _).trans hz
  change (raw (slope b t) (frame z)/6+1/2:ℂ)=_
  change ((frame z-(slope b t*clip (frame z).re:ℝ)*Complex.I)/6+1/2:ℂ)=_
  rw [clip_eq hr]
  apply Complex.ext <;> simp [frame]
  ring

end Poincare4D.ClaspBandShear
