import Poincare4D.BoundaryOutsideFlowbox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

/-!
A concrete transverse planar strip with both complete port faces.  The
uniform small-width statement is proved from the explicit formula; it is
not a field of a proposed periodic neighborhood.
-/

noncomputable section

namespace Poincare4D.BoundaryPeriodicOutside

open Set Metric Topology
open scoped ContDiff
open GlobalSelfPlumbing

def hump (t : ℝ) : ℝ := t * (1-t)

def smoothstep (t : ℝ) : ℝ := 3*t^2-2*t^3

def gammaX (t u : ℝ) : ℝ :=
  (1-2*t) * (1+2*hump t-(portRadius+5*portRadius*hump t)*Real.sin (u/2))

def gammaY (t u : ℝ) : ℝ :=
  (portRadius+3*portRadius*hump t)*Real.cos (u/2)-4*u*(hump t)^2

def gamma (t u : ℝ) : Plane := (gammaX t u : ℂ) + Complex.I*(gammaY t u : ℂ)

@[simp] theorem gamma_re (t u : ℝ) : (gamma t u).re = gammaX t u := by simp [gamma]
@[simp] theorem gamma_im (t u : ℝ) : (gamma t u).im = gammaY t u := by simp [gamma]

theorem continuous_gamma : Continuous (fun p : ℝ × ℝ => gamma p.1 p.2) := by
  unfold gamma gammaX gammaY hump
  fun_prop

theorem contDiff_gamma : ContDiff ℝ ∞ (fun p : ℝ × ℝ => gamma p.1 p.2) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ => gammaX p.1 p.2) := by
    unfold gammaX hump
    fun_prop
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ => gammaY p.1 p.2) := by
    unfold gammaY hump
    fun_prop
  exact (Complex.ofRealCLM.contDiff.comp hx).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hy))

def direction (u : ℝ) : Plane := Complex.I * (Circle.exp (u/2) : ℂ)

@[simp] theorem norm_direction (u : ℝ) : ‖direction u‖ = 1 := by
  rw [direction, norm_mul, Complex.norm_I, Circle.norm_coe, one_mul]
@[simp] theorem direction_re (u : ℝ) : (direction u).re = -Real.sin (u/2) := by
  simp only [direction, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
@[simp] theorem direction_im (u : ℝ) : (direction u).im = Real.cos (u/2) := by
  simp only [direction, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem gamma_zero (u : ℝ) : gamma 0 u = 1 + portRadius • direction u := by
  apply Complex.ext
  · simp [gammaX, hump]
    ring
  · simp [gammaY, hump]

theorem gamma_one (u : ℝ) : gamma 1 u = -1 + portRadius • direction (-u) := by
  have hneg : -u/2 = -(u/2) := by ring
  apply Complex.ext
  · simp [gammaX, hump, hneg]
    ring
  · simp [gammaY, hump, hneg]

theorem gamma_eq_bezier (t u : ℝ) :
    gamma t u =
      (1-t)^3 • (1+portRadius • direction u) +
      (3*t*(1-t)^2) • (1+(2*portRadius) • direction u) +
      (3*t^2*(1-t)) • (-1+(2*portRadius) • direction (-u)) +
      t^3 • (-1+portRadius • direction (-u)) -
      Complex.I*((4*u*t^2*(1-t)^2:ℝ):ℂ) := by
  have hneg : -u/2 = -(u/2) := by ring
  apply Complex.ext <;>
    simp only [gamma_re, gamma_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, direction_re,
      direction_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      hneg, Real.sin_neg, Real.cos_neg, smul_eq_mul] <;>
    dsimp [gammaX, gammaY, hump] <;> ring

theorem gamma_core_re (t : ℝ) : (gamma t 0).re = 1-2*smoothstep t := by
  simp [gammaX, hump, smoothstep]
  ring

theorem gamma_core_im (t : ℝ) : (gamma t 0).im = portRadius+3*portRadius*t*(1-t) := by
  simp [gammaY, hump]
  ring

theorem hump_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ hump t :=
  mul_nonneg ht.1 (sub_nonneg.mpr ht.2)

theorem hump_le_quarter (t : ℝ) : hump t ≤ 1/4 := by
  dsimp [hump]
  nlinarith [sq_nonneg (t-1/2)]

theorem smoothstep_mem {t : ℝ} (ht : t ∈ Icc 0 1) : smoothstep t ∈ Icc 0 1 := by
  have h0 := mul_nonneg (sq_nonneg t) (show 0 ≤ 3-2*t by linarith [ht.2])
  have h1 := mul_nonneg (sq_nonneg (1-t)) (show 0 ≤ 1+2*t by linarith [ht.1])
  dsimp [smoothstep]
  constructor <;> nlinarith

theorem gamma_core_norm_lt {t : ℝ} (ht : t ∈ Icc 0 1) : ‖gamma t 0‖ < 3 := by
  have hf := smoothstep_mem ht
  have hx : |gammaX t 0| ≤ 1 := by
    have he : gammaX t 0 = 1-2*smoothstep t := by simpa only [gamma_re] using gamma_core_re t
    rw [he, abs_le]
    constructor <;> linarith [hf.1, hf.2]
  have hy0 : 0 ≤ gammaY t 0 := by
    have hh := hump_nonneg ht
    have hy : gammaY t 0 = portRadius+3*portRadius*hump t := by simp [gammaY]
    rw [hy]
    positivity
  have hy : gammaY t 0 ≤ 7/16 := by
    have hh := hump_le_quarter t
    have he : gammaY t 0 = portRadius+3*portRadius*hump t := by simp [gammaY]
    rw [he]
    norm_num [portRadius] at *
    linarith
  have hn := norm_add_le ((gammaX t 0 : ℝ) : ℂ) (Complex.I*(gammaY t 0 : ℂ))
  change ‖gamma t 0‖ ≤ _ at hn
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
    abs_of_nonneg hy0] at hn
  linarith

theorem hump_reflect (t : ℝ) : hump (1-t) = hump t := by dsimp [hump]; ring

theorem gamma_reflect (t u : ℝ) : gamma (1-t) u = -star (gamma t u) := by
  apply Complex.ext
  · simp [gammaX, hump_reflect]
    ring
  · simp [gammaY, hump_reflect]

theorem gamma_re_nonneg {t : ℝ} (ht : t ∈ Icc 0 (1/2)) (u : ℝ) :
    0 ≤ (gamma t u).re := by
  have hh := hump_nonneg (show t ∈ Icc 0 1 from ⟨ht.1, ht.2.trans (by norm_num)⟩)
  have hb : 0 ≤ portRadius+5*portRadius*hump t := by positivity
  have hs := mul_nonneg hb (sub_nonneg.mpr (Real.sin_le_one (u/2)))
  have hp : 0 ≤ 1+2*hump t-(portRadius+5*portRadius*hump t)*Real.sin (u/2) := by
    norm_num [portRadius] at *
    nlinarith
  rw [gamma_re]
  change 0 ≤ (1-2*t)*(1+2*hump t-(portRadius+5*portRadius*hump t)*Real.sin (u/2))
  exact mul_nonneg (by linarith [ht.2]) hp

/-- Projection onto the actual moving radial direction at the first port. -/
def projection (t u : ℝ) : ℝ :=
  ((gamma t u-1) * star (direction u)).re

theorem projection_le_norm (t u : ℝ) : projection t u ≤ ‖gamma t u-1‖ := by
  have h := Complex.re_le_norm ((gamma t u-1)*star (direction u))
  simpa only [projection, norm_mul, norm_star, norm_direction, mul_one] using h

def outwardCoefficient (t u : ℝ) : ℝ :=
  3*portRadius*(1-t)+2*t*(3-2*t)*Real.sin (u/2) -
    2*portRadius*t*(6-5*t)*(Real.sin (u/2))^2 -
      4*u*t*(1-t)^2*Real.cos (u/2)

theorem continuous_outwardCoefficient :
    Continuous (fun p : ℝ × ℝ => outwardCoefficient p.1 p.2) := by
  unfold outwardCoefficient
  fun_prop

theorem projection_eq (t u : ℝ) :
    projection t u = portRadius+t*outwardCoefficient t u := by
  have htrig := Real.sin_sq_add_cos_sq (u/2)
  simp only [projection, Complex.mul_re, Complex.sub_re, Complex.sub_im, gamma_re, gamma_im,
    Complex.one_re, Complex.one_im, sub_zero, Complex.star_def, Complex.conj_re,
    Complex.conj_im, direction_re, direction_im]
  dsimp [gammaX, gammaY, hump, outwardCoefficient]
  linear_combination (portRadius+3*portRadius*t*(1-t))*htrig

theorem outwardCoefficient_core (t : ℝ) :
    outwardCoefficient t 0 = 3*portRadius*(1-t) := by simp [outwardCoefficient]

/-- Positivity survives uniformly along the closed half arc, including its
port endpoint. The radial factor `t` is retained exactly in `projection_eq`. -/
theorem exists_uniform_half_strip :
    ∃ δ > 0, ∀ t ∈ Icc (0:ℝ) (1/2), ∀ u : ℝ, |u| < δ →
      0 < outwardCoefficient t u ∧ ‖gamma t u‖ < 3 := by
  let W : Set (ℝ × ℝ) := {p | 0 < outwardCoefficient p.1 p.2 ∧ ‖gamma p.1 p.2‖ < 3}
  have hopen : IsOpen W :=
    (isOpen_lt continuous_const continuous_outwardCoefficient).inter
      (isOpen_lt continuous_gamma.norm continuous_const)
  have hzero : Icc (0:ℝ) (1/2) ×ˢ {(0:ℝ)} ⊆ W := by
    rintro ⟨t,u⟩ ⟨ht,hu⟩
    have hu' : u=0 := mem_singleton_iff.mp hu
    subst u
    refine ⟨?_, gamma_core_norm_lt ⟨ht.1, ht.2.trans (by norm_num)⟩⟩
    rw [outwardCoefficient_core]
    exact mul_pos (by norm_num) (by linarith [ht.2])
  obtain ⟨U,V,_hU,hV,hUI,hV0,hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hzero
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV 0 (hV0 (by simp))
  refine ⟨δ,hδ,?_⟩
  intro t ht u hu
  exact (show (t,u) ∈ W from hUV
    (show (t,u) ∈ U ×ˢ V from ⟨hUI ht,hball (by simpa [mem_ball, dist_eq_norm] using hu)⟩))

theorem half_strip_mem_outsideBase {t u : ℝ} (ht : t ∈ Icc 0 (1/2))
    (hp : 0 < outwardCoefficient t u) (hn : ‖gamma t u‖ < 3) :
    gamma t u ∈ outsideBase := by
  have hnear : portRadius ≤ ‖gamma t u-1‖ := by
    have he := projection_eq t u
    have hb := projection_le_norm t u
    have hm := mul_nonneg ht.1 hp.le
    linarith
  have hfar : portRadius ≤ ‖gamma t u-(-1)‖ := by
    have he := Complex.re_le_norm (gamma t u-(-1))
    have hx := gamma_re_nonneg ht u
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at he
    norm_num [portRadius] at *
    linarith
  refine ⟨mem_closedBall_zero_iff.mpr hn.le, ?_⟩
  rintro (h | h)
  · exact (not_lt_of_ge hnear) (by simpa [mem_ball, dist_eq_norm] using h)
  · exact (not_lt_of_ge hfar) (by simpa [mem_ball, dist_eq_norm] using h)

theorem reflected_mem_outsideBase {z : Plane} (hz : -star z ∈ outsideBase) :
    z ∈ outsideBase := by
  have hn : ‖z‖ ≤ 3 := by
    simpa using mem_closedBall_zero_iff.mp hz.1
  refine ⟨mem_closedBall_zero_iff.mpr hn, ?_⟩
  rintro (h | h)
  · apply hz.2
    right
    have he : -star z-(-1) = -star (z-1) := by simp; ring
    simpa only [mem_ball, dist_eq_norm, he, norm_neg, norm_star] using h
  · apply hz.2
    left
    have he : -star z-1 = -star (z-(-1)) := by simp; ring
    simpa only [mem_ball, dist_eq_norm, he, norm_neg, norm_star] using h

/-- A single positive width works at every time, including both entire
moving port faces. This is actual membership in the holed outside base. -/
theorem exists_uniform_strip :
    ∃ δ > 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ u : ℝ, |u| < δ →
      gamma t u ∈ outsideBase ∧ ‖gamma t u‖ < 3 := by
  obtain ⟨δ,hδ,hhalf⟩ := exists_uniform_half_strip
  refine ⟨δ,hδ,?_⟩
  intro t ht u hu
  by_cases hmid : t ≤ 1/2
  · have hh := hhalf t ⟨ht.1,hmid⟩ u hu
    exact ⟨half_strip_mem_outsideBase ⟨ht.1,hmid⟩ hh.1 hh.2,hh.2⟩
  · have hreflect : 1-t ∈ Icc (0:ℝ) (1/2) := by constructor <;> linarith [ht.2]
    have hh := hhalf (1-t) hreflect u hu
    have hb := half_strip_mem_outsideBase hreflect hh.1 hh.2
    rw [gamma_reflect] at hb
    refine ⟨reflected_mem_outsideBase hb,?_⟩
    simpa only [gamma_reflect, norm_neg, norm_star] using hh.2

theorem half_strip_mem_baseSet {t u : ℝ} (ht : t ∈ Ioc 0 (1/2))
    (hp : 0 < outwardCoefficient t u) (hn : ‖gamma t u‖ < 3) :
    gamma t u ∈ BoundaryOutsideFlowbox.baseSet := by
  have hnear : portRadius < ‖gamma t u-1‖ := by
    have he := projection_eq t u
    have hb := projection_le_norm t u
    have hm := mul_pos ht.1 hp
    linarith
  have hfar : portRadius < ‖gamma t u-(-1)‖ := by
    have he := Complex.re_le_norm (gamma t u-(-1))
    have hx := gamma_re_nonneg ⟨ht.1.le,ht.2⟩ u
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at he
    norm_num [portRadius] at *
    linarith
  exact ⟨hn, by simpa only [dist_eq_norm] using hnear,
    by simpa only [dist_eq_norm] using hfar⟩

theorem reflected_mem_baseSet {z : Plane}
    (hz : -star z ∈ BoundaryOutsideFlowbox.baseSet) : z ∈ BoundaryOutsideFlowbox.baseSet := by
  have he0 : -star z-(-1) = -star (z-1) := by simp; ring
  have he1 : -star z-1 = -star (z-(-1)) := by simp; ring
  refine ⟨by simpa only [norm_neg,norm_star] using hz.1, ?_, ?_⟩
  · simpa only [dist_eq_norm,he0,norm_neg,norm_star] using hz.2.2
  · simpa only [dist_eq_norm,he1,norm_neg,norm_star] using hz.2.1

/-- One common width includes the complete endpoint faces and has strict
outside-chart membership at every interior time. -/
theorem exists_uniform_strip_strict :
    ∃ δ > 0,
      (∀ t ∈ Icc (0:ℝ) 1, ∀ u : ℝ, |u| < δ →
        gamma t u ∈ outsideBase ∧ ‖gamma t u‖ < 3) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ u : ℝ, |u| < δ →
        gamma t u ∈ BoundaryOutsideFlowbox.baseSet) := by
  obtain ⟨δc,hδc,hclosed⟩ := exists_uniform_strip
  obtain ⟨δh,hδh,hhalf⟩ := exists_uniform_half_strip
  refine ⟨min δc δh, lt_min hδc hδh, ?_, ?_⟩
  · intro t ht u hu
    exact hclosed t ht u (hu.trans_le (min_le_left _ _))
  · intro t ht u hu
    have hu' := hu.trans_le (min_le_right δc δh)
    by_cases hmid : t ≤ 1/2
    · have hh := hhalf t ⟨ht.1.le,hmid⟩ u hu'
      exact half_strip_mem_baseSet ⟨ht.1,hmid⟩ hh.1 hh.2
    · have hreflect : 1-t ∈ Ioc (0:ℝ) (1/2) := by constructor <;> linarith [ht.2]
      have hh := hhalf (1-t) ⟨hreflect.1.le,hreflect.2⟩ u hu'
      have hb := half_strip_mem_baseSet hreflect hh.1 hh.2
      rw [gamma_reflect] at hb
      exact reflected_mem_baseSet hb

theorem hasDerivAt_smoothstep (t : ℝ) : HasDerivAt smoothstep (6*hump t) t := by
  convert ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2) using 1
  · rfl
  · simp [hump]
    ring

theorem strictMonoOn_smoothstep : StrictMonoOn smoothstep (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · unfold smoothstep
    fun_prop
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_smoothstep t).deriv]
    exact mul_pos (by norm_num) (mul_pos ht.1 (sub_pos.mpr ht.2))

theorem injective_core : Function.Injective (fun t : unitInterval => gamma t 0) := by
  intro t s h
  have he := congrArg Complex.re h
  rw [gamma_core_re, gamma_core_re] at he
  apply Subtype.ext
  apply strictMonoOn_smoothstep.injOn t.2 s.2
  linarith

theorem isClosedEmbedding_core : IsClosedEmbedding (fun t : unitInterval => gamma t 0) :=
  (continuous_gamma.comp (continuous_subtype_val.prodMk continuous_const)).isClosedEmbedding
    injective_core

theorem hasDerivAt_core_x (t : ℝ) :
    HasDerivAt (fun s => (gamma s 0).re) (-12*hump t) t := by
  convert (hasDerivAt_const t 1).sub ((hasDerivAt_smoothstep t).const_mul 2) using 1
  · exact funext gamma_core_re
  · ring

theorem hasDerivAt_core_y (t : ℝ) :
    HasDerivAt (fun s => (gamma s 0).im) (3*portRadius*(1-2*t)) t := by
  convert (hasDerivAt_const t portRadius).add
    (((hasDerivAt_id t).mul ((hasDerivAt_const t 1).sub (hasDerivAt_id t))).const_mul
      (3*portRadius)) using 1
  · funext s
    rw [gamma_core_im]
    dsimp
    ring
  · dsimp
    ring

theorem hasDerivAt_transverse_x (t : ℝ) :
    HasDerivAt (fun u => (gamma t u).re)
      (-(1-2*t)*(portRadius+5*portRadius*hump t)/2) 0 := by
  have hs := (Real.hasDerivAt_sin (0/2)).comp 0 ((hasDerivAt_id (0:ℝ)).div_const 2)
  convert (hasDerivAt_const 0 (1-2*t)).mul
    ((hasDerivAt_const 0 (1+2*hump t)).sub
      (hs.const_mul (portRadius+5*portRadius*hump t))) using 1
  · exact funext (fun u => gamma_re t u)
  · norm_num
    ring

theorem hasDerivAt_transverse_y (t : ℝ) :
    HasDerivAt (fun u => (gamma t u).im) (-4*(hump t)^2) 0 := by
  have hc := (Real.hasDerivAt_cos (0/2)).comp 0 ((hasDerivAt_id (0:ℝ)).div_const 2)
  convert (hc.const_mul (portRadius+3*portRadius*hump t)).sub
    ((hasDerivAt_id (0:ℝ)).const_mul (4*(hump t)^2)) using 1
  · funext u
    simp only [gamma_im, gammaY]
    dsimp
    ring
  · norm_num

/-- Determinant of the four actual partial derivatives proved above. -/
def coreJacobian (t : ℝ) : ℝ :=
  (-12*hump t)*(-4*(hump t)^2) -
    (-(1-2*t)*(portRadius+5*portRadius*hump t)/2)*(3*portRadius*(1-2*t))

theorem coreJacobian_eq (t : ℝ) :
    coreJacobian t = 48*(hump t)^3 +
      (3*portRadius^2/2)*(1-2*t)^2*(1+5*hump t) := by
  dsimp [coreJacobian]
  ring

theorem coreJacobian_pos {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < coreJacobian t := by
  rw [coreJacobian_eq]
  have hh := hump_nonneg ht
  have hsecond : 0 ≤ (3*portRadius^2/2)*(1-2*t)^2*(1+5*hump t) := by positivity
  by_cases hzero : t=0
  · subst t
    norm_num [hump, portRadius]
  by_cases hone : t=1
  · subst t
    norm_num [hump, portRadius]
  have hp : 0 < hump t := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hzero))
    (sub_pos.mpr (lt_of_le_of_ne ht.2 hone))
  positivity

end Poincare4D.BoundaryPeriodicOutside
