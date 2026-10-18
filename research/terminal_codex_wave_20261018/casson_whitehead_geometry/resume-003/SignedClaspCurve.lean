import Poincare4D.StandardDottedComplement
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Independent signed annular clasp curve in the standard dotted complement.
The formulas use only the unit circle and the original standard Euclidean
coordinates. There is no plumbing comparison, cap, or finitePair image here.
Embedding and quantitative generator separation are proved below. The
identification of this annular diagram with Freedman's signed Whitehead
diagram, and a preferred zero-linking parallel, are separate obligations.
-/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.IndependentSignedClasp
open Set Metric Topology
open StandardKirbyReference

def crossingHeight (negative : Bool) (x y : ℝ) : ℝ :=
  if negative then -(x*y) else x*y

def normal (negative : Bool) (q : Circle) : ℂ :=
  ⟨1/2 + (q:ℂ).im/8, crossingHeight negative (q:ℂ).re (q:ℂ).im/8⟩

def longitude (q : Circle) : Circle := Circle.exp (3*Real.pi/2*(q:ℂ).re)

theorem circle_equation (q : Circle) : (q:ℂ).re^2 + (q:ℂ).im^2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe q

theorem re_bound (q : Circle) : |(q:ℂ).re| ≤ 1 := by
  simpa using Complex.abs_re_le_norm (q:ℂ)

theorem im_bound (q : Circle) : |(q:ℂ).im| ≤ 1 := by
  simpa using Complex.abs_im_le_norm (q:ℂ)

theorem normal_re_lower (negative : Bool) (q : Circle) :
    3/8 ≤ (normal negative q).re := by
  have h := (abs_le.mp (im_bound q)).1
  dsimp [normal]
  linarith

theorem normal_norm_upper (negative : Bool) (q : Circle) :
    ‖normal negative q‖ ≤ 3/4 := by
  have hx := re_bound q
  have hy := im_bound q
  have hxy : |(q:ℂ).re*(q:ℂ).im| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hre : |(normal negative q).re| ≤ 5/8 := by
    rw [abs_le]
    have h := abs_le.mp hy
    dsimp [normal]
    constructor <;> linarith
  have him : |(normal negative q).im| ≤ 1/8 := by
    cases negative <;> simpa [normal,crossingHeight,abs_div] using
      (div_le_div_of_nonneg_right hxy (by norm_num : (0:ℝ) ≤ 8))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem normal_mem_unit_ball (negative : Bool) (q : Circle) :
    normal negative q ∈ ball (0:ℂ) 1 :=
  mem_ball_zero_iff.mpr ((normal_norm_upper negative q).trans_lt (by norm_num))

theorem height_lower (negative : Bool) (q : Circle) :
    1/2 ≤ height (normal negative q) := by
  have hh := height_sq (normal_mem_unit_ball negative q)
  have hp := height_pos (normal_mem_unit_ball negative q)
  have hn := normal_norm_upper negative q
  nlinarith [norm_nonneg (normal negative q)]

def value (negative : Bool) (q : Circle) : ℂ × ℂ :=
  ((height (normal negative q):ℂ)*(longitude q:ℂ), normal negative q)

theorem value_sphere (negative : Bool) (q : Circle) :
    ‖(value negative q).1‖^2 + ‖(value negative q).2‖^2 = 1 := by
  dsimp [value]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (height_pos (normal_mem_unit_ball negative q)),Circle.norm_coe,mul_one,
    height_sq (normal_mem_unit_ball negative q)]
  ring

theorem value_mem (negative : Bool) (q : Circle) :
    value negative q ∈ StandardDottedComplement.carrier (1/2) := by
  refine ⟨(value_sphere negative q).le,?_⟩
  dsimp [value]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (height_pos (normal_mem_unit_ball negative q)),Circle.norm_coe,mul_one]
  exact height_lower negative q

theorem continuous_value (negative : Bool) : Continuous (value negative) := by
  have hn : Continuous (normal negative) := by
    have he : normal negative = fun q : Circle =>
        ((1/2+(q:ℂ).im/8:ℝ):ℂ) +
          ((crossingHeight negative (q:ℂ).re (q:ℂ).im/8:ℝ):ℂ)*Complex.I := by
      funext q
      apply Complex.ext <;> simp [normal]
    rw [he]
    cases negative <;> simp only [crossingHeight, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  unfold value height longitude
  fun_prop

def curve (negative : Bool) : C(Circle,StandardDottedComplement.Space (1/2)) :=
  ⟨fun q => ⟨value negative q,value_mem negative q⟩,
    (continuous_value negative).subtype_mk _⟩

theorem curve_mem_sphereFace (negative : Bool) (q : Circle) :
    curve negative q ∈ StandardDottedComplement.sphereFace (1/2) := value_sphere negative q

theorem longitude_endpoints_ne :
    Circle.exp (3*Real.pi/2) ≠ Circle.exp (-(3*Real.pi/2)) := by
  intro he
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp he
  have hp := Real.pi_pos
  have hc : ((m:ℝ)*2-3)*Real.pi = 0 := by nlinarith [hm]
  have hm' : (m:ℝ)*2-3 = 0 := (mul_eq_zero.mp hc).resolve_right hp.ne'
  have hlo : (1:ℤ) < m := by exact_mod_cast (show (1:ℝ)<(m:ℝ) by linarith)
  have hhi : m < (2:ℤ) := by exact_mod_cast (show (m:ℝ)<(2:ℝ) by linarith)
  omega

/-- The only double point of the transverse figure eight is separated by
the actual longitude phase. This proves the full curve is embedded. -/
theorem injective_value (negative : Bool) : Function.Injective (value negative) := by
  intro q q' he
  have hw : normal negative q = normal negative q' := congrArg Prod.snd he
  have hy : (q:ℂ).im = (q':ℂ).im := by
    have h := congrArg Complex.re hw
    dsimp [normal] at h
    linarith
  have hxy : (q:ℂ).re*(q:ℂ).im = (q':ℂ).re*(q':ℂ).im := by
    have h := congrArg Complex.im hw
    cases negative <;> dsimp [normal,crossingHeight] at h <;> linarith
  have hphase : longitude q = longitude q' := by
    apply Subtype.ext
    have h := congrArg Prod.fst he
    change (height (normal negative q):ℂ)*(longitude q:ℂ) =
      (height (normal negative q'):ℂ)*(longitude q':ℂ) at h
    rw [←hw] at h
    exact mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (height_pos (normal_mem_unit_ball negative q)).ne') h
  apply Subtype.ext
  apply Complex.ext _ hy
  by_cases hy0 : (q:ℂ).im = 0
  · have hy0' : (q':ℂ).im = 0 := hy.symm.trans hy0
    have hx := circle_equation q
    have hx' := circle_equation q'
    rw [hy0] at hx
    rw [hy0'] at hx'
    have hq : (q:ℂ).re = 1 ∨ (q:ℂ).re = -1 := sq_eq_one_iff.mp (by nlinarith [hx])
    have hq' : (q':ℂ).re = 1 ∨ (q':ℂ).re = -1 := sq_eq_one_iff.mp (by nlinarith [hx'])
    rcases hq with hq|hq <;> rcases hq' with hq'|hq'
    · exact hq.trans hq'.symm
    · exact False.elim (longitude_endpoints_ne (by simpa [longitude,hq,hq'] using hphase))
    · exact False.elim (longitude_endpoints_ne (by simpa [longitude,hq,hq'] using hphase.symm))
    · exact hq.trans hq'.symm
  · rw [←hy] at hxy
    exact mul_right_cancel₀ hy0 hxy

theorem isClosedEmbedding_curve (negative : Bool) : IsClosedEmbedding (curve negative) :=
  (curve negative).continuous.isClosedEmbedding
    (fun _ _ h => injective_value negative (congrArg Subtype.val h))

/-- Uniform separation from the WHOLE reference generator, including the
zero normal parameter and closed rim, not just from its core. -/
theorem disjoint_referenceTube (negative : Bool) {r : ℝ} (hr : 0<r)
    (hr1 : r<1) (hsmall : (1/2:ℝ)^2+r^2≤1) (hrsmall : r≤1/8) :
    Disjoint (range (curve negative))
      (range (StandardDottedComplement.referenceTube (by norm_num : (0:ℝ)<1/2)
        hr hr1 hsmall)) := by
  rw [disjoint_left]
  rintro _ ⟨q,rfl⟩ ⟨p,hp⟩
  have hw : (p.2:ℂ) = normal negative q :=
    congrArg (fun z : StandardDottedComplement.Space (1/2) => z.val.2) hp
  have hn := mem_closedBall_zero_iff.mp p.2.property
  rw [hw] at hn
  have hre := normal_re_lower negative q
  have hnorm := (le_abs_self (normal negative q).re).trans
    (Complex.abs_re_le_norm (normal negative q))
  linarith

theorem curve_nonempty (negative : Bool) : (range (curve negative)).Nonempty :=
  ⟨curve negative 1,mem_range_self 1⟩

end Poincare4D.IndependentSignedClasp
